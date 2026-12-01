/*
 * Copyright (C) 2026 CloyuriOS
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

package android.net.dhcp6;

import android.net.MacAddress;
import android.os.Handler;
import android.os.SystemClock;
import android.util.Log;

import androidx.annotation.NonNull;
import androidx.annotation.Nullable;

import java.net.Inet6Address;
import java.net.InetAddress;
import java.net.UnknownHostException;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.security.SecureRandom;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;

/**
 * Lightweight RFC 8415 stateful DHCPv6 client supporting IA_NA address assignment,
 * Rapid Commit, Renew/Rebind/Release lifecycle, and Option 23 Recursive DNS Servers.
 *
 * Runs strictly on the caller's {@link Handler} thread.
 * @hide
 */
public class Dhcp6IaNaClient implements Dhcp6PacketDispatcher.RawMessageHandler {
    private static final String TAG = "Dhcp6IaNaClient";

    private static final byte MSG_SOLICIT = 1;
    private static final byte MSG_ADVERTISE = 2;
    private static final byte MSG_REQUEST = 3;
    private static final byte MSG_RENEW = 5;
    private static final byte MSG_REBIND = 6;
    private static final byte MSG_REPLY = 7;
    private static final byte MSG_RELEASE = 8;

    private static final short OPT_CLIENTID = 1;
    private static final short OPT_SERVERID = 2;
    private static final short OPT_IA_NA = 3;
    private static final short OPT_IAADDR = 5;
    private static final short OPT_ORO = 6;
    private static final short OPT_ELAPSED_TIME = 8;
    private static final short OPT_STATUS_CODE = 13;
    private static final short OPT_RAPID_COMMIT = 14;
    private static final short OPT_DNS_SERVERS = 23;
    private static final short OPT_DOMAIN_LIST = 24;

    private static final short STATUS_SUCCESS = 0;
    private static final short STATUS_NO_ADDRS_AVAIL = 2;
    private static final short STATUS_NO_BINDING = 3;

    private static final int IAID_NA = 1;
    private static final long INFINITE_LIFETIME = 0xFFFFFFFFL;
    private static final long INITIAL_RETRY_MS = 1000L;
    private static final long MAX_RETRY_MS = 30_000L;
    private static final int MAX_REQUEST_RETRIES = 5;

    private static final int STATE_STOPPED = 0;
    private static final int STATE_SOLICITING = 1;
    private static final int STATE_REQUESTING = 2;
    private static final int STATE_BOUND = 3;
    private static final int STATE_RENEWING = 4;
    private static final int STATE_REBINDING = 5;

    public interface Callback {
        void onLeaseAcquired(@NonNull Inet6Address address, @NonNull List<InetAddress> dnsServers);
        void onLeaseLost(@NonNull Inet6Address address);
    }

    private final Handler mHandler;
    private final Dhcp6PacketDispatcher mDispatcher;
    private final Callback mCallback;
    private final byte[] mClientDuid;
    private final SecureRandom mRandom = new SecureRandom();

    private int mState = STATE_STOPPED;
    private int mCurrentXid;
    private long mExchangeStartMs;
    private long mRetryDelayMs = INITIAL_RETRY_MS;
    private int mRequestAttempts;

    @Nullable
    private byte[] mServerDuid;
    @Nullable
    private Inet6Address mOfferedAddress;
    private long mOfferedPrefLft;
    private long mOfferedValidLft;

    @Nullable
    private Inet6Address mBoundAddress;
    private long mBoundPrefLft;
    private long mBoundValidLft;

    private final Runnable mRetryRunnable = this::onRetryTimeout;
    private final Runnable mRenewRunnable = this::startRenew;
    private final Runnable mRebindRunnable = this::startRebind;
    private final Runnable mExpiryRunnable = this::onLeaseExpired;

    public Dhcp6IaNaClient(@NonNull Handler handler,
            @NonNull Dhcp6PacketDispatcher dispatcher,
            @NonNull MacAddress macAddr,
            @NonNull Callback callback) {
        mHandler = handler;
        mDispatcher = dispatcher;
        mCallback = callback;
        mClientDuid = buildDuidLl(macAddr);
    }

    private static byte[] buildDuidLl(@NonNull MacAddress macAddr) {
        byte[] mac = macAddr.toByteArray();
        ByteBuffer buf = ByteBuffer.allocate(4 + mac.length).order(ByteOrder.BIG_ENDIAN);
        buf.putShort((short) 3); // DUID-LL
        buf.putShort((short) 1); // Hardware type Ethernet
        buf.put(mac);
        return buf.array();
    }

    public void start() {
        if (mState != STATE_STOPPED) {
            return;
        }
        Log.d(TAG, "Starting stateful DHCPv6 (IA_NA) client");
        mDispatcher.setRawMessageHandler(this);
        // Delay slightly so kernel completes link-local fe80:: setup before first Solicit.
        mState = STATE_SOLICITING;
        mRetryDelayMs = INITIAL_RETRY_MS;
        mHandler.postDelayed(this::startSolicit, 500L);
    }

    public void stop() {
        if (mState == STATE_STOPPED) {
            return;
        }
        Log.d(TAG, "Stopping stateful DHCPv6 (IA_NA) client");
        cancelTimers();
        if (mBoundAddress != null && mServerDuid != null) {
            sendRelease();
        }
        mDispatcher.setRawMessageHandler(null);
        mState = STATE_STOPPED;
        mServerDuid = null;
        mOfferedAddress = null;
        mBoundAddress = null;
    }

    private void cancelTimers() {
        mHandler.removeCallbacks(mRetryRunnable);
        mHandler.removeCallbacks(mRenewRunnable);
        mHandler.removeCallbacks(mRebindRunnable);
        mHandler.removeCallbacks(mExpiryRunnable);
        mHandler.removeCallbacksAndMessages(this);
    }

    private void startSolicit() {
        if (mState == STATE_STOPPED) return;
        cancelTimers();
        mState = STATE_SOLICITING;
        mServerDuid = null;
        mOfferedAddress = null;
        mCurrentXid = nextXid();
        mExchangeStartMs = SystemClock.elapsedRealtime();
        mRetryDelayMs = INITIAL_RETRY_MS;
        transmitSolicit();
        scheduleRetry();
    }

    private void startRequest() {
        if (mState == STATE_STOPPED) return;
        cancelTimers();
        mState = STATE_REQUESTING;
        mCurrentXid = nextXid();
        mExchangeStartMs = SystemClock.elapsedRealtime();
        mRetryDelayMs = INITIAL_RETRY_MS;
        mRequestAttempts = 0;
        transmitRequest();
        scheduleRetry();
    }

    private void startRenew() {
        if (mState != STATE_BOUND || mBoundAddress == null || mServerDuid == null) return;
        mHandler.removeCallbacks(mRetryRunnable);
        mState = STATE_RENEWING;
        mCurrentXid = nextXid();
        mExchangeStartMs = SystemClock.elapsedRealtime();
        mRetryDelayMs = 10_000L;
        transmitRenewOrRebind(MSG_RENEW, true);
        scheduleRetry();
    }

    private void startRebind() {
        if ((mState != STATE_BOUND && mState != STATE_RENEWING) || mBoundAddress == null) return;
        mHandler.removeCallbacks(mRetryRunnable);
        mState = STATE_REBINDING;
        mCurrentXid = nextXid();
        mExchangeStartMs = SystemClock.elapsedRealtime();
        mRetryDelayMs = 10_000L;
        transmitRenewOrRebind(MSG_REBIND, false);
        scheduleRetry();
    }

    private void onLeaseExpired() {
        if (mState == STATE_STOPPED) return;
        Log.w(TAG, "DHCPv6 IA_NA lease expired: " + mBoundAddress);
        Inet6Address lost = mBoundAddress;
        mBoundAddress = null;
        mServerDuid = null;
        if (lost != null) {
            mCallback.onLeaseLost(lost);
        }
        startSolicit();
    }

    private void onRetryTimeout() {
        if (mState == STATE_STOPPED) return;
        switch (mState) {
            case STATE_SOLICITING:
                transmitSolicit();
                scheduleRetry();
                break;
            case STATE_REQUESTING:
                mRequestAttempts++;
                if (mRequestAttempts >= MAX_REQUEST_RETRIES) {
                    Log.w(TAG, "DHCPv6 REQUEST timed out; restarting SOLICIT");
                    startSolicit();
                } else {
                    transmitRequest();
                    scheduleRetry();
                }
                break;
            case STATE_RENEWING:
                transmitRenewOrRebind(MSG_RENEW, true);
                scheduleRetry();
                break;
            case STATE_REBINDING:
                transmitRenewOrRebind(MSG_REBIND, false);
                scheduleRetry();
                break;
            default:
                break;
        }
    }

    private void scheduleRetry() {
        mHandler.removeCallbacks(mRetryRunnable);
        mHandler.postDelayed(mRetryRunnable, mRetryDelayMs);
        mRetryDelayMs = Math.min(mRetryDelayMs * 2, MAX_RETRY_MS);
    }

    private int nextXid() {
        return mRandom.nextInt(0x01000000);
    }

    private int getElapsedCentiseconds() {
        long elapsed = (SystemClock.elapsedRealtime() - mExchangeStartMs) / 10L;
        if (elapsed < 0) return 0;
        return (int) Math.min(elapsed, 0xFFFFL);
    }

    private void transmitSolicit() {
        ByteBuffer buf = ByteBuffer.allocate(256).order(ByteOrder.BIG_ENDIAN);
        writeHeader(buf, MSG_SOLICIT, mCurrentXid);
        writeOption(buf, OPT_CLIENTID, mClientDuid);
        writeElapsedTime(buf);
        // IA_NA with IAID, T1=0, T2=0
        buf.putShort(OPT_IA_NA);
        buf.putShort((short) 12);
        buf.putInt(IAID_NA);
        buf.putInt(0);
        buf.putInt(0);
        writeOro(buf);
        // Rapid Commit option (zero-length)
        buf.putShort(OPT_RAPID_COMMIT);
        buf.putShort((short) 0);
        buf.flip();
        mDispatcher.transmitPacket(buf);
    }

    private void transmitRequest() {
        if (mServerDuid == null || mOfferedAddress == null) return;
        ByteBuffer buf = ByteBuffer.allocate(384).order(ByteOrder.BIG_ENDIAN);
        writeHeader(buf, MSG_REQUEST, mCurrentXid);
        writeOption(buf, OPT_CLIENTID, mClientDuid);
        writeOption(buf, OPT_SERVERID, mServerDuid);
        writeElapsedTime(buf);
        writeIaNaWithAddress(buf, mOfferedAddress, mOfferedPrefLft, mOfferedValidLft);
        writeOro(buf);
        buf.flip();
        mDispatcher.transmitPacket(buf);
    }

    private void transmitRenewOrRebind(byte msgType, boolean includeServerId) {
        if (mBoundAddress == null) return;
        ByteBuffer buf = ByteBuffer.allocate(384).order(ByteOrder.BIG_ENDIAN);
        writeHeader(buf, msgType, mCurrentXid);
        writeOption(buf, OPT_CLIENTID, mClientDuid);
        if (includeServerId && mServerDuid != null) {
            writeOption(buf, OPT_SERVERID, mServerDuid);
        }
        writeElapsedTime(buf);
        writeIaNaWithAddress(buf, mBoundAddress, mBoundPrefLft, mBoundValidLft);
        writeOro(buf);
        buf.flip();
        mDispatcher.transmitPacket(buf);
    }

    private void sendRelease() {
        if (mServerDuid == null || mBoundAddress == null) return;
        ByteBuffer buf = ByteBuffer.allocate(384).order(ByteOrder.BIG_ENDIAN);
        writeHeader(buf, MSG_RELEASE, nextXid());
        writeOption(buf, OPT_CLIENTID, mClientDuid);
        writeOption(buf, OPT_SERVERID, mServerDuid);
        buf.putShort(OPT_ELAPSED_TIME);
        buf.putShort((short) 2);
        buf.putShort((short) 0);
        writeIaNaWithAddress(buf, mBoundAddress, 0L, 0L);
        buf.flip();
        mDispatcher.transmitPacket(buf);
    }

    private static void writeHeader(ByteBuffer buf, byte msgType, int xid) {
        buf.put(msgType);
        buf.put((byte) ((xid >> 16) & 0xFF));
        buf.put((byte) ((xid >> 8) & 0xFF));
        buf.put((byte) (xid & 0xFF));
    }

    private static void writeOption(ByteBuffer buf, short code, byte[] data) {
        buf.putShort(code);
        buf.putShort((short) data.length);
        buf.put(data);
    }

    private void writeElapsedTime(ByteBuffer buf) {
        buf.putShort(OPT_ELAPSED_TIME);
        buf.putShort((short) 2);
        buf.putShort((short) getElapsedCentiseconds());
    }

    private static void writeOro(ByteBuffer buf) {
        buf.putShort(OPT_ORO);
        buf.putShort((short) 4);
        buf.putShort(OPT_DNS_SERVERS);
        buf.putShort(OPT_DOMAIN_LIST);
    }

    private static void writeIaNaWithAddress(ByteBuffer buf, Inet6Address addr,
            long prefLft, long validLft) {
        // IA_NA header (12) + IAADDR option header (4) + IAADDR body (24) = 40
        buf.putShort(OPT_IA_NA);
        buf.putShort((short) 40);
        buf.putInt(IAID_NA);
        buf.putInt(0);
        buf.putInt(0);
        buf.putShort(OPT_IAADDR);
        buf.putShort((short) 24);
        buf.put(addr.getAddress());
        buf.putInt((int) prefLft);
        buf.putInt((int) validLft);
    }

    private static final class ParsedMessage {
        byte msgType;
        int xid;
        @Nullable byte[] clientDuid;
        @Nullable byte[] serverDuid;
        boolean hasRapidCommit;
        short topStatus = STATUS_SUCCESS;
        boolean hasIaNa;
        short iaNaStatus = STATUS_SUCCESS;
        long t1;
        long t2;
        @Nullable Inet6Address address;
        long prefLft;
        long validLft;
        final List<InetAddress> dnsServers = new ArrayList<>();
    }

    @Nullable
    private static ParsedMessage parsePacket(byte[] bytes, int length) {
        if (length < 4) return null;
        ByteBuffer buf = ByteBuffer.wrap(bytes, 0, length).order(ByteOrder.BIG_ENDIAN);
        ParsedMessage msg = new ParsedMessage();
        msg.msgType = buf.get();
        int b1 = buf.get() & 0xFF;
        int b2 = buf.get() & 0xFF;
        int b3 = buf.get() & 0xFF;
        msg.xid = (b1 << 16) | (b2 << 8) | b3;

        while (buf.remaining() >= 4) {
            short optCode = buf.getShort();
            int optLen = buf.getShort() & 0xFFFF;
            if (optLen > buf.remaining()) {
                return null;
            }
            int nextPos = buf.position() + optLen;
            switch (optCode) {
                case OPT_CLIENTID: {
                    byte[] d = new byte[optLen];
                    buf.get(d);
                    msg.clientDuid = d;
                    break;
                }
                case OPT_SERVERID: {
                    byte[] d = new byte[optLen];
                    buf.get(d);
                    msg.serverDuid = d;
                    break;
                }
                case OPT_RAPID_COMMIT:
                    msg.hasRapidCommit = true;
                    break;
                case OPT_STATUS_CODE:
                    if (optLen >= 2) {
                        msg.topStatus = buf.getShort();
                    }
                    break;
                case OPT_DNS_SERVERS: {
                    int count = optLen / 16;
                    for (int i = 0; i < count; i++) {
                        byte[] raw = new byte[16];
                        buf.get(raw);
                        try {
                            InetAddress dns = InetAddress.getByAddress(raw);
                            if (dns instanceof Inet6Address
                                    && !dns.isAnyLocalAddress() && !dns.isMulticastAddress()) {
                                msg.dnsServers.add(dns);
                            }
                        } catch (UnknownHostException ignored) {
                        }
                    }
                    break;
                }
                case OPT_IA_NA: {
                    if (optLen >= 12) {
                        int iaid = buf.getInt();
                        long t1 = buf.getInt() & 0xFFFFFFFFL;
                        long t2 = buf.getInt() & 0xFFFFFFFFL;
                        if (iaid == IAID_NA) {
                            msg.hasIaNa = true;
                            msg.t1 = t1;
                            msg.t2 = t2;
                            parseIaNaSubOptions(buf, nextPos, msg);
                        }
                    }
                    break;
                }
                default:
                    break;
            }
            buf.position(nextPos);
        }
        return msg;
    }

    private static void parseIaNaSubOptions(ByteBuffer buf, int endPos, ParsedMessage msg) {
        while (endPos - buf.position() >= 4) {
            short subCode = buf.getShort();
            int subLen = buf.getShort() & 0xFFFF;
            if (subLen > endPos - buf.position()) {
                return;
            }
            int subEnd = buf.position() + subLen;
            if (subCode == OPT_STATUS_CODE && subLen >= 2) {
                msg.iaNaStatus = buf.getShort();
            } else if (subCode == OPT_IAADDR && subLen >= 24) {
                byte[] rawAddr = new byte[16];
                buf.get(rawAddr);
                long pref = buf.getInt() & 0xFFFFFFFFL;
                long valid = buf.getInt() & 0xFFFFFFFFL;
                short addrStatus = STATUS_SUCCESS;
                while (subEnd - buf.position() >= 4) {
                    short aCode = buf.getShort();
                    int aLen = buf.getShort() & 0xFFFF;
                    if (aLen > subEnd - buf.position()) break;
                    int aEnd = buf.position() + aLen;
                    if (aCode == OPT_STATUS_CODE && aLen >= 2) {
                        addrStatus = buf.getShort();
                    }
                    buf.position(aEnd);
                }
                if (addrStatus == STATUS_SUCCESS && valid > 0 && msg.address == null) {
                    try {
                        InetAddress parsed = InetAddress.getByAddress(rawAddr);
                        if (parsed instanceof Inet6Address
                                && !parsed.isAnyLocalAddress()
                                && !parsed.isLoopbackAddress()
                                && !parsed.isMulticastAddress()
                                && !parsed.isLinkLocalAddress()) {
                            msg.address = (Inet6Address) parsed;
                            msg.prefLft = pref;
                            msg.validLft = valid;
                        }
                    } catch (UnknownHostException ignored) {
                    }
                }
            }
            buf.position(subEnd);
        }
    }

    @Override
    public void handleRawMessage(@NonNull byte[] bytes, int length, @Nullable Inet6Address dst) {
        if (mState == STATE_STOPPED) return;
        ParsedMessage msg = parsePacket(bytes, length);
        if (msg == null) return;
        if (msg.xid != mCurrentXid) return;
        if (msg.clientDuid == null || !Arrays.equals(msg.clientDuid, mClientDuid)) return;

        if (mState == STATE_SOLICITING && msg.msgType == MSG_ADVERTISE) {
            if (msg.topStatus != STATUS_SUCCESS || !msg.hasIaNa
                    || msg.iaNaStatus != STATUS_SUCCESS
                    || msg.serverDuid == null || msg.address == null) {
                Log.w(TAG, "Ignoring unusable DHCPv6 ADVERTISE (topStatus=" + msg.topStatus
                        + ", iaStatus=" + msg.iaNaStatus + ")");
                return;
            }
            mServerDuid = msg.serverDuid;
            mOfferedAddress = msg.address;
            mOfferedPrefLft = msg.prefLft;
            mOfferedValidLft = msg.validLft;
            Log.d(TAG, "Received DHCPv6 ADVERTISE for " + mOfferedAddress.getHostAddress());
            startRequest();
            return;
        }

        if (msg.msgType == MSG_REPLY) {
            boolean rapidOk = (mState == STATE_SOLICITING && msg.hasRapidCommit);
            if (!rapidOk && mState != STATE_REQUESTING
                    && mState != STATE_RENEWING && mState != STATE_REBINDING) {
                return;
            }
            if (msg.topStatus == STATUS_NO_BINDING || msg.iaNaStatus == STATUS_NO_BINDING) {
                Log.w(TAG, "DHCPv6 server reported NoBinding; restarting SOLICIT");
                startSolicit();
                return;
            }
            if (msg.topStatus != STATUS_SUCCESS || !msg.hasIaNa
                    || msg.iaNaStatus != STATUS_SUCCESS || msg.address == null) {
                Log.w(TAG, "Ignoring unusable DHCPv6 REPLY (topStatus=" + msg.topStatus
                        + ", iaStatus=" + msg.iaNaStatus + ")");
                if (msg.iaNaStatus == STATUS_NO_ADDRS_AVAIL && mState == STATE_REQUESTING) {
                    startSolicit();
                }
                return;
            }

            cancelTimers();
            if (msg.serverDuid != null) {
                mServerDuid = msg.serverDuid;
            }
            mBoundAddress = msg.address;
            mBoundPrefLft = msg.prefLft;
            mBoundValidLft = msg.validLft;
            mState = STATE_BOUND;
            Log.i(TAG, "DHCPv6 IA_NA bound: " + mBoundAddress.getHostAddress()
                    + " pref=" + mBoundPrefLft + "s valid=" + mBoundValidLft
                    + "s dns=" + msg.dnsServers);
            scheduleLeaseTimers(msg.t1, msg.t2, msg.prefLft, msg.validLft);
            mCallback.onLeaseAcquired(mBoundAddress, Collections.unmodifiableList(msg.dnsServers));
        }
    }

    private void scheduleLeaseTimers(long t1Sec, long t2Sec, long prefSec, long validSec) {
        if (validSec == INFINITE_LIFETIME) {
            return;
        }
        long basePref = (prefSec > 0 && prefSec != INFINITE_LIFETIME) ? prefSec : validSec;
        long effectiveT1 = (t1Sec > 0 && t1Sec != INFINITE_LIFETIME)
                ? t1Sec : Math.max(10L, basePref / 2L);
        long effectiveT2 = (t2Sec > 0 && t2Sec != INFINITE_LIFETIME)
                ? t2Sec : Math.max(effectiveT1 + 5L, (basePref * 4L) / 5L);
        if (effectiveT2 > validSec) {
            effectiveT2 = Math.max(effectiveT1, (validSec * 4L) / 5L);
        }
        mHandler.postDelayed(mRenewRunnable, effectiveT1 * 1000L);
        mHandler.postDelayed(mRebindRunnable, effectiveT2 * 1000L);
        mHandler.postDelayed(mExpiryRunnable, validSec * 1000L);
    }
}
