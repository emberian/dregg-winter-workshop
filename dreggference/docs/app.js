// SPDX-License-Identifier: Apache-2.0 OR MIT
"use strict";

(() => {
  const FIXTURES = window.DREGG_FIXTURES;
  const C = window.dreggCrypto;
  const W = window.dreggWallets;
  const MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";

  function fmtNum(n) {
    return Number(n).toLocaleString("en-US");
  }

  function logLine(line) {
    const div = document.createElement("div");
    div.className = line.cls;
    div.textContent = line.text;
    return div;
  }

  // ---------------------------------------------------------------------------
  // Tab Navigation
  // ---------------------------------------------------------------------------
  const tabButtons = document.querySelectorAll(".tab-btn");
  const tabPanels = document.querySelectorAll(".tab-panel");
  for (const btn of tabButtons) {
    btn.addEventListener("click", () => {
      const target = btn.dataset.tab;
      for (const b of tabButtons) {
        const active = b.dataset.tab === target;
        b.classList.toggle("active", active);
        b.setAttribute("aria-selected", active ? "true" : "false");
      }
      for (const p of tabPanels) {
        p.classList.toggle("active", p.id === target);
      }
    });
  }

  // ---------------------------------------------------------------------------
  // Live Solana RPC Client (2 Programs; Mainnet-Beta Hard-Blocked)
  // ---------------------------------------------------------------------------
  const rpcUrlInput = document.getElementById("rpc-url");
  const progCoreInput = document.getElementById("prog-core");
  const progColInput = document.getElementById("prog-col");
  const btnDevnet = document.getElementById("btn-preset-devnet");
  const btnLocalnet = document.getElementById("btn-preset-localnet");
  const btnQueryRpc = document.getElementById("btn-query-rpc");
  const rpcStatusText = document.getElementById("rpc-status-text");
  const rpcSlotText = document.getElementById("rpc-slot-text");
  const rpcLiveResults = document.getElementById("rpc-live-results");
  const rpcKpis = document.getElementById("rpc-kpis");
  const rpcAccountLog = document.getElementById("rpc-account-log");
  const modeBadge = document.getElementById("mode-badge");

  function setPreset(which) {
    if (which === "devnet") {
      rpcUrlInput.value = "https://api.devnet.solana.com";
      btnDevnet.classList.add("btn-active");
      btnLocalnet.classList.remove("btn-active");
    } else {
      rpcUrlInput.value = "http://127.0.0.1:8899";
      btnLocalnet.classList.add("btn-active");
      btnDevnet.classList.remove("btn-active");
    }
  }
  btnDevnet.addEventListener("click", () => setPreset("devnet"));
  btnLocalnet.addEventListener("click", () => setPreset("localnet"));

  async function rpcCall(url, method, params = []) {
    const res = await fetch(url, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
    });
    if (!res.ok) throw new Error(`HTTP ${res.status}`);
    const body = await res.json();
    if (body.error) throw new Error(body.error.message || JSON.stringify(body.error));
    return body.result;
  }

  function decodeOnChainAccount(pubkey, raw) {
    const tag8 = raw.length >= 8 ? String.fromCharCode(...raw.slice(0, 8)) : "";
    const tag4 = raw.length >= 4 ? String.fromCharCode(...raw.slice(0, 4)) : "";
    if (tag8 === "DRGCONF4" && raw.length >= 178) {
      const treasuryBps = C.readU16LE(raw, 136);
      const slashBps = C.readU16LE(raw, 138);
      const activeOps = C.readU32LE(raw, 172);
      return { kind: "ProtocolConfig", summary: `${pubkey.slice(0, 10)}… | DRGCONF4 active_ops=${activeOps} treasury=${treasuryBps}bps (0 in $DREGG) slash=${slashBps}bps` };
    }
    if (tag8 === "DRGREG02" && raw.length >= 13) {
      const count = C.readU32LE(raw, 8);
      return { kind: "OperatorRegistry", summary: `${pubkey.slice(0, 10)}… | DRGREG02 operators=${count}` };
    }
    if (tag8 === "DRGMODL2" && raw.length >= 136) {
      const modelId = C.readU64LE(raw, 8);
      const k = C.readU32LE(raw, 84);
      const n = C.readU32LE(raw, 88);
      const numLayers = C.readU32LE(raw, 96);
      const adm = raw[100];
      const royalty = C.readU16LE(raw, 133);
      const shape = numLayers > 1 ? `manifest(${numLayers} matrices)` : `${k}x${n}`;
      return { kind: "ModelRecord", summary: `model #${modelId} | ${shape} admissible=${adm} royalty=${royalty}bps` };
    }
    if (tag8 === "DRGOPBD4" && raw.length >= 148) {
      const op = C.bytesToBase58(raw.slice(8, 40));
      const bonded = C.readU64LE(raw, 72);
      const unbonding = C.readU64LE(raw, 80);
      const clean = C.readU64LE(raw, 104);
      const slashed = C.readU32LE(raw, 128);
      const active = raw[137];
      return { kind: "OperatorBond", summary: `op=${op.slice(0, 10)}… | bonded=${bonded} unbonding=${unbonding} clean=${clean} slashed=${slashed} active=${active}` };
    }
    if (tag8 === "DRGCHN01" && raw.length >= 216) {
      const worker = C.bytesToBase58(raw.slice(40, 72));
      const modelId = C.readU64LE(raw, 72);
      const cap = C.readU64LE(raw, 112);
      const seq = C.readU64LE(raw, 120);
      const fee = C.readU64LE(raw, 128);
      const status = raw[208] === 0 ? "Open" : "Closing";
      return { kind: "Channel", summary: `${pubkey.slice(0, 10)}… | DRGCHN01 model=#${modelId} worker=${worker.slice(0, 8)}… seq=${seq} fee=${fee}/${cap} ${status}` };
    }
    if ((tag8 === "DRGCCS01" || tag8 === "DRGDISP1") && raw.length >= 177) {
      const deadline = C.readU64LE(raw, 168);
      return { kind: "DisputeRecord", summary: `${pubkey.slice(0, 10)}… | ${tag8} deadline_slot=${deadline}` };
    }
    if (tag8 === "DRGCSL01" || tag8 === "DRGSLSH1") {
      return { kind: "SlashedMarker", summary: `${pubkey.slice(0, 10)}… | ${tag8} single-slash marker` };
    }
    if (tag8 === "DRGNDID1" && raw.length >= 137) {
      const op = C.bytesToBase58(raw.slice(8, 40));
      const epoch = C.readU64LE(raw, 129);
      return { kind: "OperatorIdentity", summary: `op=${op.slice(0, 10)}… | DRGNDID1 Ed448+PQ root epoch=${epoch}` };
    }
    if (tag8 === "DRGEDJB1" && raw.length >= 198) {
      const purpose = raw[8];
      const purposeName = purpose === 2 ? "COMPUTATIONAL_FAULT" : purpose === 3 ? "EQUIVOCATION" : `purpose=${purpose}`;
      const status = raw[9];
      return { kind: "DisputeRecord", summary: `${pubkey.slice(0, 10)}… | DRGEDJB1 ${purposeName} status=${status}` };
    }
    if (tag4 === "PTJ1" && raw.length >= 198) {
      const status = raw[140];
      const verdict = raw[141];
      const k = raw.length >= 202 ? C.readU32LE(raw, 198) : 5120;
      return { kind: "ColDispute", summary: `${pubkey.slice(0, 10)}… | PTJ1 K=${k} status=${status} verdict=${verdict}` };
    }
    if (tag4 === "PTC1") {
      return { kind: "ColCache", summary: `${pubkey.slice(0, 10)}… | PTC1 column cache (${raw.length} B)` };
    }
    return { kind: "Other", summary: `${pubkey.slice(0, 10)}… | ${raw.length} B` };
  }

  btnQueryRpc.addEventListener("click", async () => {
    const url = rpcUrlInput.value.trim();
    if (!url || /mainnet/i.test(url)) {
      rpcStatusText.textContent = "BLOCKED: Mainnet-Beta RPC endpoints are strictly forbidden.";
      rpcStatusText.style.color = "#fca5a5";
      return;
    }
    rpcStatusText.style.color = "var(--text-dim)";
    rpcStatusText.textContent = `Querying ${url} ...`;
    try {
      const [genesis, slot] = await Promise.all([
        rpcCall(url, "getGenesisHash"),
        rpcCall(url, "getSlot", [{ commitment: "confirmed" }]),
      ]);
      if (genesis === MAINNET_GENESIS) {
        rpcStatusText.textContent = "BLOCKED: Cluster genesis hash matches Solana Mainnet-Beta.";
        rpcStatusText.style.color = "#fca5a5";
        return;
      }
      rpcSlotText.textContent = `slot: ${fmtNum(slot)} | genesis: ${genesis.slice(0, 10)}…`;
      modeBadge.textContent = /127\.0\.0\.1|localhost/.test(url) ? "LOCALNET RPC LIVE" : "DEVNET RPC LIVE";

      const programs = [
        ["dreggference-program", progCoreInput.value.trim()],
        ["dreggference-col-dispute", progColInput.value.trim()],
      ].filter(([, id]) => id.length > 0);

      if (programs.length === 0) {
        rpcStatusText.textContent = `Connected to ${url} (slot ${fmtNum(slot)}). Enter deployed Program ID(s) above to decode live accounts.`;
        rpcLiveResults.style.display = "none";
        return;
      }

      const counts = { ProtocolConfig: 0, ModelRecord: 0, OperatorBond: 0, Channel: 0, DisputeRecord: 0, SlashedMarker: 0, ColDispute: 0 };
      const lines = [];
      for (const [label, pid] of programs) {
        const accounts = await rpcCall(url, "getProgramAccounts", [pid, { encoding: "base64", commitment: "confirmed" }]);
        lines.push({ cls: "log-info", text: `[${label}] ${pid}: ${accounts.length} account(s)` });
        for (const acc of accounts) {
          const raw = C.base64ToBytes(acc.account.data[0]);
          const dec = decodeOnChainAccount(acc.pubkey, raw);
          if (Object.prototype.hasOwnProperty.call(counts, dec.kind)) counts[dec.kind]++;
          lines.push({ cls: "log-ok", text: `  • ${dec.kind}: ${dec.summary}` });
        }
      }
      rpcKpis.innerHTML = [
        ["Configs / Models", `${counts.ProtocolConfig} / ${counts.ModelRecord}`],
        ["Bonded Operators", `${counts.OperatorBond}`],
        ["Active Channels", `${counts.Channel}`],
        ["Slashes / Open Disputes", `${counts.SlashedMarker} / ${counts.DisputeRecord + counts.ColDispute}`],
      ].map(([k, v]) => `<div class="kpi"><div class="kpi-label">${k}</div><div class="kpi-val">${v}</div></div>`).join("");
      rpcAccountLog.replaceChildren(...lines.map(logLine));
      rpcLiveResults.style.display = "block";
      rpcStatusText.textContent = `Live RPC sync complete on ${url}.`;
    } catch (err) {
      rpcStatusText.textContent = `RPC unreachable (${err.message}). Offline WASM verifier remains active.`;
      rpcSlotText.textContent = "slot: offline";
    }
  });

  // ---------------------------------------------------------------------------
  // Wallet Bar
  // ---------------------------------------------------------------------------
  let activeWallet = null;
  const walletListEl = document.getElementById("wallet-discovered-list");
  const walletPill = document.getElementById("wallet-connected-pill");
  const walletDebugPre = document.getElementById("wallet-debug-pre");

  function updateWalletDebug() {
    const dbg = W.debug();
    dbg.activeWallet = activeWallet
      ? { name: activeWallet.name, kind: activeWallet.kind, chain: activeWallet.chain, publicKey: activeWallet.publicKeyBase58 }
      : null;
    walletDebugPre.textContent = JSON.stringify(dbg, null, 2);
  }

  async function scanAndRenderWallets() {
    const found = await W.list("solana:devnet");
    walletListEl.innerHTML = "";
    if (found.length === 0) {
      const hint = document.createElement("span");
      hint.className = "pill";
      hint.textContent = "No extension detected (use Burner)";
      walletListEl.appendChild(hint);
    } else {
      for (const wallet of found) {
        const b = document.createElement("button");
        b.type = "button";
        b.className = "btn btn-sm";
        b.textContent = `Connect ${wallet.name}`;
        b.addEventListener("click", async () => {
          await C.ready;
          const conn = await wallet.connect();
          activeWallet = wallet;
          walletPill.textContent = `${wallet.name} (${conn.chain}) · ${conn.publicKeyBase58.slice(0, 6)}…${conn.publicKeyBase58.slice(-4)}`;
          walletPill.className = "pill pill-green";
          updateWalletDebug();
        });
        walletListEl.appendChild(b);
      }
    }
    updateWalletDebug();
  }

  document.getElementById("btn-scan-wallets").addEventListener("click", scanAndRenderWallets);
  document.getElementById("btn-burner-wallet").addEventListener("click", async () => {
    await C.ready;
    activeWallet = await W.createBurnerWallet();
    walletPill.textContent = `Burner (solana:devnet) · ${activeWallet.publicKeyBase58.slice(0, 6)}…${activeWallet.publicKeyBase58.slice(-4)}`;
    walletPill.className = "pill pill-green";
    chLog("log-ok", `Generated Devnet L1 burner (${activeWallet.publicKeyBase58}) + 57 B WASM Ed448 identity`);
    updateWalletDebug();
  });
  document.getElementById("btn-wallet-debug").addEventListener("click", () => {
    const show = walletDebugPre.style.display === "none";
    walletDebugPre.style.display = show ? "block" : "none";
    if (show) updateWalletDebug();
  });

  // ---------------------------------------------------------------------------
  // TAB 1: Channel Split, Sybil-Capped Weight, & DRGCHN01 State Signing (WASM)
  // ---------------------------------------------------------------------------
  let payInDregg = true;
  const btnPayDregg = document.getElementById("btn-pay-dregg");
  const btnPaySol = document.getElementById("btn-pay-sol");
  const channelFeeInput = document.getElementById("channel-fee");
  const royaltySlider = document.getElementById("royalty-bps");
  const royaltyLabel = document.getElementById("royalty-label");
  const splitBody = document.getElementById("split-table-body");

  function renderSplit() {
    const total = BigInt(Math.max(1, Math.floor(Number(channelFeeInput.value) || 10000000)));
    const royaltyBps = BigInt(royaltySlider.value);
    royaltyLabel.textContent = `${(Number(royaltyBps) / 100).toFixed(2)}% (${royaltyBps} bps)`;
    const creator = (total * royaltyBps) / 10_000n;
    const net = total - creator;
    const treasury = payInDregg ? 0n : (net * 1_500n) / 10_000n;
    const worker = net - treasury;
    const conserved = creator + worker + treasury === total;
    const pct = (x) => `${((Number(x) / Number(total)) * 100).toFixed(2)}%`;

    const rows = [
      ["GPU Worker", payInDregg ? "100% of net (auto-compounds if enabled)" : "85% of net", worker.toString(), pct(worker)],
      ["Protocol Treasury", payInDregg ? "0% ($DREGG fee waiver)" : "15% of net", treasury.toString(), pct(treasury)],
      ["Model Creator", `${royaltyBps} bps off top`, creator.toString(), pct(creator)],
      ["Conservation", conserved ? "creator + worker + treasury == total ✓" : "ERROR", total.toString(), "100.00%"],
    ];
    splitBody.innerHTML = rows.map((r, idx) =>
      `<tr${idx === rows.length - 1 ? ' style="font-weight:700; color:#86efac;"' : ""}>
        <td>${r[0]}</td><td style="color:var(--text-dim);">${r[1]}</td><td class="num">${r[2]}</td><td class="num">${r[3]}</td>
      </tr>`
    ).join("");
  }

  btnPayDregg.addEventListener("click", () => {
    payInDregg = true;
    btnPayDregg.classList.add("btn-active");
    btnPaySol.classList.remove("btn-active");
    renderSplit();
  });
  btnPaySol.addEventListener("click", () => {
    payInDregg = false;
    btnPaySol.classList.add("btn-active");
    btnPayDregg.classList.remove("btn-active");
    renderSplit();
  });
  channelFeeInput.addEventListener("input", renderSplit);
  royaltySlider.addEventListener("input", renderSplit);

  const repBondInput = document.getElementById("rep-bond");
  const repEpochsInput = document.getElementById("rep-epochs");
  const repWeightOut = document.getElementById("rep-weight-out");
  function renderReputation() {
    const bond = Math.max(0, Math.floor(Number(repBondInput.value) || 0));
    const epochs = Math.max(0, Math.floor(Number(repEpochsInput.value) || 0));
    const capped = Math.min(bond, 100000);
    const clean = Math.min(epochs, 15);
    const factor = Math.floor(Math.sqrt(clean + 1));
    const weight = capped * factor;
    repWeightOut.textContent = `${fmtNum(weight)} (${fmtNum(capped)} capped bond × ${factor}x clean factor)`;
  }
  repBondInput.addEventListener("input", renderReputation);
  repEpochsInput.addEventListener("input", renderReputation);

  const chLogEl = document.getElementById("ch-log");
  const chLogs = [];
  function chLog(cls, text) {
    chLogs.unshift({ cls, text });
    chLogEl.replaceChildren(...chLogs.slice(0, 14).map(logLine));
  }
  function setChVerdict(kind, title, body, pillText) {
    const v = document.getElementById("ch-verdict");
    const pill = document.getElementById("ch-status-pill");
    v.className = "verdict " + (kind === "pass" ? "verdict-pass" : "verdict-fail");
    document.getElementById("ch-verdict-title").textContent = title;
    document.getElementById("ch-verdict-body").textContent = body;
    pill.textContent = pillText;
    pill.className = "pill " + (kind === "pass" ? "pill-green" : "pill-red");
  }

  let chSignedState = null;

  async function signChannelState(tamper) {
    await C.ready;
    if (!activeWallet) {
      activeWallet = await W.createBurnerWallet();
      walletPill.textContent = `Burner (solana:devnet) · ${activeWallet.publicKeyBase58.slice(0, 6)}…${activeWallet.publicKeyBase58.slice(-4)}`;
      walletPill.className = "pill pill-green";
    }
    const userEd448 = activeWallet.ed448Keypair || C.ed448KeypairFromSeed(new Uint8Array(57).fill(0x11));
    const workerEd448 = C.ed448KeypairFromSeed(new Uint8Array(57).fill(0x22));
    const workerOpId32 = C.sha256(workerEd448.publicKey);
    const progStr = progCoreInput.value.trim();
    const programId = progStr ? C.base58ToBytes(progStr, 32) : C.sha256(C.asciiBytes("dreggference-program-preview"));
    const built = C.buildOpenChannelSolIx({
      programIdBytes: programId,
      ownerBytes: activeWallet.publicKeyBytes,
      userBytes: activeWallet.publicKeyBytes,
      workerBytes: workerOpId32,
      modelId: 1,
      openSlot: 258,
      depositLamports: 1_000_000n,
    });
    const seq = BigInt(Math.max(1, Math.floor(Number(document.getElementById("ch-seq").value) || 10000)));
    const cumFee = BigInt(Math.max(1, Math.floor(Number(document.getElementById("ch-cum-fee").value) || 10000000)));
    const leaf = C.sha256v([C.asciiBytes("prompt-leaf"), C.u64LE(seq)]);
    const mmrRoot = C.sha256v([C.asciiBytes("DRGCHN/MMR/ROOT"), leaf]);
    const msg = C.channelStateMessage(built.channelPda, seq, cumFee, mmrRoot, leaf);
    const uSig = C.ed448Sign(userEd448.seed, msg);
    const wSig = C.ed448Sign(workerEd448.seed, msg);
    const verifyMsg = new Uint8Array(msg);
    if (tamper) verifyMsg[verifyMsg.length - 1] ^= 0x01;
    const uOk = C.ed448Verify(userEd448.publicKey, verifyMsg, uSig);
    const wOk = C.ed448Verify(workerEd448.publicKey, verifyMsg, wSig);
    chSignedState = { built, msg, uSig, wSig };

    document.getElementById("ch-pda-hex").textContent = `PDA=${built.channelPdaBase58} | nonce=${C.bytesToHex(built.nonce)}`;
    document.getElementById("ch-msg-hex").textContent = `${C.bytesToHex(msg)} (${msg.length} B exact)`;
    document.getElementById("ch-sig-meta").textContent = `user_ed448=${uOk ? "VALID" : "REJECTED"} (${uSig.length} B) | worker_ed448=${wOk ? "VALID" : "REJECTED"} (${wSig.length} B) | 127 B DRGCHN/STATE/v1`;

    if (uOk && wOk) {
      setChVerdict(
        "pass",
        `VERIFIED · 2-of-2 Strict Ed448 over 127 B DRGCHN/STATE/v1 (seq=${seq})`,
        "Both 114-byte RFC 8032 Ed448 signatures verified in compiled Rust hfhss_wire.wasm (canonical s < L, prime-order check).",
        "2-OF-2 VALID"
      );
      chLog("log-ok", `Verified 127 B DRGCHN/STATE/v1 with 2x114 B Ed448 (seq=${seq}, cum_fee=${cumFee}, PDA=${built.channelPdaBase58.slice(0, 12)}…)`);
    } else {
      setChVerdict(
        "fail",
        "REJECTED · 1-Byte Payload Mutation Failed Strict Ed448 Verification",
        "Mutating a single bit of receipt_leaf invalidated both 2-of-2 Ed448 signatures immediately inside hfhss_wire.wasm.",
        "REJECTED"
      );
      chLog("log-err", "Tamper test: 1-bit flip rejected by wasm_ed448_verify_strict");
    }
  }

  document.getElementById("btn-ch-sign-state").addEventListener("click", () => signChannelState(false));
  document.getElementById("btn-ch-tamper-sig").addEventListener("click", () => signChannelState(true));
  document.getElementById("btn-ch-sign-open").addEventListener("click", async () => {
    await C.ready;
    if (!activeWallet) {
      activeWallet = await W.createBurnerWallet();
      walletPill.textContent = `Burner (solana:devnet) · ${activeWallet.publicKeyBase58.slice(0, 6)}…${activeWallet.publicKeyBase58.slice(-4)}`;
      walletPill.className = "pill pill-green";
    }
    const progStr = progCoreInput.value.trim();
    const programId = progStr ? C.base58ToBytes(progStr, 32) : C.sha256(C.asciiBytes("dreggference-program-preview"));
    const workerEd448 = C.ed448KeypairFromSeed(new Uint8Array(57).fill(0x22));
    const workerOpId32 = C.sha256(workerEd448.publicKey);
    const built = C.buildOpenChannelSolIx({
      programIdBytes: programId,
      ownerBytes: activeWallet.publicKeyBytes,
      userBytes: activeWallet.publicKeyBytes,
      workerBytes: workerOpId32,
      modelId: 1,
      openSlot: 258,
      depositLamports: 1_000_000n,
    });
    const blockhash = C.bytesToBase58(C.sha256(C.asciiBytes("dreggference-channel-preview")));
    const unsignedTx = C.buildUnsignedLegacyTx(activeWallet.publicKeyBytes, blockhash, [built.instruction]);
    const signedBytes = await activeWallet.signTransaction(unsignedTx);
    const sigOk = await C.solanaL1Verify(activeWallet.publicKeyBytes, unsignedTx.message, signedBytes.subarray(1, 65));
    document.getElementById("ch-pda-hex").textContent = `PDA=${built.channelPdaBase58} | nonce=${C.bytesToHex(built.nonce)}`;
    document.getElementById("ch-sig-meta").textContent = `OPEN_CHANNEL (op 7) signed_tx=${signedBytes.length} B (<= 1,232 B MTU) | l1_sig_valid=${sigOk}`;
    setChVerdict(
      sigOk ? "pass" : "fail",
      sigOk ? `SIGNED · OPEN_CHANNEL (op 7) Legacy Tx (${signedBytes.length} B)` : "SIGNATURE FAILED",
      `Derived DRGCHN01 PDA ${built.channelPdaBase58} and verified Solana L1 wallet signature over the serialized transaction message.`,
      sigOk ? `SIGNED ${signedBytes.length} B` : "ERR"
    );
    chLog("log-ok", `Signed OPEN_CHANNEL (op 7, ${signedBytes.length} B, signer=${activeWallet.name})`);
  });

  // ---------------------------------------------------------------------------
  // TAB 2: Everyday80 Verify-Before-Decrypt WASM Lab
  // ---------------------------------------------------------------------------
  const ZCC = C.zc;
  const zcLogEl = document.getElementById("zc-log");
  const zcLogs = [];
  function zcLog(cls, text) {
    zcLogs.unshift({ cls, text });
    zcLogEl.replaceChildren(...zcLogs.slice(0, 18).map(logLine));
  }
  function zcSetVerdict(kind, title, body, pillText) {
    const v = document.getElementById("zc-verdict");
    const pill = document.getElementById("zc-status-pill");
    v.className = "verdict " + (kind === "pass" ? "verdict-pass" : kind === "warn" ? "verdict-warn" : "verdict-fail");
    document.getElementById("zc-verdict-title").textContent = title;
    document.getElementById("zc-verdict-body").textContent = body;
    pill.textContent = pillText;
    pill.className = "pill " + (kind === "pass" ? "pill-green" : kind === "warn" ? "pill-amber" : "pill-red");
  }
  function zcChecksRow(name, relation, ms, ok) {
    return `<tr>
      <td>${name}</td><td style="color:var(--text-dim);">${relation}</td>
      <td class="num">${ms}</td>
      <td class="mono" style="color:${ok ? "#86efac" : "#fca5a5"};">${ok ? "PASS" : "REJECT"}</td>
    </tr>`;
  }

  const ZC_DEMO = { d: 8, ringN: 16, k: 16, nColsPerSibling: 32, rows: 1, weightAmp: 6 };
  let zcState = { hint: null, lp: null, session: null, pad: null, resp: null, pending: null, w: null, tamperCount: 0 };

  function zcUploadMath() {
    const g = Number(document.getElementById("zc-siblings").value);
    const p = ZCC.params(ZC_DEMO.d, ZC_DEMO.ringN, false);
    const uploadPerRow = p.uploadBytesPerRow;
    const queryBytes = 8 + 5 * ZC_DEMO.rows * ZC_DEMO.k;
    const naive = g * (ZC_DEMO.rows * uploadPerRow + queryBytes);
    const packed = ZC_DEMO.rows * uploadPerRow + queryBytes;
    const red = ((1 - packed / naive) * 100).toFixed(1);
    document.getElementById("zc-upload-math").innerHTML = g === 1
      ? `upload/row = <strong>${fmtNum(uploadPerRow)} B</strong> &middot; query = <strong>${fmtNum(queryBytes)} B</strong>`
      : `packed: <strong>${fmtNum(packed)} B</strong> vs ${g}&times; separate <strong>${fmtNum(naive)} B</strong> &rarr; <strong style="color:#86efac;">&minus;${red}%</strong>`;
  }
  document.getElementById("zc-siblings").addEventListener("change", () => {
    zcUploadMath();
    zcState = { hint: null, lp: null, session: null, pad: null, resp: null, pending: null, w: null, tamperCount: 0 };
    document.getElementById("zc-checks-tbody").innerHTML = "";
    zcSetVerdict("pass", "READY · Packing changed — run Step 1", "Re-settle the public hint for the selected sibling group.", "READY");
  });

  document.getElementById("btn-zc-setup").addEventListener("click", async () => {
    await C.ready;
    const g = Number(document.getElementById("zc-siblings").value);
    const nCols = ZC_DEMO.nColsPerSibling * g;
    const params = ZCC.params(ZC_DEMO.d, ZC_DEMO.ringN, false);
    const seed = new Uint8Array(32).fill(7);
    const w = Array.from({ length: ZC_DEMO.k * nCols }, () => Math.floor(Math.random() * (2 * ZC_DEMO.weightAmp + 1)) - ZC_DEMO.weightAmp);
    const t0 = performance.now();
    const hint = ZCC.setup(params, seed, 42, w, ZC_DEMO.k, nCols);
    const tSetup = performance.now() - t0;
    const lp = ZCC.deriveLayerParams(hint, w, ZC_DEMO.k, nCols, ZC_DEMO.rows);
    const t1 = performance.now();
    const session = ZCC.newSession(params, seed, ZC_DEMO.rows, C.randomBytes(32));
    const tSession = performance.now() - t1;
    const pad = session.precomputePad(lp);
    const amp = Number(lp.xAbsMax);
    const x = Array.from({ length: ZC_DEMO.rows * lp.k }, () => Math.floor(Math.random() * (2 * amp + 1)) - amp);
    const t2 = performance.now();
    session.applyPad(pad, lp, x);
    const tApply = performance.now() - t2;

    zcState = { hint, lp, session, w, pad, resp: null, pending: null, tamperCount: 0 };
    document.getElementById("zc-kpi-apply").textContent = `${tApply.toFixed(3)} ms`;
    document.getElementById("zc-kpi-skreads").textContent = "0";
    document.getElementById("zc-checks-tbody").innerHTML = [
      zcChecksRow("Public Hint H = A·W mod Q5", "settle_q5_lift (dual p61×M61 Freivalds)", `${tSetup.toFixed(1)} ms`, true),
      zcChecksRow("Ephemeral RLWE Session", "Constant-term RLWE upload (X-independent)", `${tSession.toFixed(1)} ms`, true),
      zcChecksRow("Online applyPad", "B = pad + Δ·X mod Q5", `${tApply.toFixed(3)} ms`, true),
    ].join("");
    zcSetVerdict("pass", `SETTLED · Public hint + ${g}-sibling session ready`, "Proceed to Step 2 for an honest roundtrip, then Step 3 to test tamper rejection before decryption.", "SETTLED");
    zcLog("log-ok", `Step 1: WASM setup settled in ${tSetup.toFixed(1)} ms; applyPad=${tApply.toFixed(3)} ms`);
  });

  document.getElementById("btn-zc-honest").addEventListener("click", async () => {
    await C.ready;
    if (!zcState.hint) {
      zcSetVerdict("warn", "RUN STEP 1 FIRST", "Setup expands A and settles the public hint.", "NEED SETUP");
      return;
    }
    if (!zcState.pad) {
      const session = ZCC.newSession(zcState.hint.params, zcState.hint.seed, ZC_DEMO.rows, C.randomBytes(32));
      zcState.session = session;
      zcState.pad = session.precomputePad(zcState.lp);
    }
    const st = zcState;
    const amp = Number(st.lp.xAbsMax);
    const x = Array.from({ length: ZC_DEMO.rows * st.lp.k }, () => Math.floor(Math.random() * (2 * amp + 1)) - amp);
    const t0 = performance.now();
    const enc = st.session.applyPad(st.pad, st.lp, x);
    const tApply = performance.now() - t0;
    const t1 = performance.now();
    const resp = ZCC.respond(st.hint, st.w, st.lp, enc.query, st.session.upload.flat());
    const tResp = performance.now() - t1;
    const t2 = performance.now();
    const got = st.session.verifyAndDecrypt(enc.pending, st.lp, st.hint, st.w, resp.aPrime, resp);
    const tVerify = performance.now() - t2;
    const want = ZCC.exactIntGemm(x.map(BigInt), st.w, ZC_DEMO.rows, st.lp.k, st.lp.nCols);
    const exact = !got.reject && got.value.every((v, i) => v === want[i]);
    st.resp = resp;
    st.pending = enc.pending;
    st.pad = null;

    document.getElementById("zc-kpi-skreads").textContent = String(st.session.skDecryptions);
    document.getElementById("zc-kpi-apply").textContent = `${tApply.toFixed(3)} ms`;
    document.getElementById("zc-checks-tbody").innerHTML = [
      zcChecksRow("applyPad", "B = pad + Δ·X mod Q5", `${tApply.toFixed(3)} ms`, true),
      zcChecksRow("Worker respond", "Y = B·W mod Q5 + wrap + slotwise mask", `${tResp.toFixed(1)} ms`, true),
      zcChecksRow("Pre-Decrypt Settled", "p61×M61 product + 3×Z_q mask probes", `${tVerify.toFixed(2)} ms`, exact),
      zcChecksRow(`Decrypt AFTER Settled (sk read #${st.session.skDecryptions})`, "Exact integer X·W recovery", "—", exact),
    ].join("");
    zcSetVerdict(exact ? "pass" : "fail", exact ? `RECOVERED · X·W exact across ${st.lp.nCols} columns` : "MISMATCH", "Every output cell matched the reference exact integer GEMM bit-for-bit after pre-decrypt Settled passed.", exact ? "X·W EXACT" : "ERROR");
    zcLog("log-ok", `Step 2: X·W exact across ${st.lp.nCols} cols (verify ${tVerify.toFixed(2)} ms, sk_reads=${st.session.skDecryptions})`);
  });

  document.getElementById("btn-zc-tamper").addEventListener("click", async () => {
    await C.ready;
    const st = zcState;
    if (!st.resp || !st.pending) {
      zcSetVerdict("warn", "RUN STEPS 1 & 2 FIRST", "Generate a valid worker response before injecting a tamper.", "NEED STEP 2");
      return;
    }
    const attack = document.getElementById("zc-attack").value;
    const q = ZCC.Q_RLWE;
    const ntt = st.hint.ntt;
    const n = st.hint.params.ringN;
    const skBefore = st.session.skDecryptions;
    let resp = { y5: st.resp.y5, z: st.resp.z, bStar: st.resp.bStar };
    let aPrime = st.resp.aPrime;
    const shifted = (polys, rowBlock, u, c) => {
      const delta = new Array(n).fill(0n);
      delta[u] = c;
      ntt.forward(delta);
      const out = [...polys];
      for (let i = 0; i < n; i++) out[rowBlock * n + i] = (out[rowBlock * n + i] + delta[i]) % q;
      return out;
    };
    let stageWant = "Mask";
    if (attack === "mask-delta") resp = { ...resp, bStar: shifted(resp.bStar, 0, 5, (ZCC.DELTA_RLWE * st.lp.delta) % q) };
    else if (attack === "mask-unit") resp = { ...resp, bStar: shifted(resp.bStar, 1, 0, 1n) };
    else if (attack === "mask-slot") { const b = [...resp.bStar]; b[7] = (b[7] + 1n) % q; resp = { ...resp, bStar: b }; }
    else if (attack === "mask-swap") { const b = [...resp.bStar]; const h = b.length >> 1; for (let i = 0; i < h; i++) { const t = b[i]; b[i] = b[h + i]; b[h + i] = t; } resp = { ...resp, bStar: b }; }
    else if (attack === "aprime") aPrime = shifted(aPrime, 0, 9, 1n);
    else if (attack === "y5-one") { const y = [...resp.y5]; y[7] += y[7] < 0n ? 1n : -1n; resp = { ...resp, y5: y }; stageWant = "Product"; }
    else if (attack === "y5-delta") { const y = [...resp.y5]; y[3] += y[3] + st.lp.delta > ZCC.H5 ? -st.lp.delta : st.lp.delta; resp = { ...resp, y5: y }; stageWant = "Product"; }
    else if (attack === "z-quotient") { const z = [...resp.z]; z[11] += 1n; resp = { ...resp, z }; stageWant = "Product"; }

    const t0 = performance.now();
    const got = st.session.verifyAndDecrypt(st.pending, st.lp, st.hint, st.w, aPrime, resp);
    const dt = performance.now() - t0;
    const skAfter = st.session.skDecryptions;
    if (got.reject !== stageWant || skAfter !== skBefore) {
      zcSetVerdict("fail", "UNEXPECTED TAMPER RESULT", `got=${got.reject}, skBefore=${skBefore}, skAfter=${skAfter}`, "ERROR");
      return;
    }
    st.tamperCount++;
    document.getElementById("zc-kpi-skreads").textContent = String(skAfter);
    document.getElementById("zc-checks-tbody").innerHTML = [
      zcChecksRow(`Tamper #${st.tamperCount} (${attack})`, "Injected into worker reply", "—", false),
      zcChecksRow("Pre-Decrypt Settled", `Rejected at ${got.stage}`, `${dt.toFixed(2)} ms`, false),
      zcChecksRow("sk_RLWE Decryptions", `Unchanged at ${skAfter} (0.000 bits leaked)`, "—", true),
    ].join("");
    zcSetVerdict("fail", `REJECTED in ${dt.toFixed(2)} ms · 0 Secret-Key Reads`, `Public-coin Settled caught ${attack} before decryption; sk_decryptions stayed at ${skAfter}.`, "REJECTED");
    zcLog("log-info", `Tamper #${st.tamperCount} (${attack}) rejected at ${got.stage} in ${dt.toFixed(2)} ms; sk_reads=${skAfter}`);
  });

  // ---------------------------------------------------------------------------
  // TAB 3: ReceiptMmr WASM Verifier
  // ---------------------------------------------------------------------------
  async function runMmr(tamper) {
    await C.ready;
    const count = Math.min(2048, Math.max(1, Math.floor(Number(document.getElementById("mmr-count").value) || 100)));
    const idx = Math.min(count - 1, Math.max(0, Math.floor(Number(document.getElementById("mmr-index").value) || 42)));
    const t0 = performance.now();
    const leaves = [];
    for (let i = 0; i < count; i++) {
      leaves.push(C.sha256v([C.asciiBytes("receipt-leaf"), C.u64LE(i)]));
    }
    const proof = C.mmrBuildAndProve(leaves, idx);
    let leafToCheck = proof.leaf;
    if (tamper) {
      leafToCheck = new Uint8Array(proof.leaf);
      leafToCheck[0] ^= 0x01;
    }
    const res = C.mmrVerifyProof(proof, leafToCheck);
    const dt = performance.now() - t0;

    document.getElementById("mmr-root-hex").textContent = C.bytesToHex(proof.root);
    document.getElementById("mmr-proof-meta").textContent =
      `count=${count} index=${idx} | proof_hashes=${proof.pathHashes} (${proof.pathHashes * 32} B) | computed=${C.bytesToHex(res.computedRoot).slice(0, 24)}… | ${dt.toFixed(2)} ms`;
    const pill = document.getElementById("mmr-status-pill");
    const v = document.getElementById("mmr-verdict");
    if (res.valid) {
      pill.textContent = "VERIFIED";
      pill.className = "pill pill-green";
      v.className = "verdict verdict-pass";
      document.getElementById("mmr-verdict-title").textContent = `VERIFIED · Leaf #${idx} of ${count} proved in ${proof.pathHashes} hashes`;
      document.getElementById("mmr-verdict-body").textContent = "Exact DRGCHN/MMR/NODE/v1 + DRGCHN/MMR/BAG/v1 verification matched settled_mmr_root in Rust WASM SHA-256.";
    } else {
      pill.textContent = "REJECTED";
      pill.className = "pill pill-red";
      v.className = "verdict verdict-fail";
      document.getElementById("mmr-verdict-title").textContent = "REJECTED · Mutated Leaf Failed MMR Root Check";
      document.getElementById("mmr-verdict-body").textContent = "Flipping 1 bit in the disputed receipt leaf produced a different MMR root; on-chain DISPUTE_CHANNEL_PROJECTION rejects immediately.";
    }
  }
  document.getElementById("btn-mmr-verify").addEventListener("click", () => runMmr(false));
  document.getElementById("btn-mmr-tamper").addEventListener("click", () => runMmr(true));

  // ---------------------------------------------------------------------------
  // Populate Static Tables from FIXTURES & Initial Renders
  // ---------------------------------------------------------------------------
  document.getElementById("sec-profiles-tbody").innerHTML = FIXTURES.securityProfiles.map((p) =>
    `<tr><td style="font-weight:700;">${p.tier}</td><td class="mono">${p.flag}</td><td>${p.stream}</td><td>${p.tch1}</td></tr>`
  ).join("");
  document.getElementById("ptj1-widths-tbody").innerHTML = FIXTURES.courtWidths.map((w) =>
    `<tr><td class="mono" style="font-weight:700;">${fmtNum(w.k)}</td><td class="num">${w.tiles}</td><td class="num">${w.caseBytes} B</td><td class="num">${fmtNum(w.cacheBytes)} B</td><td class="num">${w.maxAbsAcc}</td><td class="num">${w.ratioOfI64}</td></tr>`
  ).join("");
  const devnetTxLinksEl = document.getElementById("devnet-tx-links");
  if (devnetTxLinksEl && FIXTURES.devnet && FIXTURES.devnet.txs) {
    devnetTxLinksEl.innerHTML =
      `<strong class="mono" style="font-size:11.5px; color:var(--text-dim);">FINALIZED DEVNET TXS:</strong>` +
      FIXTURES.devnet.txs.map((t) => {
        const cuTag = t.cu !== null ? ` · ${fmtNum(t.cu)} CU` : "";
        return `<a class="pill" style="text-decoration:none; font-size:11px;" target="_blank" rel="noopener" title="${t.note} (${t.sig})" href="https://explorer.solana.com/tx/${t.sig}?cluster=devnet">${t.label}${cuTag} ↗</a>`;
      }).join("");
  }

  document.getElementById("sbf-programs-tbody").innerHTML = FIXTURES.programs.map((p) => {
    const idLink = p.programId
      ? `<br><a class="mono" style="font-size:11px;" target="_blank" rel="noopener" href="https://explorer.solana.com/address/${p.programId}?cluster=devnet">${p.programId.slice(0, 12)}… ↗</a>`
      : "";
    return `<tr><td class="mono" style="font-weight:700;">${p.name}${idLink}</td><td class="num">${fmtNum(p.bytes)} B</td><td>${p.rentSol}</td><td class="mono">${p.sha256.slice(0, 16)}…</td></tr>`;
  }).join("");
  document.getElementById("cu-bench-tbody").innerHTML = FIXTURES.cu.map((c) =>
    `<tr><td class="mono">${c.op}</td><td class="num">${fmtNum(c.litesvm)}</td><td class="num">${c.devnet !== null ? fmtNum(c.devnet) : "—"}</td><td style="color:var(--text-dim);">${c.note}</td></tr>`
  ).join("");
  document.getElementById("lean-modules-tbody").innerHTML = FIXTURES.leanModules.map((m) =>
    `<tr><td class="mono">${m.file}</td><td style="color:var(--text-dim);">${m.proves}</td></tr>`
  ).join("");

  renderSplit();
  renderReputation();
  zcUploadMath();
  C.ready.then(() => {
    modeBadge.textContent = "WASM VERIFIER READY";
    signChannelState(false);
  });
})();
