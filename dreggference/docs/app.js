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

  // Decodes by the account layouts of this tree (`dreggference-wire`). An account that carries a
  // known discriminator at another size is reported by discriminator and size only.
  function decodeOnChainAccount(pubkey, raw) {
    const tag8 = raw.length >= 8 ? String.fromCharCode(...raw.slice(0, 8)) : "";
    const short = `${pubkey.slice(0, 10)}…`;
    const otherLayout = (kind, want) => ({ kind: "Other", summary: `${short} | ${tag8} ${raw.length} B (this tree's ${kind} is ${want} B)` });
    if (tag8 === "DRGCONF4") {
      if (raw.length < 178) return otherLayout("ProtocolConfig", 178);
      const treasuryBps = C.readU16LE(raw, 136);
      const slashBps = C.readU16LE(raw, 138);
      const activeOps = C.readU32LE(raw, 172);
      return { kind: "ProtocolConfig", summary: `${short} | DRGCONF4 active_ops=${activeOps} treasury=${treasuryBps}bps (0 for $DREGG) slash=${slashBps}bps` };
    }
    if (tag8 === "DRGREG02" && raw.length >= 13) {
      const count = C.readU32LE(raw, 8);
      return { kind: "OperatorRegistry", summary: `${short} | DRGREG02 operators=${count}` };
    }
    if (tag8 === "DRGMODL2") {
      if (raw.length < 206) return otherLayout("ModelRecord", 206);
      const modelId = C.readU64LE(raw, 8);
      const k = C.readU32LE(raw, 84);
      const n = C.readU32LE(raw, 88);
      const numLayers = C.readU32LE(raw, 96);
      const adm = raw[100];
      const royalty = C.readU16LE(raw, 133);
      const shape = numLayers > 1 ? `manifest(${numLayers} matrices)` : `${k}x${n}`;
      return { kind: "ModelRecord", summary: `model #${modelId} | ${shape} admissible=${adm} royalty=${royalty}bps` };
    }
    if (tag8 === "DRGOPBD4") {
      if (raw.length < 168) return otherLayout("OperatorBond", 168);
      const op = C.bytesToBase58(raw.slice(8, 40));
      const bonded = C.readU64LE(raw, 72);
      const unbonding = C.readU64LE(raw, 80);
      const clean = C.readU64LE(raw, 112);
      const slashed = C.readU32LE(raw, 136);
      const disputes = C.readU32LE(raw, 144);
      const active = raw[157];
      return { kind: "OperatorBond", summary: `op=${op.slice(0, 10)}… | bonded=${bonded} unbonding=${unbonding} clean=${clean} slashed=${slashed} active_disputes=${disputes} active=${active}` };
    }
    if (tag8 === "DRGTAB01") {
      if (raw.length !== 416) return otherLayout("TabEscrow", 416);
      const worker = C.bytesToBase58(raw.slice(72, 104));
      const settled = C.readU32LE(raw, 296);
      const maxTicks = C.readU32LE(raw, 300);
      const unitPrice = C.readU64LE(raw, 304);
      const expiry = C.readU64LE(raw, 312);
      const grace = C.readU64LE(raw, 320);
      const sol = raw.slice(336, 368).every((v) => v === 0);
      const modelId = C.readU64LE(raw, 368);
      const status = raw[376] === 0 ? "Open" : "Expiring";
      return { kind: "TabEscrow", summary: `${short} | DRGTAB01 model=#${modelId} worker=${worker.slice(0, 8)}… ticks=${settled}/${maxTicks} unit_price=${unitPrice} ${sol ? "SOL" : "token"} expiry=${expiry}+${grace} ${status}` };
    }
    if (tag8 === "DRGBDC01" && raw.length === 153) {
      const deadline = C.readU64LE(raw, 144);
      return { kind: "DisputeRecord", summary: `${short} | DRGBDC01 bond dispute deadline_slot=${deadline}` };
    }
    if (tag8 === "DRGOPSL1") {
      return { kind: "SlashedMarker", summary: `${short} | DRGOPSL1 receipt slashed` };
    }
    if (tag8 === "DRGNDID1") {
      if (raw.length < 219) return otherLayout("OperatorNodeIdentity", 219);
      const op = C.bytesToBase58(raw.slice(8, 40));
      return { kind: "OperatorIdentity", summary: `op=${op.slice(0, 10)}… | DRGNDID1 verified=${raw[217]}` };
    }
    if (tag8 === "DRGEDJB1" && raw.length >= 10) {
      const purpose = raw[8];
      const purposeName = purpose === 1 ? "POP" : purpose === 2 ? "COMPUTATIONAL_FAULT" : purpose === 3 ? "EQUIVOCATION" : `purpose=${purpose}`;
      return { kind: "DisputeRecord", summary: `${short} | DRGEDJB1 ${purposeName}` };
    }
    return { kind: "Other", summary: `${short} | ${tag8.replace(/[^ -~]/g, "?")} ${raw.length} B` };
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

      const counts = { ProtocolConfig: 0, ModelRecord: 0, OperatorBond: 0, TabEscrow: 0, DisputeRecord: 0, SlashedMarker: 0 };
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
        ["DRGTAB01 Escrows", `${counts.TabEscrow}`],
        ["Slashes / Open Disputes", `${counts.SlashedMarker} / ${counts.DisputeRecord}`],
      ].map(([k, v]) => `<div class="kpi"><div class="kpi-label">${k}</div><div class="kpi-val">${v}</div></div>`).join("");
      rpcAccountLog.replaceChildren(...lines.map(logLine));
      rpcLiveResults.style.display = "block";
      rpcStatusText.textContent = `Live RPC sync complete on ${url}.`;
    } catch (err) {
      rpcStatusText.textContent = `RPC unreachable (${err.message}). The offline verifier remains active.`;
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
    tkLog("log-ok", `Generated Devnet burner keypair ${activeWallet.publicKeyBase58}`);
    updateWalletDebug();
  });
  document.getElementById("btn-wallet-debug").addEventListener("click", () => {
    const show = walletDebugPre.style.display === "none";
    walletDebugPre.style.display = show ? "block" : "none";
    if (show) updateWalletDebug();
  });

  // ---------------------------------------------------------------------------
  // TAB 1: Claim Split, Reputation Weight, and the PayWord Tick Inspector
  // ---------------------------------------------------------------------------
  let payInDregg = true;
  const btnPayDregg = document.getElementById("btn-pay-dregg");
  const btnPaySol = document.getElementById("btn-pay-sol");
  const claimPayoutInput = document.getElementById("claim-payout");
  const royaltySlider = document.getElementById("royalty-bps");
  const royaltyLabel = document.getElementById("royalty-label");
  const splitBody = document.getElementById("split-table-body");

  // compute_payment_split with treasury_bps = DEFAULT_TREASURY_BPS (1,500).
  function renderSplit() {
    const total = BigInt(Math.max(1, Math.floor(Number(claimPayoutInput.value) || 10000000)));
    const royaltyBps = BigInt(royaltySlider.value);
    royaltyLabel.textContent = `${(Number(royaltyBps) / 100).toFixed(2)}% (${royaltyBps} bps)`;
    const creator = (total * royaltyBps) / 10_000n;
    const net = total - creator;
    const treasury = payInDregg ? 0n : (net * 1_500n) / 10_000n;
    const worker = net - treasury;
    const conserved = creator + worker + treasury === total;
    const pct = (x) => `${((Number(x) / Number(total)) * 100).toFixed(2)}%`;

    const rows = [
      ["Worker", payInDregg ? "100% of net (into the bond vault if auto-compounding)" : "85% of net", worker.toString(), pct(worker)],
      ["Protocol Treasury", payInDregg ? "0% ($DREGG escrow)" : "15% of net", treasury.toString(), pct(treasury)],
      ["Model Creator", `${royaltyBps} bps of the payout`, creator.toString(), pct(creator)],
      ["Conservation", conserved ? "creator + worker + treasury == payout" : "ERROR", total.toString(), "100.00%"],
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
  claimPayoutInput.addEventListener("input", renderSplit);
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

  const tkLogEl = document.getElementById("tk-log");
  const tkLogs = [];
  function tkLog(cls, text) {
    tkLogs.unshift({ cls, text });
    tkLogEl.replaceChildren(...tkLogs.slice(0, 14).map(logLine));
  }
  function setTkVerdict(kind, title, body, pillText) {
    const v = document.getElementById("tk-verdict");
    const pill = document.getElementById("tk-status-pill");
    v.className = "verdict " + (kind === "pass" ? "verdict-pass" : "verdict-fail");
    document.getElementById("tk-verdict-title").textContent = title;
    document.getElementById("tk-verdict-body").textContent = body;
    pill.textContent = pillText;
    pill.className = "pill " + (kind === "pass" ? "pill-green" : "pill-red");
  }

  // The known-answer chain: pay_root = H^3(seed), tick k reveals H^(3 - k)(seed).
  const KAT = FIXTURES.paywordKat;
  const KAT_MAX_TICKS = KAT.chain.length;
  const KAT_TAB_ID = C.hexToBytes(KAT.tabId);
  const KAT_CHAIN_ID = C.hexToBytes(KAT.chainId);
  const KAT_SEED = C.hexToBytes(KAT.seed);
  // The allowance id only routes a frame; it is not an input of the hash chain.
  const DEMO_ALLOWANCE_ID = new Uint8Array(32).fill(0x44);

  function katPreimage(tick) {
    return C.paywordIterate(KAT_TAB_ID, KAT_CHAIN_ID, KAT_SEED, KAT_MAX_TICKS - tick);
  }

  function verifyTickChain(tamper) {
    const keccakOk = C.bytesToHex(C.keccak256(new Uint8Array(0))) === KAT.keccakEmpty;
    const computed = [];
    let cur = KAT_SEED;
    for (let i = 0; i < KAT_MAX_TICKS; i++) {
      cur = C.paywordStep(KAT_TAB_ID, KAT_CHAIN_ID, cur);
      computed.push(C.bytesToHex(cur));
    }
    const katOk = keccakOk && computed.every((h, i) => h === KAT.chain[i]);
    const payRoot = cur;
    const upTo = Math.min(KAT_MAX_TICKS, Math.max(1, Math.floor(Number(document.getElementById("tk-tick").value) || KAT_MAX_TICKS)));
    const unitPrice = BigInt(Math.max(1, Math.floor(Number(document.getElementById("tk-unit-price").value) || 100000)));
    const verifier = C.tabTickVerifier({
      tabId: KAT_TAB_ID,
      allowanceId: DEMO_ALLOWANCE_ID,
      chainId: KAT_CHAIN_ID,
      payRoot,
      maxTicks: KAT_MAX_TICKS,
      unitPrice,
    });
    let frame = null;
    let result = null;
    for (let tick = 1; tick <= upTo; tick++) {
      frame = C.tabTickFrame(KAT_TAB_ID, DEMO_ALLOWANCE_ID, tick, katPreimage(tick));
      if (tamper && tick === upTo) frame[107] ^= 0x01;
      result = verifier.verifyWireTick(frame);
      if (result.err) break;
    }
    document.getElementById("tk-root-hex").textContent = `pay_root=${C.bytesToHex(payRoot)}`;
    document.getElementById("tk-frame-hex").textContent = `${C.bytesToHex(frame)} (${frame.length} B)`;
    document.getElementById("tk-meta").textContent =
      `highest_tick=${verifier.highestTick}/${KAT_MAX_TICKS} | accrued=${verifier.accruedPayout()} | known answers ${katOk ? "match" : "MISMATCH"}`;

    if (!katOk) {
      setTkVerdict("fail", "ERROR · Keccak-256 known answers do not match", "The JS Keccak-256 disagrees with the dregg-tab vectors.", "ERROR");
    } else if (result.err) {
      setTkVerdict(
        "fail",
        `REJECTED · ${result.err} at tick ${upTo}`,
        `The frame's preimage does not hash to the verifier's highest preimage, so the tick is refused and the voucher stays at tick ${verifier.highestTick}.`,
        "REJECTED"
      );
      tkLog("log-err", `Tick ${upTo} with one flipped bit refused: ${result.err}; highest_tick=${verifier.highestTick}`);
    } else {
      setTkVerdict(
        "pass",
        `VERIFIED · ${upTo} of ${KAT_MAX_TICKS} ticks, ${verifier.accruedPayout()} atomic units owed`,
        "Each 108 B frame hashed back to the previous preimage; the three chain values equal the dregg-tab known answers.",
        `TICK ${verifier.highestTick}`
      );
      tkLog("log-ok", `Verified ticks 1..${upTo}; voucher=(tick ${verifier.highestTick}, ${C.bytesToHex(verifier.highestPreimage).slice(0, 16)}…)`);
    }
  }

  document.getElementById("btn-tk-verify").addEventListener("click", () => verifyTickChain(false));
  document.getElementById("btn-tk-tamper").addEventListener("click", () => verifyTickChain(true));
  document.getElementById("btn-tk-sign-open").addEventListener("click", async () => {
    await C.ready;
    if (!activeWallet) {
      activeWallet = await W.createBurnerWallet();
      walletPill.textContent = `Burner (solana:devnet) · ${activeWallet.publicKeyBase58.slice(0, 6)}…${activeWallet.publicKeyBase58.slice(-4)}`;
      walletPill.className = "pill pill-green";
    }
    const progStr = progCoreInput.value.trim();
    const programId = progStr ? C.base58ToBytes(progStr, 32) : C.sha256(C.asciiBytes("dreggference-program-preview"));
    // Placeholder counterparty bytes. A real open reads `worker` and `worker_ed448_id` from the
    // worker's on-chain OperatorNodeIdentity.
    const workerBytes = C.sha256(C.asciiBytes("preview-worker"));
    const workerEd448Id = C.sha256(C.asciiBytes("preview-worker-ed448-id"));
    const payerPqRoot = C.sha256(C.asciiBytes("preview-payer-pq-root"));
    const allowanceId = C.randomBytes(32);
    const nonce = C.randomBytes(32);
    const seed = C.randomBytes(32);
    const maxTicks = 64;
    const unitPrice = BigInt(Math.max(1, Math.floor(Number(document.getElementById("tk-unit-price").value) || 100000)));
    // The payer derives the escrow address, then chain_id, then pay_root, and only then opens.
    const tabPda = C.findProgramAddress([C.asciiBytes("pqtab"), activeWallet.publicKeyBytes, nonce], programId).address;
    const chainId = C.tabChainId(tabPda, allowanceId, payerPqRoot, workerBytes, workerEd448Id);
    const payRoot = C.paywordIterate(tabPda, chainId, seed, maxTicks);
    const built = C.buildOpenPqTabSolIx({
      programIdBytes: programId,
      payerBytes: activeWallet.publicKeyBytes,
      workerBytes,
      nonce,
      allowanceId,
      payRoot,
      maxTicks,
      unitPrice,
      expirySlot: 1_000_000n,
      claimGraceSlots: 150n,
      payerPqRoot,
      workerEd448Id,
      modelId: 1,
    });
    const blockhash = C.bytesToBase58(C.sha256(C.asciiBytes("dreggference-tab-preview")));
    const unsignedTx = C.buildUnsignedLegacyTx(activeWallet.publicKeyBytes, blockhash, [built.instruction]);
    const signedBytes = await activeWallet.signTransaction(unsignedTx);
    const sigOk = await C.solanaL1Verify(activeWallet.publicKeyBytes, unsignedTx.message, signedBytes.subarray(1, 65));
    document.getElementById("tk-root-hex").textContent = `tab=${built.tabPdaBase58} | pay_root=${C.bytesToHex(payRoot)}`;
    document.getElementById("tk-meta").textContent =
      `OPEN_PQ_TAB (op 26) body=${built.body.length} B accounts=${built.instruction.accounts.length} signed_tx=${signedBytes.length} B | deposit=${BigInt(maxTicks) * unitPrice} lamports | sig_valid=${sigOk}`;
    setTkVerdict(
      sigOk ? "pass" : "fail",
      sigOk ? `SIGNED · OPEN_PQ_TAB (op 26) legacy tx (${signedBytes.length} B)` : "SIGNATURE FAILED",
      `Derived escrow PDA ${built.tabPdaBase58}, chain_id, and pay_root = H^${maxTicks}(seed). The transaction is a preview and is not sent; its worker fields are placeholder bytes.`,
      sigOk ? `SIGNED ${signedBytes.length} B` : "ERR"
    );
    tkLog("log-ok", `Signed OPEN_PQ_TAB preview (${signedBytes.length} B, signer=${activeWallet.name})`);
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
      zcChecksRow("sk_RLWE Decryptions", `Unchanged at ${skAfter}`, "—", true),
    ].join("");
    zcSetVerdict("fail", `REJECTED in ${dt.toFixed(2)} ms · 0 Secret-Key Reads`, `The pre-decrypt check caught ${attack} before decryption; sk_decryptions stayed at ${skAfter}.`, "REJECTED");
    zcLog("log-info", `Tamper #${st.tamperCount} (${attack}) rejected at ${got.stage} in ${dt.toFixed(2)} ms; sk_reads=${skAfter}`);
  });

  // ---------------------------------------------------------------------------
  // TAB 3: Claim Checkpoints and Two-Phase Expiry
  // ---------------------------------------------------------------------------
  const MIN_CLAIM_GRACE_SLOTS = 150;

  function readInt(id, fallback) {
    const v = Math.floor(Number(document.getElementById(id).value));
    return Number.isFinite(v) ? v : fallback;
  }

  function setCpVerdict(ok, title, body, pillText) {
    const pill = document.getElementById("cp-status-pill");
    document.getElementById("cp-verdict").className = "verdict " + (ok ? "verdict-pass" : "verdict-fail");
    document.getElementById("cp-verdict-title").textContent = title;
    document.getElementById("cp-verdict-body").textContent = body;
    pill.textContent = pillText;
    pill.className = "pill " + (ok ? "pill-green" : "pill-red");
  }

  function planClaims(singleJump) {
    const settled = Math.max(0, readInt("cp-settled", 0));
    const voucher = Math.max(0, readInt("cp-voucher", 10000));
    const expiry = Math.max(1, readInt("cp-expiry", 5000));
    const grace = readInt("cp-grace", MIN_CLAIM_GRACE_SLOTS);
    const tbody = document.getElementById("cp-tbody");
    const meta = document.getElementById("cp-expiry-meta");

    if (grace < MIN_CLAIM_GRACE_SLOTS) {
      tbody.innerHTML = "";
      meta.textContent = "—";
      setCpVerdict(false, "REJECTED · InvalidTerms", `OPEN_PQ_TAB refuses claim_grace_slots below ${MIN_CLAIM_GRACE_SLOTS}.`, "REJECTED");
      return;
    }
    const initiateAt = expiry + grace + 1;
    meta.textContent =
      `INITIATE_TAB_EXPIRY accepted from slot ${fmtNum(initiateAt)} (slot > expiry_slot + claim_grace_slots) | ` +
      `FINALIZE_TAB_EXPIRY accepted from slot ${fmtNum(initiateAt + MIN_CLAIM_GRACE_SLOTS)} if initiated at the first chance | ` +
      `claims land for at least ${fmtNum(grace + MIN_CLAIM_GRACE_SLOTS)} slots after expiry_slot`;

    if (voucher <= settled) {
      tbody.innerHTML = "";
      setCpVerdict(false, "REJECTED · StaleOrOutOfRange", "A claim must name a tick above settled_tick.", "REJECTED");
      return;
    }
    if (singleJump) {
      const delta = voucher - settled;
      tbody.innerHTML = "";
      if (delta > C.MAX_CLAIM_STEP_TICKS) {
        setCpVerdict(false, "REJECTED · StepTooLarge", `One claim of ${fmtNum(delta)} steps exceeds the ${fmtNum(C.MAX_CLAIM_STEP_TICKS)}-step cap and is refused before any hashing.`, "REJECTED");
      } else {
        setCpVerdict(true, `ACCEPTED · One claim of ${fmtNum(delta)} steps`, "The gap is within the step cap, so a single claim lands the voucher.", "1 CLAIM");
      }
      return;
    }
    const ticks = C.tabClaimCheckpointTicks(settled, voucher);
    let prev = settled;
    let total = 0;
    tbody.innerHTML = ticks.map((tick, i) => {
      const delta = tick - prev;
      prev = tick;
      total += delta;
      return `<tr><td>${i + 1}</td><td class="num">${fmtNum(tick)}</td><td class="num">${fmtNum(delta)}</td><td class="num">${fmtNum(delta * C.PAYWORD_STEP_CU)}</td></tr>`;
    }).join("");
    setCpVerdict(
      true,
      `PLANNED · ${ticks.length} claim${ticks.length === 1 ? "" : "s"} for ${fmtNum(total)} ticks`,
      `Each claim hashes at most ${fmtNum(C.MAX_CLAIM_STEP_TICKS)} steps. The worker derives every earlier checkpoint preimage by hashing its highest preimage forward.`,
      `${ticks.length} CLAIM${ticks.length === 1 ? "" : "S"}`
    );
  }
  document.getElementById("btn-cp-plan").addEventListener("click", () => planClaims(false));
  document.getElementById("btn-cp-jump").addEventListener("click", () => planClaims(true));

  // ---------------------------------------------------------------------------
  // Populate Static Tables from FIXTURES & Initial Renders
  // ---------------------------------------------------------------------------
  document.getElementById("sec-profiles-tbody").innerHTML = FIXTURES.securityProfiles.map((p) =>
    `<tr><td style="font-weight:700;">${p.tier}</td><td class="mono">${p.flag}</td><td>${p.params}</td><td>${p.security}</td><td>${p.upload}</td></tr>`
  ).join("");
  const devnetTxLinksEl = document.getElementById("devnet-tx-links");
  if (devnetTxLinksEl && FIXTURES.devnet && FIXTURES.devnet.txs) {
    devnetTxLinksEl.innerHTML =
      `<strong class="mono" style="font-size:11.5px; color:var(--text-dim);">FINALIZED DEVNET TXS (deployed build):</strong>` +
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
  const cuCell = (v) => (v === null ? "not yet measured" : v);
  document.getElementById("cu-bench-tbody").innerHTML = FIXTURES.cu.map((c) =>
    `<tr><td class="mono">${c.op}</td><td class="num">${cuCell(c.litesvm)}</td><td class="num">${cuCell(c.devnet)}</td><td style="color:var(--text-dim);">${c.note}</td></tr>`
  ).join("");
  document.getElementById("lean-modules-tbody").innerHTML = FIXTURES.leanModules.map((m) =>
    `<tr><td class="mono">${m.file}</td><td style="color:var(--text-dim);">${m.proves}</td></tr>`
  ).join("");

  document.getElementById("lean-module-count").textContent = `${FIXTURES.leanModules.length} Modules`;

  renderSplit();
  renderReputation();
  zcUploadMath();
  C.ready.then(() => {
    modeBadge.textContent = "VERIFIER READY";
    verifyTickChain(false);
  });
})();
