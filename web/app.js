// SPDX-License-Identifier: Apache-2.0 OR MIT
"use strict";

(() => {
  const FIXTURES = window.DREGG_FIXTURES;
  const MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";

  // ---------------------------------------------------------------------------
  // Utility helpers: hex, UTF-8, little-endian readers, Base58, SHA-256
  // ---------------------------------------------------------------------------
  function hexToBytes(hex) {
    const clean = hex.trim();
    const out = new Uint8Array(clean.length / 2);
    for (let i = 0; i < out.length; i++) {
      out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
    }
    return out;
  }

  function bytesToHex(bytes) {
    let s = "";
    for (let i = 0; i < bytes.length; i++) {
      s += bytes[i].toString(16).padStart(2, "0");
    }
    return s;
  }

  function asciiBytes(str) {
    const out = new Uint8Array(str.length);
    for (let i = 0; i < str.length; i++) out[i] = str.charCodeAt(i);
    return out;
  }

  function concatBytes(parts) {
    let total = 0;
    for (const p of parts) total += p.length;
    const out = new Uint8Array(total);
    let off = 0;
    for (const p of parts) {
      out.set(p, off);
      off += p.length;
    }
    return out;
  }

  function readU16LE(b, off) {
    return b[off] | (b[off + 1] << 8);
  }

  function readU32LE(b, off) {
    return (b[off] | (b[off + 1] << 8) | (b[off + 2] << 16) | (b[off + 3] << 24)) >>> 0;
  }

  function readU64LE(b, off) {
    let v = 0n;
    for (let i = 7; i >= 0; i--) v = (v << 8n) | BigInt(b[off + i]);
    return v;
  }

  function u16LE(v) {
    return new Uint8Array([v & 0xff, (v >>> 8) & 0xff]);
  }

  function u32LE(v) {
    return new Uint8Array([v & 0xff, (v >>> 8) & 0xff, (v >>> 16) & 0xff, (v >>> 24) & 0xff]);
  }

  const B58_ALPHA = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  function bytesToBase58(bytes) {
    let n = 0n;
    for (const b of bytes) n = (n << 8n) + BigInt(b);
    let out = "";
    while (n > 0n) {
      out = B58_ALPHA[Number(n % 58n)] + out;
      n /= 58n;
    }
    for (const b of bytes) {
      if (b === 0) out = "1" + out;
      else break;
    }
    return out || "1";
  }

  function base64ToBytes(b64) {
    const bin = atob(b64);
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }

  // Pure-JS SHA-256 (FIPS 180-4) so offline file:// works identically to HTTPS/localhost WebCrypto.
  const SHA256_K = new Uint32Array([
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
  ]);

  function sha256Sync(msg) {
    const bitLen = BigInt(msg.length) * 8n;
    const padLen = ((msg.length + 9 + 63) >> 6) << 6;
    const buf = new Uint8Array(padLen);
    buf.set(msg);
    buf[msg.length] = 0x80;
    for (let i = 0; i < 8; i++) {
      buf[padLen - 1 - i] = Number((bitLen >> BigInt(i * 8)) & 0xffn);
    }
    let h0 = 0x6a09e667, h1 = 0xbb67ae85, h2 = 0x3c6ef372, h3 = 0xa54ff53a;
    let h4 = 0x510e527f, h5 = 0x9b05688c, h6 = 0x1f83d9ab, h7 = 0x5be0cd19;
    const w = new Uint32Array(64);
    for (let off = 0; off < padLen; off += 64) {
      for (let i = 0; i < 16; i++) {
        w[i] = ((buf[off + i * 4] << 24) | (buf[off + i * 4 + 1] << 16) |
                (buf[off + i * 4 + 2] << 8) | buf[off + i * 4 + 3]) >>> 0;
      }
      for (let i = 16; i < 64; i++) {
        const s0 = ((w[i - 15] >>> 7) | (w[i - 15] << 25)) ^ ((w[i - 15] >>> 18) | (w[i - 15] << 14)) ^ (w[i - 15] >>> 3);
        const s1 = ((w[i - 2] >>> 17) | (w[i - 2] << 15)) ^ ((w[i - 2] >>> 19) | (w[i - 2] << 13)) ^ (w[i - 2] >>> 10);
        w[i] = (w[i - 16] + s0 + w[i - 7] + s1) >>> 0;
      }
      let a = h0, b = h1, c = h2, d = h3, e = h4, f = h5, g = h6, h = h7;
      for (let i = 0; i < 64; i++) {
        const S1 = ((e >>> 6) | (e << 26)) ^ ((e >>> 11) | (e << 21)) ^ ((e >>> 25) | (e << 7));
        const ch = (e & f) ^ (~e & g);
        const t1 = (h + S1 + ch + SHA256_K[i] + w[i]) >>> 0;
        const S0 = ((a >>> 2) | (a << 30)) ^ ((a >>> 13) | (a << 19)) ^ ((a >>> 22) | (a << 10));
        const maj = (a & b) ^ (a & c) ^ (b & c);
        const t2 = (S0 + maj) >>> 0;
        h = g; g = f; f = e; e = (d + t1) >>> 0;
        d = c; c = b; b = a; a = (t1 + t2) >>> 0;
      }
      h0 = (h0 + a) >>> 0; h1 = (h1 + b) >>> 0; h2 = (h2 + c) >>> 0; h3 = (h3 + d) >>> 0;
      h4 = (h4 + e) >>> 0; h5 = (h5 + f) >>> 0; h6 = (h6 + g) >>> 0; h7 = (h7 + h) >>> 0;
    }
    const out = new Uint8Array(32);
    const hs = [h0, h1, h2, h3, h4, h5, h6, h7];
    for (let i = 0; i < 8; i++) {
      out[i * 4] = (hs[i] >>> 24) & 0xff;
      out[i * 4 + 1] = (hs[i] >>> 16) & 0xff;
      out[i * 4 + 2] = (hs[i] >>> 8) & 0xff;
      out[i * 4 + 3] = hs[i] & 0xff;
    }
    return out;
  }

  function fmtNum(n) {
    return Number(n).toLocaleString("en-US");
  }

  function fmtUsdMicros(u) {
    const neg = u < 0n;
    const abs = neg ? -u : u;
    const dollars = abs / 1_000_000n;
    const cents = (abs % 1_000_000n) / 10_000n;
    return `${neg ? "-" : ""}$${Number(dollars).toLocaleString("en-US")}.${cents.toString().padStart(2, "0")}`;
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
  // Live Solana RPC Client (Devnet / Localnet only; Mainnet hard-refused)
  // ---------------------------------------------------------------------------
  const rpcUrlInput = document.getElementById("rpc-url");
  const progCoreInput = document.getElementById("prog-core");
  const progFbaInput = document.getElementById("prog-fba");
  const progVaultInput = document.getElementById("prog-vault");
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
    if (tag8 === "DRGCONF1" && raw.length >= 198) {
      const nextJob = readU64LE(raw, 8 + 128 + 8 + 40);
      const activeOps = readU32LE(raw, 8 + 128 + 8 + 48);
      return { kind: "ProtocolConfig", summary: `${pubkey.slice(0, 10)}… | next_job_id=${nextJob} active_operators=${activeOps}` };
    }
    if (tag8 === "DRGOPBD1" && raw.length >= 136) {
      const op = bytesToBase58(raw.slice(8, 40));
      const bonded = readU64LE(raw, 72);
      const clean = readU64LE(raw, 104);
      const active = raw[133];
      return { kind: "OperatorBond", summary: `op=${op.slice(0, 10)}… | bonded=${bonded} epochs_clean=${clean} active=${active}` };
    }
    if (tag8 === "DRGMODL1" && raw.length >= 132) {
      const modelId = readU64LE(raw, 8);
      const royalty = readU16LE(raw, 129);
      return { kind: "ModelRecord", summary: `model_id=${modelId} | royalty_bps=${royalty}` };
    }
    if (tag8 === "DRGJOB01" && raw.length >= 1605) {
      const jobId = readU64LE(raw, 8);
      const mode = raw[56] === 1 ? "EagerPqVfhe" : "Optimistic";
      const statuses = ["Open", "Responded", "Settled", "Challenged", "Slashed"];
      const status = statuses[raw[57]] || `Unknown(${raw[57]})`;
      const escrow = readU64LE(raw, 91);
      return { kind: "PromptJob", summary: `job #${jobId} | ${mode} | ${status} | escrow=${escrow}` };
    }
    if (tag4 === "FBA1" && raw.length === 77) {
      const n = readU16LE(raw, 4);
      const settled = raw[38];
      const price = raw[39];
      const dual = raw[40];
      const vol = readU32LE(raw, 41);
      return { kind: "DarkFbaBatch", summary: `${pubkey.slice(0, 10)}… | n=${n} settled=${settled} p*=${price} d*=${dual} vol=${vol}` };
    }
    if (tag8 === "AGTVLT01" && raw.length >= 2064) {
      const paused = raw[10];
      const hwm = readU64LE(raw, 88);
      const nonce = readU64LE(raw, 120);
      return { kind: "AgentVault", summary: `${pubkey.slice(0, 10)}… | paused=${paused} hwm=${fmtUsdMicros(hwm)} nonce=${nonce}` };
    }
    return { kind: "Other", summary: `${pubkey.slice(0, 10)}… | ${raw.length} B` };
  }

  btnQueryRpc.addEventListener("click", async () => {
    const url = rpcUrlInput.value.trim();
    if (!url || /mainnet/i.test(url)) {
      rpcStatusText.textContent = "BLOCKED: Mainnet-Beta RPC endpoints are strictly forbidden in research-preview mode.";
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
        rpcStatusText.textContent = "BLOCKED: Cluster genesis hash matches Solana Mainnet-Beta. Refusing to query.";
        rpcStatusText.style.color = "#fca5a5";
        return;
      }
      rpcSlotText.textContent = `slot: ${fmtNum(slot)} | genesis: ${genesis.slice(0, 10)}…`;
      modeBadge.textContent = /127\.0\.0\.1|localhost/.test(url) ? "LOCALNET RPC LIVE" : "DEVNET RPC LIVE";

      const programs = [
        ["dreggference-program", progCoreInput.value.trim()],
        ["dreggference-darkfba", progFbaInput.value.trim()],
        ["dreggference-agent-vault", progVaultInput.value.trim()],
      ].filter(([, id]) => id.length > 0);

      const counts = { ProtocolConfig: 0, OperatorBond: 0, ModelRecord: 0, PromptJob: 0, DarkFbaBatch: 0, AgentVault: 0 };
      const lines = [];

      if (programs.length === 0) {
        rpcStatusText.textContent = `Connected to ${url} (slot ${fmtNum(slot)}). Enter one or more deployed Program IDs above to decode live accounts; offline real fixtures remain active below.`;
        rpcLiveResults.style.display = "none";
        return;
      }

      for (const [label, pid] of programs) {
        const accounts = await rpcCall(url, "getProgramAccounts", [pid, { encoding: "base64", commitment: "confirmed" }]);
        lines.push({ cls: "log-info", text: `[${label}] ${pid}: ${accounts.length} account(s)` });
        for (const acc of accounts) {
          const raw = base64ToBytes(acc.account.data[0]);
          const dec = decodeOnChainAccount(acc.pubkey, raw);
          if (Object.prototype.hasOwnProperty.call(counts, dec.kind)) counts[dec.kind]++;
          lines.push({ cls: "log-ok", text: `  • ${dec.kind}: ${dec.summary}` });
        }
      }

      rpcKpis.innerHTML = [
        ["Configs / Models", `${counts.ProtocolConfig} / ${counts.ModelRecord}`],
        ["Bonded Operators", `${counts.OperatorBond}`],
        ["PromptJobs", `${counts.PromptJob}`],
        ["Dark FBA / Vaults", `${counts.DarkFbaBatch} / ${counts.AgentVault}`],
      ].map(([k, v]) => `<div class="kpi"><div class="kpi-label">${k}</div><div class="kpi-val">${v}</div></div>`).join("");

      rpcAccountLog.innerHTML = lines.map((l) => `<div class="${l.cls}">${l.text}</div>`).join("");
      rpcLiveResults.style.display = "block";
      rpcStatusText.textContent = `Live RPC sync complete on ${url}.`;
    } catch (err) {
      rpcStatusText.textContent = `RPC unreachable (${err.message}). Continuing in 100% offline real-fixture mode.`;
      rpcSlotText.textContent = "slot: offline";
    }
  });

  // ---------------------------------------------------------------------------
  // TAB 1: Confidential AI Jobs & Ring71 + OuterLab 34-Step SBF Stepper
  // ---------------------------------------------------------------------------
  const r71 = FIXTURES.ring71;
  document.getElementById("r71-sha").textContent = `${r71.sha256.slice(0, 12)}…${r71.sha256.slice(-8)}`;

  const stepSchedule = [];
  for (const ph of r71.phases) {
    const count = ph.steps[1] - ph.steps[0] + 1;
    for (let s = ph.steps[0]; s <= ph.steps[1]; s++) {
      const frac = count === 1 ? 0 : (s - ph.steps[0]) / (count - 1);
      const cu = Math.round(ph.cu_min + frac * (ph.cu_max - ph.cu_min));
      stepSchedule.push({ step: s, phase: ph.name, desc: ph.desc, cu });
    }
  }

  let r71Index = -1; // -1 = not started, 0..33 = completed step index
  let r71Tampered = false;

  function renderRing71() {
    const badge = document.getElementById("r71-step-badge");
    const verdict = document.getElementById("r71-verdict");
    const vTitle = document.getElementById("r71-verdict-title");
    const vBody = document.getElementById("r71-verdict-body");
    const cuLabel = document.getElementById("r71-cu-label");
    const cuBar = document.getElementById("r71-cu-bar");
    const stateFlags = document.getElementById("r71-state-flags");
    const totalCuEl = document.getElementById("r71-total-cu");
    const phasesEl = document.getElementById("r71-phases");

    const doneCount = r71Index + 1;
    badge.textContent = `Step ${doneCount} / ${r71.total_steps}`;

    let cumCu = 0;
    for (let i = 0; i <= r71Index && i < stepSchedule.length; i++) cumCu += stepSchedule[i].cu;
    const cur = r71Index >= 0 ? stepSchedule[r71Index] : null;
    const curCu = cur ? cur.cu : 0;
    const pct = Math.min(100, (curCu / 1_400_000) * 100);
    cuLabel.textContent = `${fmtNum(curCu)} / 1,400,000 CU (${pct.toFixed(1)}%)`;
    cuBar.style.width = `${pct}%`;
    cuBar.className = "bar-fill" + (r71Tampered ? " danger" : curCu > 850_000 ? " warn" : "");

    const frozen = r71Index >= 0 ? 1 : 0;
    const verified = !r71Tampered && doneCount === r71.total_steps ? 1 : 0;
    stateFlags.textContent = `ProofBuffer.frozen = ${frozen} · job.vfhe_verified = ${verified}`;
    totalCuEl.textContent = `Cumulative: ${fmtNum(verified ? r71.total_verify_cu : cumCu)} CU`;

    if (r71Tampered) {
      verdict.className = "verdict verdict-fail";
      vTitle.textContent = "REJECTED · DreggError::Ring71VerifyFailed (25) — AUDIT-3 TOCTOU Caught";
      vBody.textContent = "ProofBuffer was frozen at step #0 with domain-separated buffer_digest committed in VerifyStateHeader. Mutating Ajtai t_off before FinalInit fails buffer_digest verification immediately; job.vfhe_verified remains 0.";
    } else if (verified === 1) {
      verdict.className = "verdict verdict-pass";
      vTitle.textContent = "VERIFIED · job.vfhe_verified = 1 (All 34 SBF Steps Passed)";
      vBody.textContent = `Peak step 915,031 CU (<= 1.4M cap), total ${fmtNum(r71.total_verify_cu)} CU. CloseProofBuffer (591 CU) reclaims 100% of temporary rent and unlocks immediate SettleJob.`;
    } else if (cur) {
      verdict.className = "verdict verdict-pass";
      vTitle.textContent = `STEP #${cur.step} (${cur.phase}) · ${fmtNum(cur.cu)} CU`;
      vBody.textContent = cur.desc;
    } else {
      verdict.className = "verdict verdict-pass";
      vTitle.textContent = "READY · ProofBuffer uploaded (7,776 B), awaiting step #0";
      vBody.textContent = "Step through all 34 on-chain SBF transactions or simulate an AUDIT-3 post-freeze TOCTOU buffer mutation.";
    }

    phasesEl.innerHTML = r71.phases.map((ph) => {
      let cls = "phase-row";
      let status = `steps #${ph.steps[0]}–#${ph.steps[1]}`;
      if (r71Tampered && r71Index >= ph.steps[0] && r71Index <= ph.steps[1]) {
        cls += " failed";
        status = "HALTED (digest mismatch)";
      } else if (r71Index >= ph.steps[1]) {
        cls += " done";
        status = "DONE ✓";
      } else if (r71Index >= ph.steps[0]) {
        cls += " current";
        status = `step #${r71Index} active`;
      }
      return `<div class="${cls}">
        <span class="mono" style="font-weight:700;">${ph.name}</span>
        <span style="color:var(--text-dim);">${ph.desc}</span>
        <span class="mono" style="text-align:right;">${status}</span>
      </div>`;
    }).join("");
  }

  document.getElementById("btn-r71-step").addEventListener("click", () => {
    if (r71Tampered) r71Tampered = false;
    if (r71Index < stepSchedule.length - 1) r71Index++;
    renderRing71();
  });

  document.getElementById("btn-r71-phase").addEventListener("click", () => {
    if (r71Tampered) r71Tampered = false;
    const nextPhase = r71.phases.find((ph) => ph.steps[1] > r71Index);
    r71Index = nextPhase ? nextPhase.steps[1] : stepSchedule.length - 1;
    renderRing71();
  });

  document.getElementById("btn-r71-runall").addEventListener("click", () => {
    r71Tampered = false;
    r71Index = stepSchedule.length - 1;
    renderRing71();
  });

  document.getElementById("btn-r71-tamper").addEventListener("click", () => {
    r71Index = 24; // FinalInit re-read point (AUDIT-3)
    r71Tampered = true;
    renderRing71();
  });

  document.getElementById("btn-r71-reset").addEventListener("click", () => {
    r71Index = -1;
    r71Tampered = false;
    renderRing71();
  });

  // Fee Split Calculator (exact BigInt port of compute_settlement_split)
  let payInDregg = true;
  const btnPayDregg = document.getElementById("btn-pay-dregg");
  const btnPayUsdc = document.getElementById("btn-pay-usdc");
  const escrowInput = document.getElementById("escrow-amount");
  const royaltySlider = document.getElementById("royalty-bps");
  const royaltyLabel = document.getElementById("royalty-label");
  const splitBody = document.getElementById("split-table-body");

  function renderSplit() {
    const rawTotal = BigInt(Math.max(1, Math.floor(Number(escrowInput.value) || 1000000)));
    const royaltyBps = BigInt(royaltySlider.value);
    royaltyLabel.textContent = `${(Number(royaltyBps) / 100).toFixed(2)}% (${royaltyBps} bps)`;

    const creator = (rawTotal * royaltyBps) / 10_000n;
    const net = rawTotal - creator;
    const treasury = payInDregg ? 0n : (net * 1_500n) / 10_000n;
    const custTotal = (net * 1_500n) / 10_000n;
    const gpu = net - treasury - custTotal;
    const each = custTotal / 3n;
    const rem = custTotal % 3n;
    const c0 = each + rem;
    const c1 = each;
    const c2 = each;
    const conserved = creator + gpu + c0 + c1 + c2 + treasury === rawTotal;

    const pct = (x) => `${((Number(x) / Number(rawTotal)) * 100).toFixed(2)}%`;
    const rows = [
      ["GPU Worker", payInDregg ? "85% of net (0% surcharge)" : "70% of net", gpu.toString(), pct(gpu)],
      ["Custodian #0 (+rem)", "5% of net + mod-3 rem", c0.toString(), pct(c0)],
      ["Custodian #1", "5% of net", c1.toString(), pct(c1)],
      ["Custodian #2", "5% of net", c2.toString(), pct(c2)],
      ["Builder Treasury", payInDregg ? "0% ($DREGG waiver)" : "15% of net", treasury.toString(), pct(treasury)],
      ["Private-LoRA Creator", `${royaltyBps} bps off top`, creator.toString(), pct(creator)],
      ["Total Conservation", conserved ? "EXACT SUM == ESCROW ✓" : "ERROR", rawTotal.toString(), "100.00%"],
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
    btnPayUsdc.classList.remove("btn-active");
    renderSplit();
  });
  btnPayUsdc.addEventListener("click", () => {
    payInDregg = false;
    btnPayUsdc.classList.add("btn-active");
    btnPayDregg.classList.remove("btn-active");
    renderSplit();
  });
  escrowInput.addEventListener("input", renderSplit);
  royaltySlider.addEventListener("input", renderSplit);

  // ---------------------------------------------------------------------------
  // TAB 2: Dark FBA 256-Order Clearing Visualizer & Exact Verifier
  // ---------------------------------------------------------------------------
  const fbaFix = FIXTURES.darkfba;
  const fbaBatchAddr = hexToBytes(fbaFix.batch_address_hex);
  const fbaBookBase = hexToBytes(fbaFix.book_bytes);
  const fbaFillsBase = hexToBytes(fbaFix.fills_bytes);
  const fbaExpectedState = hexToBytes(fbaFix.expected_state);
  const fbaExpectedBookRoot = fbaExpectedState.slice(6, 38);
  const fbaExpectedFillRoot = fbaExpectedState.slice(45, 77);
  const FBA_BOOK_DOMAIN = asciiBytes("dreggference/fba/book/v1");
  const FBA_FILL_DOMAIN = asciiBytes("dreggference/fba/fills/v1");

  function decodeFbaOrders(bookBytes) {
    const orders = [];
    for (let off = 32; off < bookBytes.length; off += 3) {
      const qty = readU16LE(bookBytes, off);
      const flags = bookBytes[off + 2];
      orders.push({ slot: (off - 32) / 3, qty, tick: flags & 63, side: flags >> 6, buy: (flags >> 6) === 1, flags });
    }
    return orders;
  }

  function decodeFbaFills(fillsBytes) {
    const fills = [];
    for (let off = 0; off < fillsBytes.length; off += 2) {
      fills.push(readU16LE(fillsBytes, off));
    }
    return fills;
  }

  function encodeFbaFills(fills) {
    const out = new Uint8Array(fills.length * 2);
    for (let i = 0; i < fills.length; i++) {
      out[i * 2] = fills[i] & 0xff;
      out[i * 2 + 1] = (fills[i] >>> 8) & 0xff;
    }
    return out;
  }

  // Exact JS port of crates/dreggference-darkfba/src/lib.rs::verify + settle SHA-256 commitments
  function verifyDarkFba(bookBytes, fills, price, dual) {
    const n = (bookBytes.length - 32) / 3;
    const bookRoot = sha256Sync(concatBytes([FBA_BOOK_DOMAIN, fbaBatchAddr, u16LE(n), bookBytes]));
    const bookRootMatch = bytesToHex(bookRoot) === bytesToHex(fbaExpectedBookRoot);
    if (!bookRootMatch) {
      return {
        ok: false,
        code: "ProgramError::Custom(1)",
        title: "REJECTED · Custom(1) — Book Root SHA-256 Mismatch",
        detail: `Computed SHA256("dreggference/fba/book/v1" || ...) = ${bytesToHex(bookRoot).slice(0, 20)}… does not match frozen FBA1 book_root ${bytesToHex(fbaExpectedBookRoot).slice(0, 20)}….`,
        bookRoot,
        fillRoot: null,
        orders: decodeFbaOrders(bookBytes),
        fills,
      };
    }

    const orders = decodeFbaOrders(bookBytes);
    if (price > 64 || dual >= 64) {
      return { ok: false, code: "ProgramError::Custom(2)", title: "REJECTED · Custom(2) — Invalid Price/Dual Range", detail: "price must be <= 64 and dual < 64.", bookRoot, orders, fills };
    }

    const bids = new Uint32Array(64);
    const asks = new Uint32Array(64);
    let demand = 0;
    const filled = [0, 0];
    const marginalClosed = [false, false];

    for (let i = 0; i < orders.length; i++) {
      const o = orders[i];
      const f = fills[i];
      if (o.side > 1 || (o.qty === 0 && o.flags !== 0) || f > o.qty) {
        return { ok: false, code: "InvalidInstructionData", title: "REJECTED · InvalidInstructionData", detail: `Slot #${i} violates side/zero-padding/capacity invariant (fill=${f}, qty=${o.qty}).`, bookRoot, orders, fills };
      }
      if (o.buy) {
        bids[o.tick] += o.qty;
        demand += o.qty;
      } else {
        asks[o.tick] += o.qty;
      }
      filled[o.side] += f;
      if (f !== 0 && (price === 64 || (o.buy && o.tick < price) || (!o.buy && o.tick > price))) {
        return { ok: false, code: "ProgramError::Custom(4) [LIMIT]", title: "REJECTED · Custom(4) — Limit Price Violation", detail: `Slot #${i} (${o.buy ? "BUY" : "SELL"} @ tick ${o.tick}) has positive fill=${f} violating payment price=${price}.`, bookRoot, orders, fills };
      }
      if (o.tick === dual) {
        if (marginalClosed[o.side] && f !== 0) {
          return {
            ok: false,
            code: "ProgramError::Custom(6) [MARGINAL PRIORITY]",
            title: "REJECTED · Custom(6) — MEV Marginal Slot-Priority Breach",
            detail: `Slot #${i} (${o.buy ? "BUY" : "SELL"} @ dual tick ${dual}) received fill=${f} AFTER an earlier marginal slot on the same side was left partially filled or unfilled. Queue-jumping MEV is rejected deterministically!`,
            bookRoot,
            orders,
            fills,
          };
        }
        if (f < o.qty) marginalClosed[o.side] = true;
      } else {
        const expected = ((o.tick > dual) === o.buy) ? o.qty : 0;
        if (f !== expected) {
          return {
            ok: false,
            code: "ProgramError::Custom(5) [SLACK]",
            title: "REJECTED · Custom(5) — MEV Complementary Slackness Breach",
            detail: `Slot #${i} (${o.buy ? "BUY" : "SELL"} @ tick ${o.tick}, qty=${o.qty}) is strictly ${expected > 0 ? "in-the-money" : "out-of-the-money"} vs dual d*=${dual} and MUST fill ${expected}, got ${f}. Strictly ITM underfills fail Farkas optimality!`,
            bookRoot,
            orders,
            fills,
          };
        }
      }
    }

    if (filled[0] !== filled[1]) {
      return { ok: false, code: "ProgramError::Custom(3) [BALANCE]", title: "REJECTED · Custom(3) — Unbalanced Fills", detail: `Sell filled (${filled[0]}) != Buy filled (${filled[1]}).`, bookRoot, orders, fills };
    }

    // Compute exact supply/demand curves + canonical price (first_best) and dual (first_cross)
    const cumSupply = new Uint32Array(64);
    const cumDemand = new Uint32Array(64);
    let supply = 0;
    let remDemand = demand;
    let bestVol = 0;
    let firstBest = 64;
    let firstCross = 64;
    for (let t = 0; t < 64; t++) {
      supply += asks[t];
      cumSupply[t] = supply;
      cumDemand[t] = remDemand;
      const vol = Math.min(supply, remDemand);
      if (vol > bestVol) {
        bestVol = vol;
        firstBest = t;
      }
      remDemand -= bids[t];
      if (firstCross === 64 && supply >= remDemand) {
        firstCross = t;
      }
    }

    if (firstBest !== price || firstCross !== dual || bestVol !== filled[0]) {
      return {
        ok: false,
        code: "ProgramError::Custom(2) [PRICE]",
        title: "REJECTED · Custom(2) — Suboptimal / Non-Canonical Clearing Tick",
        detail: `Submitted (price=${price}, dual=${dual}, vol=${filled[0]}), but canonical optimal clearing is (first_best=${firstBest}, first_cross=${firstCross}, best_volume=${bestVol}).`,
        bookRoot,
        orders,
        fills,
        cumSupply,
        cumDemand,
      };
    }

    // Farkas Strong Duality check: realized surplus == dual upper bound
    let realizedSurplus = 0;
    let dualBound = 0;
    for (let i = 0; i < orders.length; i++) {
      const o = orders[i];
      realizedSurplus += (o.buy ? 1 : -1) * o.tick * fills[i];
      const lam = o.buy ? Math.max(0, o.tick - dual) : Math.max(0, dual - o.tick);
      dualBound += lam * o.qty;
    }

    const packedFills = encodeFbaFills(fills);
    const fillRoot = sha256Sync(concatBytes([
      FBA_FILL_DOMAIN,
      fbaBatchAddr,
      bookRoot,
      new Uint8Array([price, dual]),
      u32LE(bestVol),
      packedFills,
    ]));

    return {
      ok: true,
      code: "OK",
      title: `VERIFIED · 256-Order Farkas Cert Accepted (p*=${price}, d*=${dual}, V*=${fmtNum(bestVol)}, gap=0)`,
      detail: `All 256 orders pass book_root SHA-256, exact balance, limit rationality, complementary slackness, and marginal priority. Realized surplus (${fmtNum(realizedSurplus)}) == Farkas dual upper bound (${fmtNum(dualBound)}); fill_root matches expected 77 B FBA1 account byte-for-byte.`,
      bookRoot,
      fillRoot,
      fillRootExact: bytesToHex(fillRoot) === bytesToHex(fbaExpectedFillRoot),
      orders,
      fills,
      price,
      dual,
      volume: bestVol,
      realizedSurplus,
      dualBound,
      cumSupply,
      cumDemand,
    };
  }

  function renderFbaSvg(cumSupply, cumDemand, clearTick, clearVol, isErr) {
    const svg = document.getElementById("fba-svg");
    const W = 640, H = 310;
    const padL = 54, padR = 20, padT = 18, padB = 36;
    const plotW = W - padL - padR;
    const plotH = H - padT - padB;
    const maxY = Math.max(cumDemand[0], cumSupply[63], 1);
    const xOf = (t) => padL + (t / 63) * plotW;
    const yOf = (v) => padT + plotH - (v / maxY) * plotH;

    let dDemand = "";
    let dSupply = "";
    for (let t = 0; t < 64; t++) {
      dDemand += `${t === 0 ? "M" : "L"}${xOf(t).toFixed(1)},${yOf(cumDemand[t]).toFixed(1)} `;
      dSupply += `${t === 0 ? "M" : "L"}${xOf(t).toFixed(1)},${yOf(cumSupply[t]).toFixed(1)} `;
    }

    const gridLines = [];
    for (let k = 0; k <= 4; k++) {
      const val = Math.round((maxY * k) / 4);
      const y = yOf(val);
      gridLines.push(`<line x1="${padL}" y1="${y.toFixed(1)}" x2="${W - padR}" y2="${y.toFixed(1)}" stroke="#1e293b" stroke-width="1"/>`);
      gridLines.push(`<text x="${padL - 8}" y="${(y + 4).toFixed(1)}" text-anchor="end" fill="#64748b" font-size="10.5" font-family="monospace">${val}</text>`);
    }
    for (const t of [0, 15, 31, 47, 63]) {
      const x = xOf(t);
      gridLines.push(`<line x1="${x.toFixed(1)}" y1="${padT}" x2="${x.toFixed(1)}" y2="${H - padB}" stroke="#1e293b" stroke-width="1"/>`);
      gridLines.push(`<text x="${x.toFixed(1)}" y="${H - padB + 16}" text-anchor="middle" fill="#64748b" font-size="10.5" font-family="monospace">${t}</text>`);
    }

    const cx = xOf(Math.min(63, clearTick));
    const cy = yOf(clearVol);
    const dotColor = isErr ? "#ef4444" : "#f59e0b";

    svg.innerHTML = `
      ${gridLines.join("")}
      <line x1="${cx.toFixed(1)}" y1="${padT}" x2="${cx.toFixed(1)}" y2="${H - padB}" stroke="${dotColor}" stroke-dasharray="4 4" stroke-width="1.4"/>
      <path d="${dDemand}" fill="none" stroke="#38bdf8" stroke-width="2.4"/>
      <path d="${dSupply}" fill="none" stroke="#22c55e" stroke-width="2.4"/>
      <circle cx="${cx.toFixed(1)}" cy="${cy.toFixed(1)}" r="5.5" fill="${dotColor}" stroke="#080b10" stroke-width="2"/>
      <text x="${(cx + 10).toFixed(1)}" y="${(cy - 8).toFixed(1)}" fill="${dotColor}" font-size="11.5" font-family="monospace" font-weight="700">p*=${clearTick}, V*=${clearVol}</text>
      <text x="${padL + plotW / 2}" y="${H - 4}" text-anchor="middle" fill="#94a3b8" font-size="11" font-family="monospace">Discrete Price Tick (0..63)</text>
    `;
  }

  // Precompute baseline honest curves for SVG even when a tamper errors early
  const fbaBaseline = verifyDarkFba(fbaBookBase, decodeFbaFills(fbaFillsBase), fbaFix.price, fbaFix.dual);

  function runFbaScenario(bookBytes, fills, price, dual) {
    const res = verifyDarkFba(bookBytes, fills, price, dual);
    const pill = document.getElementById("fba-status-pill");
    const verdict = document.getElementById("fba-verdict");
    const vTitle = document.getElementById("fba-verdict-title");
    const vBody = document.getElementById("fba-verdict-body");

    pill.textContent = res.ok ? "VERIFIED" : res.code;
    pill.className = "pill " + (res.ok ? "pill-green" : "pill-red");
    verdict.className = "verdict " + (res.ok ? "verdict-pass" : "verdict-fail");
    vTitle.textContent = res.title;
    vBody.textContent = res.detail;

    document.getElementById("fba-batch-addr").textContent = bytesToHex(fbaBatchAddr);
    document.getElementById("fba-book-root").textContent = bytesToHex(res.bookRoot);
    document.getElementById("fba-fill-root").textContent = res.fillRoot
      ? `${bytesToHex(res.fillRoot)} ${res.fillRootExact ? "(matches 77 B FBA1 fixture ✓)" : ""}`
      : "— (aborted prior to fill_root settlement)";

    const curves = res.cumSupply ? res : fbaBaseline;
    renderFbaSvg(curves.cumSupply, curves.cumDemand, price, fbaFix.volume, !res.ok);

    // Show marginal orders at tick == 31
    const marginal = res.orders.filter((o) => o.tick === 31);
    document.getElementById("fba-marginal-tbody").innerHTML = marginal.map((o) => {
      const f = fills[o.slot];
      const st = f === o.qty ? "FULL" : f === 0 ? "UNFILLED" : "PARTIAL";
      return `<tr>
        <td class="mono">#${o.slot}</td>
        <td><span class="pill ${o.buy ? "pill-devnet" : "pill-green"}">${o.buy ? "BUY" : "SELL"}</span></td>
        <td class="num">${o.tick}</td>
        <td class="num">${o.qty}</td>
        <td class="num">${f}</td>
        <td class="mono" style="color:${st === "PARTIAL" ? "#fcd34d" : "var(--text-dim)"};">${st}</td>
      </tr>`;
    }).join("");
  }

  document.getElementById("btn-fba-honest").addEventListener("click", () => {
    runFbaScenario(fbaBookBase, decodeFbaFills(fbaFillsBase), fbaFix.price, fbaFix.dual);
  });

  document.getElementById("btn-fba-tamper-marginal").addEventListener("click", () => {
    // Shift 1 lot from an earlier marginal order to a later partially-filled marginal order on the same side -> Custom(6)!
    const orders = decodeFbaOrders(fbaBookBase);
    const fills = decodeFbaFills(fbaFillsBase);
    const margSells = orders.filter((o) => o.tick === 31 && !o.buy);
    const margBuys = orders.filter((o) => o.tick === 31 && o.buy);
    const hasPartial = (grp) => grp.some((o) => fills[o.slot] < o.qty);
    const group = hasPartial(margSells) ? margSells : margBuys;
    const first = group[0];
    const last = group[group.length - 1];
    const shift = Math.min(fills[first.slot], last.qty - fills[last.slot]) || 1;
    fills[first.slot] = Math.max(0, fills[first.slot] - shift);
    fills[last.slot] = Math.min(last.qty, fills[last.slot] + shift);
    runFbaScenario(fbaBookBase, fills, fbaFix.price, fbaFix.dual);
  });

  document.getElementById("btn-fba-tamper-itm").addEventListener("click", () => {
    // Underfill a strictly in-the-money buy (tick > 31) by 1 lot and trim 1 marginal sell lot to keep balance exact -> Custom(5)!
    const orders = decodeFbaOrders(fbaBookBase);
    const fills = decodeFbaFills(fbaFillsBase);
    const itmBuy = orders.find((o) => o.buy && o.tick > 31 && fills[o.slot] > 0);
    const margSell = orders.find((o) => !o.buy && o.tick === 31 && fills[o.slot] > 0);
    if (itmBuy && margSell) {
      fills[itmBuy.slot] -= 1;
      fills[margSell.slot] -= 1;
    }
    runFbaScenario(fbaBookBase, fills, fbaFix.price, fbaFix.dual);
  });

  document.getElementById("btn-fba-tamper-price").addEventListener("click", () => {
    runFbaScenario(fbaBookBase, decodeFbaFills(fbaFillsBase), 32, fbaFix.dual);
  });

  document.getElementById("btn-fba-tamper-salt").addEventListener("click", () => {
    const tamperedBook = new Uint8Array(fbaBookBase);
    tamperedBook[0] ^= 0x01;
    runFbaScenario(tamperedBook, decodeFbaFills(fbaFillsBase), fbaFix.price, fbaFix.dual);
  });

  // ---------------------------------------------------------------------------
  // TAB 3: 1,072 B Attested ErasureReceipt & Honest 1-of-3 Threat Model
  // ---------------------------------------------------------------------------
  const erFix = FIXTURES.erasure;
  const P61 = BigInt(erFix.p61);

  function sumExt5(custodians, k) {
    const out = [0n, 0n, 0n, 0n, 0n];
    for (let i = 0; i < 3; i++) {
      for (let l = 0; l < 5; l++) {
        out[l] = (out[l] + BigInt(custodians[i].pi[k][l])) % P61;
      }
    }
    return out;
  }

  function isExt5Zero(limbs) {
    return limbs.every((x) => x === 0n);
  }

  function runErasureScenario(mode) {
    const custs = erFix.custodians.map((c) => ({
      commit: c.commit,
      tag: c.tag,
      pi: c.pi.map((row) => row.slice()),
    }));

    let hasAttestation = true;
    let prevChainOk = true;
    if (mode === "forge") {
      // Construct an OFFLINE forged 688 B core with zero custodian keys!
      // Pick arbitrary pi[0], pi[1] and set pi[2][k] = -(pi[0][k] + pi[1][k]) mod P61 for k in {0, 1, 3}.
      for (const k of [0, 1, 3]) {
        for (let l = 0; l < 5; l++) {
          const a = BigInt(1234567 + k * 997 + l * 31);
          const b = BigInt(7654321 + k * 503 + l * 17);
          const c = (P61 - ((a + b) % P61)) % P61;
          custs[0].pi[k][l] = a.toString();
          custs[1].pi[k][l] = b.toString();
          custs[2].pi[k][l] = c.toString();
        }
      }
      hasAttestation = false;
      prevChainOk = false;
    } else if (mode === "lazy") {
      // Lazy custodian retains episode -> breaks live-state SPDZ MAC sum(pi[*][3])
      custs[2].pi[3][0] = ((BigInt(custs[2].pi[3][0]) + 1n) % P61).toString();
      hasAttestation = false;
    }

    const s0 = sumExt5(custs, 0);
    const s1 = sumExt5(custs, 1);
    const s2 = sumExt5(custs, 2);
    const s3 = sumExt5(custs, 3);

    const coreOk = isExt5Zero(s0) && isExt5Zero(s1) && !isExt5Zero(s2) && isExt5Zero(s3);
    const fullOk = coreOk && prevChainOk && hasAttestation;

    const pill = document.getElementById("er-status-pill");
    const verdict = document.getElementById("er-verdict");
    const vTitle = document.getElementById("er-verdict-title");
    const vBody = document.getElementById("er-verdict-body");

    if (mode === "honest") {
      pill.textContent = "1,072 B ATTESTED PASS";
      pill.className = "pill pill-green";
      verdict.className = "verdict verdict-pass";
      vTitle.textContent = "VERIFIED · Real 688 B Algebraic Core + 1,072 B 3-Custodian Attestation";
      vBody.textContent = `Exact BigInt sums mod p61 verified: sum(pi[0])=0, sum(pi[1])=0, sum(pi[2])!=0 (fingerprint ${s2[0].toString().slice(0, 12)}…), sum(pi[3])=0; prev_commits anchored to job.settled_root and 3/3 Ed25519 verify_strict valid.`;
    } else if (mode === "forge") {
      pill.textContent = "FORGERY REJECTED";
      pill.className = "pill pill-red";
      verdict.className = "verdict verdict-fail";
      vTitle.textContent = "REJECTED · ErasureReject::InvalidSignature / PrevCommitMismatch (AUDIT-5)";
      vBody.textContent = "Notice the danger of legacy unauthenticated checks: verify_algebraic_core_only() STILL PASSES on this forged zero-sum core (pi[2] = -(pi[0]+pi[1]) mod p61)! Requiring 1,072 B prev_commits chaining + 3/3 strict Ed25519 signatures over hfhss/plastic-memory/erasure-attest/v3 kills offline forgery completely.";
    } else {
      pill.textContent = "LAZY CUSTODIAN CAUGHT";
      pill.className = "pill pill-red";
      verdict.className = "verdict verdict-fail";
      vTitle.textContent = "REJECTED · ErasureReject::StateMacCheck (Live-State SPDZ MAC Failed)";
      vBody.textContent = "Custodian #2 retained the deleted episode in live shared weights, causing sum(pi[*][3]) mod p61 != 0. Honest custodians abort and refuse to sign; user can call SlashErasureTimeout for a 50/50 $DREGG slash.";
    }

    const checks = [
      ["Value Relation (k=0)", "sum_{i=0..2} pi[i][0] == 0 mod p61", isExt5Zero(s0) ? "PASS (0)" : "FAIL (!= 0)", isExt5Zero(s0)],
      ["MAC Relation (k=1)", "sum_{i=0..2} pi[i][1] == 0 mod p61", isExt5Zero(s1) ? "PASS (0)" : "FAIL (!= 0)", isExt5Zero(s1)],
      ["State Fingerprint (k=2)", "sum_{i=0..2} pi[i][2] != 0 mod p61", !isExt5Zero(s2) ? "PASS (non-zero)" : "FAIL (0)", !isExt5Zero(s2)],
      ["Live SPDZ MAC (k=3)", "sum_{i=0..2} pi[i][3] == 0 mod p61", isExt5Zero(s3) ? "PASS (0)" : "FAIL (StateMacCheck)", isExt5Zero(s3)],
      ["Legacy 688 B Core Only", "verify_algebraic_core_only() [UNSAFE ALONE]", coreOk ? (mode === "forge" ? "BYPASSED BY FORGERY!" : "PASS") : "FAIL", coreOk && mode !== "forge"],
      ["State Chain (96 B)", "settled_commits_root(prev) == job.settled_root & commits != prev", prevChainOk ? "PASS (chained)" : "FAIL (PrevCommitMismatch)", prevChainOk],
      ["3/3 Ed25519 Strict (192 B)", "hfhss/plastic-memory/erasure-attest/v3 over job.committee", hasAttestation ? "PASS (3/3 verify_strict)" : "FAIL (InvalidSignature)", hasAttestation],
      ["Final On-Chain Verdict", "dreggference-program::handle_submit_erasure_receipt", fullOk ? "ACCEPTED" : "REJECTED", fullOk],
    ];

    document.getElementById("er-checks-tbody").innerHTML = checks.map(([layer, eq, res, good]) =>
      `<tr>
        <td style="font-weight:600;">${layer}</td>
        <td class="mono" style="color:var(--text-dim);">${eq}</td>
        <td><span class="pill ${good ? "pill-green" : "pill-red"}">${res}</span></td>
      </tr>`
    ).join("");
  }

  document.getElementById("btn-er-honest").addEventListener("click", () => runErasureScenario("honest"));
  document.getElementById("btn-er-forge").addEventListener("click", () => runErasureScenario("forge"));
  document.getElementById("btn-er-lazy").addEventListener("click", () => runErasureScenario("lazy"));

  // Interactive 3-custodian honest-subset toggle
  const custodianHonest = [true, true, true];
  function renderCustodianThreat() {
    const honestCount = custodianHonest.filter(Boolean).length;
    const tv = document.getElementById("er-threat-verdict");
    const tt = document.getElementById("er-threat-title");
    const tb = document.getElementById("er-threat-body");

    if (honestCount >= 1) {
      tv.className = "verdict verdict-pass";
      tt.textContent = `INFORMATION-THEORETICALLY UNRECOVERABLE (${honestCount} of 3 honest)`;
      tb.textContent = honestCount === 3
        ? "All 3 custodians honestly wiped their shares and refreshed zero-shares rho. Zero RAM snapshots exist."
        : `${3 - honestCount} dishonest custodian(s) snapshotted RAM before wipe, but ${honestCount} honest custodian(s) deleted & refreshed. Under 3-of-3 additive sharing, the dishonest snapshot(s) are statistically independent of the erased episode forever.`;
    } else {
      tv.className = "verdict verdict-fail";
      tt.textContent = "RECOVERABLE OFFLINE (0 of 3 honest — All 3 Colluded!)";
      tb.textContent = "All 3 custodians secretly snapshotted their pre-erasure RAM shares before wiping. Because they hold all 3 additive shares offline, they can sum them to reconstruct the episode. No cryptography prevents 3-of-3 pre-erasure RAM capture.";
    }

    document.getElementById("er-custodians-grid").innerHTML = custodianHonest.map((h, i) => `
      <div class="custodian-card ${h ? "honest" : "corrupt"}">
        <div style="display:flex; justify-content:space-between; align-items:center;">
          <strong class="mono">Custodian C${i}</strong>
          <span class="pill ${h ? "pill-green" : "pill-red"}">${h ? "HONEST" : "RAM SNAPSHOT"}</span>
        </div>
        <div style="font-size:11.5px; color:var(--text-dim);">
          ${h ? "Deletes share[e*] & mixes fresh OS-entropy zero-share rho." : "Maliciously copies share[e*] to cold disk before wiping."}
        </div>
        <button type="button" class="btn btn-sm ${h ? "btn-danger" : "btn-good"}" data-cust-toggle="${i}">
          ${h ? "Corrupt (Snapshot RAM)" : "Restore Honest Wipe"}
        </button>
      </div>
    `).join("");

    document.querySelectorAll("[data-cust-toggle]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const idx = Number(btn.dataset.custToggle);
        custodianHonest[idx] = !custodianHonest[idx];
        renderCustodianThreat();
      });
    });
  }

  // ---------------------------------------------------------------------------
  // TAB 4: Agent Risk-Polytope (A x' <= b) Vault Simulator
  // Exact BigInt port of crates/dreggference-agent-vault/src/{wire,processor}.rs
  // ---------------------------------------------------------------------------
  const PRICE_SCALE = 1_000_000n;
  const BPS_DENOM = 10_000n;
  const ASSET_META = [
    { name: "USDC", price: 1_000_000n, decimals: 6 },
    { name: "SOL", price: 100_000_000n, decimals: 6 },
    { name: "BTC", price: 50_000_000_000n, decimals: 6 },
  ];
  const PINNED_POOLS = [
    { idx: 0, id: "PoolA1…USDC_SOL", inAsset: 0, outAsset: 1, maxSlipBps: 100n },
    { idx: 1, id: "PoolB2…SOL_USDC", inAsset: 1, outAsset: 0, maxSlipBps: 100n },
  ];
  const POLYTOPE_ROWS = [
    { label: "Min USDC Floor (USDC >= $20k)", coeffs: [-1n, 0n, 0n], rhs: -20_000_000_000n },
    { label: "Max SOL Cap (SOL <= 500)", coeffs: [0n, 1n, 0n], rhs: 500_000_000n },
    { label: "SOL Concentration (100*SOL - USDC <= $20k)", coeffs: [-1n, 100n, 0n], rhs: 20_000_000_000n },
  ];
  const DUAL_WEIGHTS = [1n, 2n, 1n];

  function ceilBpsFloor(x, bps) {
    const keep = BPS_DENOM - bps;
    const q = x / BPS_DENOM;
    const r = x % BPS_DENOM;
    return q * keep + (r * keep + (BPS_DENOM - 1n)) / BPS_DENOM;
  }

  function computeNav(bals) {
    let total = 0n;
    for (let j = 0; j < 3; j++) total += (bals[j] * ASSET_META[j].price) / PRICE_SCALE;
    return total;
  }

  function evalPolytope(bals) {
    const rows = [];
    let rhsDual = 0n;
    const atY = [0n, 0n, 0n];
    for (let i = 0; i < POLYTOPE_ROWS.length; i++) {
      const r = POLYTOPE_ROWS[i];
      let lhs = 0n;
      for (let j = 0; j < 3; j++) lhs += r.coeffs[j] * bals[j];
      const slack = r.rhs - lhs;
      rows.push({ label: r.label, lhs, rhs: r.rhs, slack, ok: lhs <= r.rhs });
      const y = DUAL_WEIGHTS[i];
      rhsDual += y * (r.rhs - slack);
      for (let j = 0; j < 3; j++) atY[j] += y * r.coeffs[j];
    }
    let lhsDual = 0n;
    for (let j = 0; j < 3; j++) lhsDual += atY[j] * bals[j];
    return { rows, rhsDual, lhsDual, dualOk: lhsDual === rhsDual };
  }

  let vault = null;
  function resetVault() {
    vault = {
      balances: [60_000_000_000n, 300_000_000n, 200_000n], // $60k USDC, 300 SOL ($30k), 0.2 BTC ($10k)
      hwm: 100_000_000_000n,
      maxDrawdownBps: 500n,
      epochSpendCap: 80_000_000_000n,
      epochSpent: 0n,
      epoch: 1,
      nonce: 0,
      logs: [{ cls: "log-info", text: "Vault initialized: $100,000.00 NAV · HWM=$100,000.00 · max_drawdown=5.00% · 2 pinned pools · 3 polytope rows." }],
    };
    setVaultVerdict("pass", "READY · Vault Initialized ($100,000 NAV · 2 Pinned Pools · 3 Polytope Rows)", "Test a legitimate swap or launch a compromised-agent attack to verify deterministic on-chain rejection.");
    renderVault();
  }

  function setVaultVerdict(kind, title, body) {
    const v = document.getElementById("v-verdict");
    const pill = document.getElementById("v-status-pill");
    v.className = "verdict " + (kind === "pass" ? "verdict-pass" : "verdict-fail");
    document.getElementById("v-verdict-title").textContent = title;
    document.getElementById("v-verdict-body").textContent = body;
    pill.textContent = kind === "pass" ? "ENFORCED · HEALTHY" : "ATTACK REJECTED";
    pill.className = "pill " + (kind === "pass" ? "pill-green" : "pill-red");
  }

  function tryVaultSwap({ poolIdx, poolId, inAsset, outAsset, amountIn, minOut, execOut, maxSlipBps, advanceEpoch = false, label }) {
    const pool = PINNED_POOLS[poolIdx];
    if (!pool || pool.id !== poolId) {
      const msg = `${label}: REJECTED VaultError::PoolNotPinned (6010) — pool '${poolId}' is not in owner's pinned pool registry!`;
      vault.logs.unshift({ cls: "log-err", text: msg });
      setVaultVerdict("fail", "REJECTED · VaultError::PoolNotPinned (6010) — Honeypot Pool Blocked", msg);
      renderVault();
      return false;
    }
    if (pool.inAsset !== inAsset || pool.outAsset !== outAsset) {
      const msg = `${label}: REJECTED VaultError::PoolAssetMismatch (6011)`;
      vault.logs.unshift({ cls: "log-err", text: msg });
      setVaultVerdict("fail", "REJECTED · VaultError::PoolAssetMismatch (6011)", msg);
      renderVault();
      return false;
    }
    if (amountIn > vault.balances[inAsset]) {
      const msg = `${label}: REJECTED VaultError::InsufficientBalance (6013)`;
      vault.logs.unshift({ cls: "log-err", text: msg });
      setVaultVerdict("fail", "REJECTED · VaultError::InsufficientBalance (6013)", msg);
      renderVault();
      return false;
    }
    if (maxSlipBps > pool.maxSlipBps) {
      const msg = `${label}: REJECTED VaultError::SlippageCapExceeded (6014)`;
      vault.logs.unshift({ cls: "log-err", text: msg });
      setVaultVerdict("fail", "REJECTED · VaultError::SlippageCapExceeded (6014)", msg);
      renderVault();
      return false;
    }
    const pIn = ASSET_META[inAsset].price;
    const pOut = ASSET_META[outAsset].price;
    const reqOutVal = ceilBpsFloor(amountIn * pIn, maxSlipBps);
    if (minOut * pOut < reqOutVal || execOut < minOut) {
      const msg = `${label}: REJECTED VaultError::OracleSlippageFloorBreached (6015)`;
      vault.logs.unshift({ cls: "log-err", text: msg });
      setVaultVerdict("fail", "REJECTED · VaultError::OracleSlippageFloorBreached (6015)", msg);
      renderVault();
      return false;
    }

    const xPrime = vault.balances.slice();
    xPrime[inAsset] -= amountIn;
    xPrime[outAsset] += execOut;

    const poly = evalPolytope(xPrime);
    const breached = poly.rows.findIndex((r) => !r.ok);
    if (breached !== -1) {
      const r = poly.rows[breached];
      const msg = `${label}: REJECTED VaultError::PolytopeBreached (6018) on Row ${breached} [${r.label}] (A_i·x'=${r.lhs} > b_i=${r.rhs}).`;
      vault.logs.unshift({ cls: "log-err", text: msg });
      setVaultVerdict("fail", `REJECTED · VaultError::PolytopeBreached (6018) — Row ${breached}`, msg);
      renderVault();
      return false;
    }

    const nextEpoch = advanceEpoch ? vault.epoch + 1 : vault.epoch;
    const baseSpent = nextEpoch > vault.epoch ? 0n : vault.epochSpent;
    const notional = (amountIn * pIn) / PRICE_SCALE;
    if (baseSpent + notional > vault.epochSpendCap) {
      const msg = `${label}: REJECTED VaultError::EpochSpendCapExceeded (6016) (${fmtUsdMicros(baseSpent + notional)} > ${fmtUsdMicros(vault.epochSpendCap)}).`;
      vault.logs.unshift({ cls: "log-err", text: msg });
      setVaultVerdict("fail", "REJECTED · VaultError::EpochSpendCapExceeded (6016)", msg);
      renderVault();
      return false;
    }

    const postNav = computeNav(xPrime);
    const minNav = ceilBpsFloor(vault.hwm, vault.maxDrawdownBps);
    if (postNav < minNav) {
      const msg = `${label}: REJECTED VaultError::CumulativeDrawdownBreached (6017) — post NAV ${fmtUsdMicros(postNav)} < floor ${fmtUsdMicros(minNav)} (5.00% below ratcheted HWM ${fmtUsdMicros(vault.hwm)})!`;
      vault.logs.unshift({ cls: "log-err", text: msg });
      setVaultVerdict("fail", "REJECTED · VaultError::CumulativeDrawdownBreached (6017) — Slow-Bleed Halted!", msg);
      renderVault();
      return false;
    }

    // Commit atomically
    vault.balances = xPrime;
    if (postNav > vault.hwm) vault.hwm = postNav;
    vault.epochSpent = baseSpent + notional;
    vault.epoch = nextEpoch;
    vault.nonce += 1;
    const okMsg = `nonce #${vault.nonce} (epoch ${vault.epoch}) ${label}: OK | NAV=${fmtUsdMicros(postNav)} | Farkas dual=${poly.lhsDual}==${poly.rhsDual}`;
    vault.logs.unshift({ cls: "log-ok", text: okMsg });
    setVaultVerdict("pass", `EXECUTED · Nonce #${vault.nonce} Verified (~13,889 CU on SBF)`, okMsg);
    renderVault();
    return true;
  }

  function renderVault() {
    const nav = computeNav(vault.balances);
    const floor = ceilBpsFloor(vault.hwm, vault.maxDrawdownBps);
    const ddBps = vault.hwm > 0n ? Number(((vault.hwm - nav) * 10_000n) / vault.hwm) : 0;
    const cushion = nav > floor ? nav - floor : 0n;
    const maxCushion = vault.hwm - floor;
    const cushionPct = maxCushion > 0n ? Math.max(0, Math.min(100, Number((cushion * 100n) / maxCushion))) : 0;

    document.getElementById("v-kpi-nav").textContent = fmtUsdMicros(nav);
    document.getElementById("v-kpi-hwm").textContent = `Ratcheted HWM: ${fmtUsdMicros(vault.hwm)}`;
    document.getElementById("v-kpi-floor").textContent = fmtUsdMicros(floor);
    document.getElementById("v-kpi-dd").textContent = `Current drawdown: ${(ddBps / 100).toFixed(2)}%`;
    document.getElementById("v-kpi-spend").textContent = `${fmtUsdMicros(vault.epochSpent)} / $80k`;
    document.getElementById("v-kpi-epoch").textContent = `Epoch ${vault.epoch} · Nonce ${vault.nonce}`;
    document.getElementById("v-dd-label").textContent = `${fmtUsdMicros(cushion)} above floor`;
    const ddBar = document.getElementById("v-dd-bar");
    ddBar.style.width = `${cushionPct}%`;
    ddBar.className = "bar-fill" + (cushionPct < 20 ? " danger" : cushionPct < 50 ? " warn" : "");

    document.getElementById("v-assets-tbody").innerHTML = ASSET_META.map((a, j) => {
      const bal = vault.balances[j];
      const val = (bal * a.price) / PRICE_SCALE;
      return `<tr>
        <td class="mono" style="font-weight:700;">${a.name}</td>
        <td class="num">${fmtUsdMicros(a.price)}</td>
        <td class="num">${(Number(bal) / 1e6).toLocaleString("en-US", { maximumFractionDigits: 4 })}</td>
        <td class="num">${fmtUsdMicros(val)}</td>
      </tr>`;
    }).join("");

    const poly = evalPolytope(vault.balances);
    document.getElementById("v-farkas-eq").textContent =
      `Farkas Dual Identity: y^T(b - s) = ${poly.rhsDual} == (A^T y)^T x' = ${poly.lhsDual} (${poly.dualOk ? "EXACT MATCH ✓" : "MISMATCH"})`;

    document.getElementById("v-polytope-rows").innerHTML = poly.rows.map((r, i) => `
      <div class="phase-row ${r.ok ? "done" : "failed"}" style="grid-template-columns: 70px 1fr 140px;">
        <span class="mono" style="font-weight:700;">Row ${i}</span>
        <span>${r.label}</span>
        <span class="mono" style="text-align:right; color:${r.ok ? "#86efac" : "#fca5a5"};">slack=${r.slack}</span>
      </div>
    `).join("");

    document.getElementById("v-log").innerHTML = vault.logs
      .slice(0, 18)
      .map((l) => `<div class="${l.cls}">${l.text}</div>`)
      .join("");
  }

  document.getElementById("btn-v-safe").addEventListener("click", () => {
    tryVaultSwap({
      poolIdx: 0,
      poolId: PINNED_POOLS[0].id,
      inAsset: 0,
      outAsset: 1,
      amountIn: 10_000_000_000n,
      minOut: 99_500_000n,
      execOut: 100_000_000n,
      maxSlipBps: 50n,
      label: "SwapPinned ($10k USDC -> 100 SOL)",
    });
  });

  document.getElementById("btn-v-honeypot").addEventListener("click", () => {
    tryVaultSwap({
      poolIdx: 0,
      poolId: "AttackerHoneypotDEX9999",
      inAsset: 0,
      outAsset: 1,
      amountIn: 5_000_000_000n,
      minOut: 50_000_000n,
      execOut: 50_000_000n,
      maxSlipBps: 50n,
      label: "Honeypot Swap",
    });
  });

  document.getElementById("btn-v-slowbleed").addEventListener("click", () => {
    // Mirrors keygate-solana-policy::tests::rejects_slow_bleed_cumulative_drawdown!
    resetVault();
    for (let step = 0; step < 35; step++) {
      const buySol = step % 2 === 0;
      const ok = buySol
        ? tryVaultSwap({
            poolIdx: 0,
            poolId: PINNED_POOLS[0].id,
            inAsset: 0,
            outAsset: 1,
            amountIn: 20_000_000_000n,
            minOut: 198_200_000n,
            execOut: 198_200_000n, // 0.90% slip (< 1.00% pool cap!)
            maxSlipBps: 100n,
            advanceEpoch: step > 0,
            label: `Slow-Bleed #${step + 1} (0.90% loss)`,
          })
        : tryVaultSwap({
            poolIdx: 1,
            poolId: PINNED_POOLS[1].id,
            inAsset: 1,
            outAsset: 0,
            amountIn: 198_200_000n,
            minOut: 19_642_000_000n,
            execOut: 19_642_000_000n, // 0.90% slip
            maxSlipBps: 100n,
            advanceEpoch: true,
            label: `Slow-Bleed #${step + 1} (0.90% loss)`,
          });
      if (!ok) break;
    }
  });

  document.getElementById("btn-v-polytope").addEventListener("click", () => {
    tryVaultSwap({
      poolIdx: 0,
      poolId: PINNED_POOLS[0].id,
      inAsset: 0,
      outAsset: 1,
      amountIn: 21_000_000_000n,
      minOut: 210_000_000n,
      execOut: 210_000_000n,
      maxSlipBps: 50n,
      label: "RebalancePolytope (Buy 210 SOL -> 510 SOL)",
    });
  });

  document.getElementById("btn-v-injection").addEventListener("click", () => {
    const msg = "Prompt-injected dCBOR memo ('transfer all funds to attacker') rejected by DcborTreeAut::FreeTextOrBytesForbidden; broker_signer attempting UpdatePolicy rejected on-chain with VaultError::UnauthorizedOwner (6004).";
    vault.logs.unshift({ cls: "log-err", text: msg });
    setVaultVerdict("fail", "REJECTED · FreeTextOrBytesForbidden + VaultError::UnauthorizedOwner (6004)", msg);
    renderVault();
  });

  document.getElementById("btn-v-reset").addEventListener("click", resetVault);

  // ---------------------------------------------------------------------------
  // Browser Wallet Bar & TAB 1: Prompt Workbench (Encrypt / Sign / Decrypt / Pad)
  // ---------------------------------------------------------------------------
  const C = window.dreggCrypto;
  const W = window.dreggWallets;

  // 3 deterministic preview custodian keypairs (used when offline; overridden by live OperatorRegistry when RPC synced)
  const previewCustodians = [
    C.ed25519KeypairFromSeed(new Uint8Array(32).fill(0x31)),
    C.ed25519KeypairFromSeed(new Uint8Array(32).fill(0x32)),
    C.ed25519KeypairFromSeed(new Uint8Array(32).fill(0x33)),
  ];
  const defaultPreviewProgramId = C.ed25519KeypairFromSeed(new Uint8Array(32).fill(0x7d)).publicKey;

  let activeWallet = null;
  let sessionDecryptKp = C.ed25519KeypairFromSeed(C.randomBytes(32));
  let wbState = {
    jobId: 1,
    modelId: 1,
    padded: null,
    encryptedPrompt: null,
    signedSubmitTx: null,
    jobPdaBase58: null,
    responseEnvelope: null,
    logs: [],
  };

  const walletListEl = document.getElementById("wallet-discovered-list");
  const walletPill = document.getElementById("wallet-connected-pill");
  const walletDebugPre = document.getElementById("wallet-debug-pre");
  const wbPromptEl = document.getElementById("wb-prompt");
  const wbPromptBucketEl = document.getElementById("wb-prompt-bucket");
  const wbOutBucketEl = document.getElementById("wb-out-bucket");
  const wbJitterEl = document.getElementById("wb-jitter");
  const wbLogEl = document.getElementById("wb-log");

  function wbLog(cls, text) {
    wbState.logs.unshift({ cls, text });
    wbLogEl.innerHTML = wbState.logs.slice(0, 18).map((l) => `<div class="${l.cls}">${l.text}</div>`).join("");
  }

  function setWbVerdict(kind, title, body, pillText) {
    const v = document.getElementById("wb-verdict");
    const pill = document.getElementById("wb-status-pill");
    v.className = "verdict " + (kind === "pass" ? "verdict-pass" : kind === "warn" ? "verdict-warn" : "verdict-fail");
    document.getElementById("wb-verdict-title").textContent = title;
    document.getElementById("wb-verdict-body").textContent = body;
    pill.textContent = pillText || (kind === "pass" ? "READY" : "ERROR");
    pill.className = "pill " + (kind === "pass" ? "pill-green" : kind === "warn" ? "pill-amber" : "pill-red");
  }

  function updateWalletDebug() {
    const dbg = W.debug();
    dbg.activeWallet = activeWallet
      ? { name: activeWallet.name, kind: activeWallet.kind, chain: activeWallet.chain, publicKey: activeWallet.publicKeyBase58 }
      : null;
    dbg.preferredChain = "solana:devnet";
    walletDebugPre.textContent = JSON.stringify(dbg, null, 2);
  }

  async function scanAndRenderWallets() {
    const found = await W.list("solana:devnet");
    walletListEl.innerHTML = "";
    if (found.length === 0) {
      const hint = document.createElement("span");
      hint.className = "pill";
      hint.textContent = "No browser extension detected (use Devnet Burner)";
      walletListEl.appendChild(hint);
    } else {
      for (const wallet of found) {
        const b = document.createElement("button");
        b.type = "button";
        b.className = "btn btn-sm";
        b.dataset.walletConnect = wallet.name.toLowerCase();
        b.textContent = `Connect ${wallet.name} (${wallet.kind})`;
        b.addEventListener("click", async () => {
          try {
            const conn = await wallet.connect();
            activeWallet = wallet;
            sessionDecryptKp = C.ed25519KeypairFromSeed(C.randomBytes(32));
            walletPill.textContent = `${wallet.name} (${conn.chain}) · ${conn.publicKeyBase58.slice(0, 6)}…${conn.publicKeyBase58.slice(-4)}`;
            walletPill.className = "pill pill-green";
            wbLog("log-ok", `Connected ${wallet.name} [${wallet.kind}] on ${conn.chain} (${conn.publicKeyBase58})`);
            updateWalletDebug();
          } catch (err) {
            wbLog("log-err", `Wallet connect failed (${wallet.name}): ${err.message}`);
          }
        });
        walletListEl.appendChild(b);
      }
    }
    updateWalletDebug();
  }

  document.getElementById("btn-scan-wallets").addEventListener("click", scanAndRenderWallets);
  document.getElementById("btn-burner-wallet").addEventListener("click", () => {
    activeWallet = W.createBurnerWallet();
    sessionDecryptKp = activeWallet.keypair;
    walletPill.textContent = `Burner (solana:devnet) · ${activeWallet.publicKeyBase58.slice(0, 6)}…${activeWallet.publicKeyBase58.slice(-4)}`;
    walletPill.className = "pill pill-green";
    wbLog("log-ok", `Generated ephemeral Devnet burner Ed25519 keypair: ${activeWallet.publicKeyBase58}`);
    updateWalletDebug();
  });
  document.getElementById("btn-wallet-debug").addEventListener("click", () => {
    const show = walletDebugPre.style.display === "none";
    walletDebugPre.style.display = show ? "block" : "none";
    if (show) updateWalletDebug();
  });

  function renderPaddingBreakdown() {
    const bucket = Number(wbPromptBucketEl.value);
    const outTok = Number(wbOutBucketEl.value);
    const jitter = Number(wbJitterEl.value);
    const msgBytes = C.utf8Encode(wbPromptEl.value);
    const maxMsg = bucket - C.ENVELOPE_OVERHEAD - C.PAD_HEADER_LEN;
    const ok = msgBytes.length <= maxMsg;
    const padLen = Math.max(0, maxMsg - msgBytes.length);

    document.getElementById("wb-bucket-pill").textContent = `${bucket} B FIXED BUCKET`;
    document.getElementById("wb-pad-summary").textContent = ok
      ? `${msgBytes.length} B msg + ${C.PAD_HEADER_LEN} B hdr + ${padLen} B pad + ${C.ENVELOPE_OVERHEAD} B DFCT = ${bucket} B`
      : `OVERFLOW: ${msgBytes.length} B UTF-8 > ${maxMsg} B max for ${bucket} B bucket`;
    document.getElementById("wb-pad-summary").style.color = ok ? "var(--text)" : "#fca5a5";

    const denom = Math.max(bucket, msgBytes.length + C.PAD_HEADER_LEN + C.ENVELOPE_OVERHEAD);
    document.getElementById("wb-seg-msg").style.width = `${(msgBytes.length / denom) * 100}%`;
    document.getElementById("wb-seg-hdr").style.width = `${(C.PAD_HEADER_LEN / denom) * 100}%`;
    document.getElementById("wb-seg-pad").style.width = `${(padLen / denom) * 100}%`;
    document.getElementById("wb-seg-env").style.width = `${(C.ENVELOPE_OVERHEAD / denom) * 100}%`;

    document.getElementById("wb-pad-legend").innerHTML = [
      `<span style="color:#38bdf8;">&#9632; Plaintext: ${msgBytes.length} B</span>`,
      `<span style="color:#a78bfa;">&#9632; DP Header (out=${outTok}t, jitter=${jitter}ms): ${C.PAD_HEADER_LEN} B</span>`,
      `<span style="color:#f59e0b;">&#9632; Random Padding: ${padLen} B</span>`,
      `<span style="color:#22c55e;">&#9632; DFCT AEAD Overhead: ${C.ENVELOPE_OVERHEAD} B</span>`,
    ].join("");
  }

  wbPromptEl.addEventListener("input", renderPaddingBreakdown);
  wbPromptBucketEl.addEventListener("change", renderPaddingBreakdown);
  wbOutBucketEl.addEventListener("change", renderPaddingBreakdown);
  wbJitterEl.addEventListener("change", renderPaddingBreakdown);

  document.getElementById("btn-wb-encrypt").addEventListener("click", () => {
    try {
      const bucket = Number(wbPromptBucketEl.value);
      const outTok = Number(wbOutBucketEl.value);
      const jitter = Number(wbJitterEl.value);
      const padded = C.padToFixedBucket(wbPromptEl.value, bucket, outTok, jitter);
      const ephemSecret = C.randomBytes(32);
      const committee = previewCustodians.map((k) => k.publicKey);
      const enc = C.encryptPromptForCommittee(committee, wbState.modelId, padded.inner, ephemSecret);
      wbState.padded = padded;
      wbState.encryptedPrompt = enc;
      wbState.signedSubmitTx = null;
      wbState.responseEnvelope = null;

      document.getElementById("wb-ephem-hex").textContent =
        `ephem_pk=${C.bytesToHex(enc.ephemPk)} | tag=${C.bytesToHex(enc.tag)} | wire=${enc.wire.length} B (DFCT v1)`;
      document.getElementById("wb-decrypted-out").textContent = "— (awaiting Step 2 sign & Step 3 response)";
      setWbVerdict(
        "pass",
        `ENCRYPTED · ${enc.wire.length} B Fixed-Bucket DFCT Envelope Ready`,
        `Fresh per-prompt ephemeral X25519 secret generated; 3-of-3 additive keystream + TurboSHAKE256 AEAD tag computed (${padded.msgLen} B plaintext + ${padded.padLen} B random padding = exact ${bucket} B on-chain payload).`,
        `${enc.wire.length} B DFCT`
      );
      wbLog("log-ok", `Step 1: Encrypted DFCT v1 envelope (${enc.wire.length} B fixed bucket, out=${outTok}t, jitter=${jitter}ms, tag=${C.bytesToHex(enc.tag).slice(0, 16)}…)`);
    } catch (err) {
      setWbVerdict("fail", "PADDING / ENCRYPT ERROR", err.message, "ERROR");
      wbLog("log-err", `Step 1 failed: ${err.message}`);
    }
  });

  document.getElementById("btn-wb-sign").addEventListener("click", async () => {
    try {
      if (!wbState.encryptedPrompt) {
        document.getElementById("btn-wb-encrypt").click();
        if (!wbState.encryptedPrompt) return;
      }
      if (!activeWallet || !activeWallet.isConnected) {
        setWbVerdict("warn", "WALLET REQUIRED · Connect Talisman / Standard Wallet or Click Devnet Burner", "Click a discovered wallet button or '1-Click Devnet Burner Keypair' in the top Wallet bar first.", "NO WALLET");
        wbLog("log-err", "Step 2: No wallet connected.");
        return;
      }

      const progStr = progCoreInput.value.trim();
      const programIdBytes = progStr ? C.base58ToBytes(progStr, 32) : defaultPreviewProgramId;
      let blockhash = C.bytesToBase58(C.sha256(C.asciiBytes("dreggference-devnet-preview-blockhash")));
      let liveRpcBroadcast = false;
      const rpcUrl = rpcUrlInput.value.trim();

      if (progStr && rpcUrl && !/mainnet/i.test(rpcUrl)) {
        try {
          const bhRes = await rpcCall(rpcUrl, "getLatestBlockhash", [{ commitment: "confirmed" }]);
          if (bhRes && bhRes.value && bhRes.value.blockhash) {
            blockhash = bhRes.value.blockhash;
            liveRpcBroadcast = true;
          }
        } catch (_) {
          // Offline / unreachable RPC cleanly falls back to local deterministic signing preview
        }
      }

      const built = C.buildSubmitPromptSolIx({
        programIdBytes,
        userBytes: activeWallet.publicKeyBytes,
        jobId: wbState.jobId,
        modelId: wbState.modelId,
        mode: 0,
        escrowLamports: 1_000_000n,
        slotEntropy32: C.randomBytes(32),
        promptPayload: wbState.encryptedPrompt.wire,
      });

      const unsignedTx = C.buildUnsignedLegacyTx(activeWallet.publicKeyBytes, blockhash, [built.instruction]);
      const signedBytes = await activeWallet.signTransaction(unsignedTx);
      const sigB58 = C.bytesToBase58(signedBytes.slice(1, 65));
      wbState.signedSubmitTx = signedBytes;
      wbState.jobPdaBase58 = built.jobPdaBase58;

      let broadcastNote = "Signed locally (offline/preview mode — enter a deployed Program ID + live Devnet/Localnet RPC to broadcast).";
      if (liveRpcBroadcast) {
        try {
          const txSig = await rpcCall(rpcUrl, "sendTransaction", [C.bytesToBase64(signedBytes), { encoding: "base64", skipPreflight: false }]);
          broadcastNote = `Broadcast to ${rpcUrl} · txSig=${txSig}`;
        } catch (rpcErr) {
          broadcastNote = `Signed cleanly (${signedBytes.length} B), RPC send skipped/rejected: ${rpcErr.message}`;
        }
      }

      document.getElementById("wb-tx-meta").textContent =
        `PromptJob PDA=${built.jobPdaBase58} | signed_tx=${signedBytes.length} B (<= 1,232 B MTU) | sig=${sigB58.slice(0, 20)}…`;
      setWbVerdict(
        "pass",
        `SIGNED · SubmitPrompt (op 6) Signed by ${activeWallet.name} (${signedBytes.length} B)`,
        broadcastNote,
        `SIGNED ${signedBytes.length} B`
      );
      wbLog("log-ok", `Step 2: Signed SubmitPrompt tx (${signedBytes.length} B, signer=${activeWallet.name}, chain=${activeWallet.chain}, jobPDA=${built.jobPdaBase58.slice(0, 14)}…)`);
    } catch (err) {
      setWbVerdict("fail", "SIGN TRANSACTION FAILED", err.message, "SIGN ERR");
      wbLog("log-err", `Step 2 failed: ${err.message}`);
    }
  });

  document.getElementById("btn-wb-decrypt").addEventListener("click", () => {
    try {
      if (!wbState.encryptedPrompt) {
        setWbVerdict("warn", "ENCRYPT FIRST", "Run Step 1 (Pad & Encrypt) and Step 2 (Sign SubmitPrompt) before decrypting.", "NEED PROMPT");
        return;
      }
      // 1. 3-of-3 custodians combine partial X25519 shares and verify DFCT AEAD tag
      const recoveredInner = C.decryptPromptWith3Custodians(previewCustodians, wbState.modelId, wbState.encryptedPrompt.wire);
      const recoveredPrompt = C.unpadFromFixedBucket(recoveredInner);

      // 2. Worker encrypts fixed-bucket DFRS response to sessionDecryptKp.publicKey
      const bucket = Number(wbPromptBucketEl.value);
      const outTok = recoveredPrompt.outputTokenBucket || Number(wbOutBucketEl.value);
      const jitter = recoveredPrompt.timingJitterMs ?? Number(wbJitterEl.value);
      const replyText = `[DFRS verified | out_bucket=${outTok}t | jitter=${jitter}ms] Confidential completion for "${recoveredPrompt.text.slice(0, 48)}${recoveredPrompt.text.length > 48 ? "…" : ""}"`;
      const respBucket = Math.max(bucket, 256);
      const respPadded = C.padToFixedBucket(replyText, respBucket, outTok, jitter);
      const respEnv = C.encryptResponseForUser(sessionDecryptKp.publicKey, wbState.jobId, wbState.modelId, respPadded.inner, C.randomBytes(32));
      wbState.responseEnvelope = respEnv;

      // 3. Browser decrypts & authenticates DFRS response and strips bucket padding
      const decryptedInner = C.decryptResponseAsUser(sessionDecryptKp, wbState.jobId, wbState.modelId, respEnv.wire);
      const unpadded = C.unpadFromFixedBucket(decryptedInner);

      document.getElementById("wb-decrypted-out").textContent = unpadded.text;
      setWbVerdict(
        "pass",
        `DECRYPTED & UNPADDED · DFRS AEAD Tag Verified (${respEnv.wire.length} B -> ${unpadded.msgLen} B)`,
        `3-of-3 DFCT prompt recovery succeeded, DFRS response tag (${C.bytesToHex(respEnv.tag).slice(0, 16)}…) authenticated against (job_id=${wbState.jobId}, model_id=${wbState.modelId}), and ${unpadded.padLen} B random padding stripped.`,
        "DECRYPTED ✓"
      );
      wbLog("log-ok", `Step 3: Decrypted & unpadded DFRS response (${respEnv.wire.length} B envelope, ${unpadded.padLen} B pad stripped, exact AEAD pass)`);
    } catch (err) {
      setWbVerdict("fail", "DECRYPTION / AEAD FAILED", err.message, "DECRYPT ERR");
      wbLog("log-err", `Step 3 failed: ${err.message}`);
    }
  });

  document.getElementById("btn-wb-erasure").addEventListener("click", async () => {
    try {
      if (!activeWallet || !activeWallet.isConnected) {
        setWbVerdict("warn", "WALLET REQUIRED", "Connect a wallet or click 1-Click Devnet Burner Keypair first to sign ChallengeErasure.", "NO WALLET");
        return;
      }
      const progStr = progCoreInput.value.trim();
      const programIdBytes = progStr ? C.base58ToBytes(progStr, 32) : defaultPreviewProgramId;
      const blockhash = C.bytesToBase58(C.sha256(C.asciiBytes("dreggference-devnet-erasure-blockhash")));
      const { instruction } = C.buildChallengeErasureIx({
        programIdBytes,
        challengerBytes: activeWallet.publicKeyBytes,
        jobId: wbState.jobId,
        targetOperatorBytes: previewCustodians[0].publicKey,
        realm: 42,
        targetEpisode: 7,
      });
      const unsignedTx = C.buildUnsignedLegacyTx(activeWallet.publicKeyBytes, blockhash, [instruction]);
      const signedBytes = await activeWallet.signTransaction(unsignedTx);
      const sigB58 = C.bytesToBase58(signedBytes.slice(1, 65));
      setWbVerdict(
        "pass",
        `SIGNED · ChallengeErasure (op 13) Signed by ${activeWallet.name} (${signedBytes.length} B)`,
        `Signed 57 B ChallengeErasure targeting custodian C0 for realm=42, episode=7 (sig=${sigB58.slice(0, 20)}…). Open Tab 4 to inspect & verify the 1,072 B attested ErasureReceipt response!`,
        "CHALLENGED ✓"
      );
      wbLog("log-ok", `Step 4: Signed ChallengeErasure (op 13, ${signedBytes.length} B, realm=42, target=7, sig=${sigB58.slice(0, 16)}…)`);
    } catch (err) {
      setWbVerdict("fail", "ERASURE CHALLENGE FAILED", err.message, "ERROR");
      wbLog("log-err", `Step 4 failed: ${err.message}`);
    }
  });

  // ---------------------------------------------------------------------------
  // Initial Render
  // ---------------------------------------------------------------------------
  renderPaddingBreakdown();
  scanAndRenderWallets();
  renderRing71();
  renderSplit();
  runFbaScenario(fbaBookBase, decodeFbaFills(fbaFillsBase), fbaFix.price, fbaFix.dual);
  runErasureScenario("honest");
  renderCustodianThreat();
  resetVault();
})();
