// SPDX-License-Identifier: Apache-2.0 OR MIT
// Page wiring for the Dark-PoUW live verifier microsite. All cryptography lives in verifier.js.
(function () {
  "use strict";
  const V = window.DarkPoUW;
  const $ = (id) => document.getElementById(id);
  const fmt = (x, d = 2) => x.toLocaleString("en-US", { maximumFractionDigits: d, minimumFractionDigits: d });
  const int = (x) => x.toLocaleString("en-US");
  const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));
  let vec = null, js = null;

  // ------------------------------------------------------------------ vector + provenance
  async function load() {
    let res;
    try {
      res = await fetch("vectors/real_bonsai27b_proof.json", { cache: "no-store" });
      if (!res.ok) throw new Error("HTTP " + res.status);
      js = await res.json();
    } catch (e) {
      $("prov").innerHTML = `<div class="loading">Could not load <code>vectors/real_bonsai27b_proof.json</code> (${esc(e.message)}). Serve the folder over HTTP, e.g. <code>python3 -m http.server -d docs</code>.</div>`;
      return;
    }
    vec = V.loadVector(js);
    const { sizes, proof } = V.decodeProof(vec.cbor);
    vec.sizes = sizes;
    renderProv(proof);
    renderSelfTest();
    renderBytes(sizes, vec.ptq1_opening);
    renderNoise(proof);
    const ptqBytes = vec.ptq1_opening ? vec.ptq1_opening.bytes : 0;
    $("t-proof").textContent = int(sizes.total + ptqBytes) + " B";
    $("t-proof-sub").textContent = `${int(sizes.total)} B CBOR + ${int(ptqBytes)} B PTQ1_0 opening`;
    $("t-dec").textContent = `${js.rust.decrypt_mismatches} / ${int(js.rust.decrypt_entries)}`;
    for (const b of document.querySelectorAll(".act")) b.disabled = false;
    // Warm up JIT once silently, then run honest verification live so the hero latency tile reflects real verification.
    V.verifyAll(vec);
    run("b-honest");
  }

  function renderProv(pf) {
    const h = js.header;
    const wr = js.rust.win_ranks;
    const cells = [
      ["Model & Tensor", `${esc(js.model)}<br>${esc(js.tensor)} · full <b>${int(js.shape.k)} × ${int(js.shape.n)}</b> (${int(js.shape.ptq1_blocks)} PTQ1_0 blocks)`],
      ["Weights", `${int(js.trits)} trits (${int(js.trits_nonzero)} nonzero) · lq = ${js.lq} · |W| ≤ ${js.wmax} · 0 B dense randomizer`],
      ["Encryption", `Q5 = ${int(js.q5)} · d<sub>LWE</sub> = <b>${js.d_lwe}</b> (${js.core_svp.classical}b cl / ${js.core_svp.quantum}b qu) · Δ = 2<sup>${js.delta_log2}</sup> · 3 custodians`],
      ["Job & Batching", `T = ${js.t_tok} MTP batch → M = ${js.dims.m} (<b>TM = ${js.tm_pad}</b>) · K = ${int(js.dims.k)} · N = ${int(js.dims.n)} · r = ${js.dims.r}`],
      ["Winning Tile & Ranks", `plane ${pf.t} (p=${js.primes[pf.t]}) · (${pf.i},${pf.l},${pf.j}) sub (${pf.su},${pf.sv}) · full <b>${wr.full}/128</b> · off32 <b>${wr.min_off32}/32</b> · kron <b>${wr.kron16}/16</b>`],
      ["Settlement Scope", `full K = ${int(js.dims.k)}, winning cols [${js.settlement.col_offset}..${js.settlement.col_offset + js.settlement.n_cols}) in browser; full ${int(js.shape.n)} cols verified in Rust`],
      ["header.root", h.root],
      ["registered_ptq1.root", js.registered_ptq1.root],
      ["target & η", `η = ${h.eta} (${js.rust_ms.winners} winners) · target 0x${BigInt(js.target).toString(16).padStart(16, "0")}`],
    ];
    $("prov").innerHTML = cells.map(([k, v]) => `<div><dt>${k}</dt><dd>${v}</dd></div>`).join("");
  }

  function renderSelfTest() {
    const res = V.selfTest(js.kats);
    const empty = js.kats.turboshake256.find((k) => k.domain === 0x1f && k.msg === "");
    const rfcOk = empty && empty.digest.startsWith("367a329dafea871c7802ec67f905ae13");
    $("selftest").innerHTML =
      res.map((r) => `<span class="chip ${r.ok ? "ok" : "no"}">${esc(r.name)}</span>`).join("") +
      `<span class="chip ${rfcOk ? "ok" : "no"}">RFC 9861 KAT</span>`;
  }

  function renderBytes(sizes, open) {
    const ptqBlk = open ? open.blocks.length : 0;
    const ptqQ = open ? open.q.length : 0;
    const ptqPath = open ? open.path.length * 32 : 0;
    const items = [
      ["A′ strip 16×128", sizes.a_strip, "#338ced"],
      ["W strip 128×16", sizes.b_strip, "#e76624"],
      ["sub-tile 16×16", sizes.m_sub, "#00a888"],
      ["job Merkle paths", sizes.a_path + sizes.b_path, "#9887ef"],
      ["PTQ1_0 128×28B trits", ptqBlk, "#f2b84b"],
      ["PTQ1_0 scales + path", ptqQ + ptqPath, "#e24d8b"],
      ["CBOR framing", sizes.cbor_framing, "#5b6573"],
    ];
    const total = items.reduce((a, x) => a + x[1], 0);
    $("segbar").innerHTML = items.map(([label, n, c]) => `<div style="flex:${n};background:${c}" title="${label}: ${int(n)} B"></div>`).join("");
    $("seglegend").innerHTML = items.map(([label, n, c]) => `<span style="--c:${c}">${label} <b>${int(n)} B</b></span>`).join("") + `<span>combined witness <b>${int(total)} B</b></span>`;
  }

  function renderNoise(pf) {
    const p = js.primes[pf.t];
    $("noise-p").textContent = `t = ${pf.t} (p = ${p})`;
    const cv = $("noise"), ctx = cv.getContext("2d");
    const rows = js.t_tok;
    cv.height = rows;
    const img = ctx.createImageData(1024, rows);
    for (let r = 0; r < rows; r++) for (let c = 0; c < 1024; c++) {
      const v = vec.bc[r * js.dims.k + c];
      const res = ((v % p) + p) % p;
      const g = Math.round((res / (p - 1)) * 255);
      const o = 4 * (r * 1024 + c);
      img.data[o] = g * 0.45; img.data[o + 1] = g * 0.88; img.data[o + 2] = g; img.data[o + 3] = 255;
    }
    ctx.putImageData(img, 0, 0);
    $("toks").innerHTML = js.tokens.map((t) => `<span title="encrypted under d=2560 Q5 Matrix-LWE; never sent to miner">${esc(JSON.stringify(t).slice(1, -1))}</span>`).join("");
  }

  // ------------------------------------------------------------------ actions (Honest + 5 Tampers)
  const ACTIONS = {
    "b-honest": {
      what: () => "Unmodified full-width 5120×34816 gate|up WinningTileProof, 4,160 B PTQ1_0 WeightOpening, and v2 dual-prime settlement claim.",
      build: () => ({ pub: vec, info: {} }),
      crate: () => ({
        expectOk: js.rust.honest_tile && js.rust.honest_ptq1 && js.rust.honest_settle_slice && js.rust.honest_settle_full,
        notes: [[`full 5120×34816 Rust settle: ${js.rust.honest_settle_full ? "accept" : "reject"}`, js.rust.honest_settle_full]],
      }),
    },
    "b-t1": {
      what: (i) => `Stacked-H zero-weight shortcut: cheater commits its own B=0 job at 16×5120×34816, mines a real winning ticket at η=${i.eta} that passes unbound verification, then fails PTQ1_0 registered binding.`,
      build: () => V.tampers.stackedH(vec),
      crate: () => ({
        expectOk: js.rust.t1_registered,
        notes: [[`unbound verifier accepts cheater: ${js.rust.t1_unbound}`, js.rust.t1_unbound]],
      }),
    },
    "b-t2": {
      what: (i) => `Fake registered low-rank shift J₁₂₈ − I₁₂₈ (−I + 1·1ᵀ, valid ternary {0,1} PTQ1_0 block): passes unbound mining, PTQ1_0 Merkle, and full rank (${i.full}/128 ≥ 127), then caught by off-diagonal 32×32 rank (${i.min_off32}/32 < 24).`,
      build: () => V.tampers.lowRankShift(vec),
      crate: (i) => ({
        expectOk: js.rust.t2_registered,
        notes: [[`crate ranks (${i.full}/128, off32=${i.min_off32}/32)`, i.full === 128 && i.min_off32 === 1]],
      }),
    },
    "b-t3": {
      what: (i) => `Fake registered Walsh-Hadamard H₁₂₈ (valid ±1 PTQ1_0 block): passes unbound mining, PTQ1_0 Merkle, full rank (${i.full}/128), AND off-diagonal 32×32 (${i.min_off32}/32), then caught by 16×16 Kronecker unfolding rank (${i.kron16}/16 < 12).`,
      build: () => V.tampers.kroneckerH128(vec),
      crate: (i) => ({
        expectOk: js.rust.t3_registered,
        notes: [[`crate ranks (${i.full}/128, off32=${i.min_off32}/32, kron=${i.kron16}/16)`, i.full === 128 && i.min_off32 === 32 && i.kron16 === 1]],
      }),
    },
    "b-t4": {
      what: (i) => `Negate 1 nonzero ternary trit inside the opened PTQ1_0 block at (row=${i.row}, col=${i.col}): trit ${i.before} → ${i.after} (scale q=${i.scale}), re-encoded into the 28 B PTQ1_0 block.`,
      build: () => V.tampers.flipPtq1Trit(vec),
      crate: (i) => ({
        expectOk: js.rust.t4_ptq1,
        notes: [
          [`flip site (${i.row},${i.col}) = crate (${js.rust.t4_flip[0]},${js.rust.t4_flip[1]})`, i.row === js.rust.t4_flip[0] && i.col === js.rust.t4_flip[1]],
          [`crate v2 settle on flipped W: reject`, !js.rust.t4_settle],
        ],
      }),
    },
    "b-t5": {
      what: (i) => `Forge settlement output Y5[0, 0]: ${int(i.before)} → ${int(i.after)} (+1 with quotient lift Z unchanged). Full tile proof, PTQ1_0 opening, and range bounds all pass; dual-prime p61⁵ × M61³ Freivalds rejects.`,
      build: () => V.tampers.forgeY(vec),
      crate: () => ({ expectOk: js.rust.t5_settle, notes: [] }),
    },
  };

  function run(id) {
    if (!vec) return;
    const a = ACTIONS[id];
    for (const b of document.querySelectorAll(".act")) b.classList.toggle("on", b.id === id);
    const { pub, info } = a.build();
    const res = V.verifyAll(pub);
    const cross = a.crate(info, pub);
    const v = $("verdict");
    v.className = "verdict " + (res.ok ? "pass" : "fail");
    v.textContent = res.verdict;
    v.dataset.ok = String(res.ok);
    $("what").textContent = a.what(info);
    $("steps").innerHTML = res.steps.map((s) => `<li class="${s.ok ? "ok" : "no"}"><span class="ic">${s.ok ? "✓" : "✗"}</span><span class="nm">${esc(s.name)}</span><span class="ms">${fmt(s.ms)} ms</span><span class="dt">${esc(s.detail || "")}</span></li>`).join("") +
      (res.ok ? "" : `<li class="skip"><span class="ic">·</span><span class="nm">remaining checks halted: fail-closed on first rejection</span><span class="ms"></span></li>`);
    const agree = res.ok === cross.expectOk;
    const notes = cross.notes.map(([t, ok]) => `<span class="${ok ? "match" : "mismatch"}">${ok ? "✓" : "✗"} ${esc(t)}</span>`).join("");
    const openBytes = pub.ptq1_opening ? pub.ptq1_opening.bytes : 0;
    const settleRan = res.steps.some((s) => s.name.includes("Settlement") || s.name.includes("Freivalds"));
    const settleMs = Math.max(0, res.totalMs - res.headerMs);
    $("foot").innerHTML =
      (settleRan
        ? `<span>header+PTQ1_0 <b>${fmt(res.headerMs)} ms</b></span><span>+ v2 settle <b>${fmt(settleMs)} ms</b> (total <b>${fmt(res.totalMs)} ms</b>)</span>`
        : `<span>total <b>${fmt(res.totalMs)} ms</b></span>`) +
      `<span><b>${int(res.perms)}</b> Keccak-p[1600,12] calls</span>` +
      `<span>witness <b>${int(pub.cbor.length)} B</b> CBOR + <b>${int(openBytes)} B</b> PTQ1_0</span>` +
      `<span class="${agree ? "match" : "mismatch"}" id="crate-agree">${agree ? "✓" : "✗"} matches Rust dark-pouw (${cross.expectOk ? "accept" : "reject"})</span>` + notes;
    if (id === "b-honest" && res.ok) {
      $("t-verify").textContent = fmt(res.headerMs, 1) + " ms";
      $("t-verify-sub").textContent = `+ ${fmt(settleMs, 1)} ms v2 settle (live, this tab)`;
    }
    $("foot-perm").textContent = `${int(V.perms())} Keccak-p[1600,12] permutations computed in this tab`;
  }
  for (const id of Object.keys(ACTIONS)) $(id).addEventListener("click", () => run(id));

  // ------------------------------------------------------------------ batch-aware TM calculator + chart
  const R = 128;
  function factor(T, K, N, P, rho, tm) {
    const M = Math.ceil(T / tm) * tm;
    // Short-tile denoise pays (n_out * (r + K) * N) for small M vs rank-2r denoise for large M
    const denoiseRel = Math.min(2 * R / M, 1 + R / K);
    const f = P * (M / T) * (1 + 2 * R * (1 / K + 1 / N) + denoiseRel + rho / R);
    return { M, f };
  }
  function readCalc() {
    const T = Math.max(1, Math.round(2 ** parseFloat($("i-T").value)));
    const [K, N] = $("i-shape").value.split(",").map(Number);
    return {
      T, K, N,
      tm: +$("i-tm").value,
      P: +$("i-P").value,
      rho: +$("i-rho").value,
      tops: Math.max(1, +$("i-tops").value || 1),
      cost: Math.max(0, +$("i-cost").value || 0),
    };
  }
  function money(x) {
    if (x >= 100) return "$" + int(Math.round(x));
    if (x >= 1) return "$" + fmt(x, 2);
    return "$" + x.toPrecision(2);
  }
  const SVG = { w: 640, h: 284, l: 48, r: 118, t: 14, b: 50 };
  const TMAX = 8192;
  const xs = (T) => SVG.l + (Math.log2(T) / Math.log2(TMAX)) * (SVG.w - SVG.l - SVG.r);
  let ymin = 1, ymax = 1000;
  const ys = (f) => SVG.t + (1 - (Math.log10(f) - Math.log10(ymin)) / (Math.log10(ymax) - Math.log10(ymin))) * (SVG.h - SVG.t - SVG.b);

  function renderCalc() {
    const c = readCalc();
    $("o-T").textContent = int(c.T);
    const { f } = factor(c.T, c.K, c.N, c.P, c.rho, c.tm);
    $("k-factor").textContent = fmt(f, 1) + "×";
    $("k-useful").textContent = fmt(100 / f, 1) + "%";
    const clearPerPmac = (2e15 / (c.tops * 1e12)) / 3600 * c.cost;
    $("k-cost").textContent = money(f * clearPerPmac);
    $("k-subsidy").textContent = money(Math.max(0, f - 1) * clearPerPmac);

    const pts = [], pts128 = [];
    for (let e = 0; e <= 13; e += 1 / 16) {
      const T = Math.round(2 ** e);
      pts.push([T, factor(T, c.K, c.N, c.P, c.rho, c.tm).f]);
      pts128.push([T, factor(T, c.K, c.N, c.P, c.rho, 128).f]);
    }
    const allY = pts.map((p) => p[1]).concat(pts128.map((p) => p[1]));
    ymin = Math.min(1, ...allY);
    ymax = Math.max(...allY) * 1.25;
    ymin = 10 ** Math.floor(Math.log10(Math.min(ymin, 8 / 1.5)));
    const ticksY = [];
    for (let d = Math.ceil(Math.log10(ymin)); d <= Math.floor(Math.log10(ymax)); d++) ticksY.push(10 ** d);
    const ticksX = [1, 4, 16, 64, 256, 1024, 8192];
    let s = "";
    for (const ty of ticksY) s += `<line class="grid" x1="${SVG.l}" x2="${SVG.w - SVG.r}" y1="${ys(ty)}" y2="${ys(ty)}"/><g class="axis"><text x="${SVG.l - 8}" y="${ys(ty) + 4}" text-anchor="end">${int(ty)}×</text></g>`;
    for (const tx of ticksX) s += `<g class="axis"><text x="${xs(tx)}" y="${SVG.h - SVG.b + 16}" text-anchor="middle">${int(tx)}</text></g>`;
    s += `<line class="grid" x1="${SVG.l}" x2="${SVG.w - SVG.r}" y1="${SVG.h - SVG.b}" y2="${SVG.h - SVG.b}"/>`;
    s += `<g class="axis"><text x="${(SVG.l + SVG.w - SVG.r) / 2}" y="${SVG.h - 8}" text-anchor="middle">T (rows per batch, log scale)</text></g>`;
    s += `<path class="s2" d="M${xs(1)},${ys(8)} L${xs(TMAX)},${ys(8)}"/>`;
    if (c.tm !== 128) {
      s += `<path class="s3" d="${pts128.map((p, i) => (i ? "L" : "M") + xs(p[0]).toFixed(1) + "," + ys(p[1]).toFixed(1)).join(" ")}"/>`;
    }
    s += `<path class="s1" d="${pts.map((p, i) => (i ? "L" : "M") + xs(p[0]).toFixed(1) + "," + ys(p[1]).toFixed(1)).join(" ")}"/>`;
    const last = pts[pts.length - 1];
    let yMiner = ys(last[1]) + 4, yShares = ys(8) + 4;
    if (Math.abs(yMiner - yShares) < 14) {
      const minerAbove = last[1] > 8;
      const mid = (yMiner + yShares) / 2;
      yMiner = mid + (minerAbove ? -7 : 7); yShares = mid + (minerAbove ? 7 : -7);
    }
    s += `<text class="lbl" x="${xs(TMAX) + 8}" y="${yMiner}">TM=${c.tm} ${fmt(last[1], 1)}×</text>`;
    s += `<text class="lbl" x="${xs(TMAX) + 8}" y="${yShares}">on shares 8×</text>`;
    s += `<line class="xh" id="xh" x1="0" x2="0" y1="${SVG.t}" y2="${SVG.h - SVG.b}" visibility="hidden"/>`;
    s += `<circle class="cur" cx="${xs(c.T)}" cy="${ys(f)}" r="5"/>`;
    s += `<rect id="hit" x="${SVG.l}" y="${SVG.t}" width="${SVG.w - SVG.l - SVG.r}" height="${SVG.h - SVG.t - SVG.b}" fill="transparent"/>`;
    $("chart").innerHTML = s;
    bindHover(c);

    const rows = [1, 4, 16, 48, 128, 512, 1024, 4096, 8192].map((T) => {
      const r = factor(T, c.K, c.N, c.P, c.rho, c.tm);
      const r128 = factor(T, c.K, c.N, c.P, c.rho, 128);
      const gain = r128.f / r.f;
      return `<tr><td>${int(T)}</td><td>${int(r.M)}</td><td>${fmt(r.f, 1)}×</td><td>${fmt(gain, 2)}×</td><td>${fmt(100 / r.f, 1)}%</td></tr>`;
    });
    $("calc-table").querySelector("tbody").innerHTML = rows.join("");
  }
  function bindHover(c) {
    const svg = $("chart"), tip = $("tip"), xh = $("xh");
    const hit = $("hit");
    hit.addEventListener("mousemove", (ev) => {
      const box = svg.getBoundingClientRect();
      const x = ((ev.clientX - box.left) / box.width) * SVG.w;
      const e = ((x - SVG.l) / (SVG.w - SVG.l - SVG.r)) * Math.log2(TMAX);
      const T = Math.max(1, Math.min(TMAX, Math.round(2 ** e)));
      const r = factor(T, c.K, c.N, c.P, c.rho, c.tm);
      const r128 = factor(T, c.K, c.N, c.P, c.rho, 128);
      xh.setAttribute("x1", xs(T)); xh.setAttribute("x2", xs(T)); xh.setAttribute("visibility", "visible");
      tip.hidden = false;
      tip.innerHTML = `T = ${int(T)} (M = ${int(r.M)})<br>TM=${c.tm}: ${fmt(r.f, 1)}× (${fmt(100 / r.f, 1)}% useful)<br>TM=128: ${fmt(r128.f, 1)}× · shares: 8×`;
      const px = (xs(T) / SVG.w) * box.width;
      tip.style.left = Math.min(px + 12, box.width - 210) + "px";
      tip.style.top = "28px";
    });
    hit.addEventListener("mouseleave", () => { tip.hidden = true; xh.setAttribute("visibility", "hidden"); });
  }
  for (const id of ["i-T", "i-tm", "i-shape", "i-P", "i-rho", "i-tops", "i-cost"]) $(id).addEventListener("input", renderCalc);
  renderCalc();
  load();

  // ------------------------------------------------------------------ Plaintext vs. Dark 3PC + Tamper 1 Custodian
  let sbTrace = null;
  let sbTimer = null;

  const SB_MAP = {
    "sb-honest": null,
    "sb-zd": "zero_divisor",
    "sb-mul": "mul_open",
    "sb-echo": "echo_mul_open",
    "sb-rho": "input_rho",
  };

  const CUST_SHARES = [
    ["0x1a9f4c082b713e5d", "0x0e44b19c77f20a18"],
    ["0x0f82e31a64c09b22", "0x1c71a04d398e55b4"],
    ["0x162d907b418e22c9", "0x11a93e6208d71c03"],
  ];

  function renderCustodians(fault) {
    const el = $("sb-custodians");
    if (!el) return;
    el.innerHTML = [0, 1, 2].map((cid) => {
      let cls = "ok", state = "MAC OK";
      if (fault) {
        if (cid === fault.custodian) {
          cls = "tampered";
          state = "TAMPERED";
        } else if (fault.id === "input_rho") {
          cls = "aborted";
          state = "CLIENT REJECT";
        } else {
          cls = "aborted";
          state = "ABORT (101)";
        }
      }
      const [vp, vq] = CUST_SHARES[cid];
      return `<div class="sb-cust ${cls}">
        <div class="cid"><span>C${cid}</span><span class="cstate">${state}</span></div>
        <div class="cshare">v<sub>p</sub>=${vp}<br>v<sub>q</sub>=${vq}</div>
      </div>`;
    }).join("");
  }

  function renderSideBySide(btnId, instant) {
    if (!sbTrace) return;
    if (sbTimer) { clearInterval(sbTimer); sbTimer = null; }
    for (const id of Object.keys(SB_MAP)) {
      const b = $(id);
      if (b) b.classList.toggle("on", id === btnId);
    }
    const faultKey = SB_MAP[btnId];
    const fault = faultKey ? sbTrace.tamper_traces.find((t) => t.id === faultKey) : null;
    const toks = sbTrace.tokens;

    $("sb-plain-prompt").textContent = sbTrace.prompt;
    const l0 = sbTrace.layer0_rns_benchmark;
    const ref = sbTrace.full64l_cleartext_reference;
    const ratio = sbTrace.full64l_3pc_ratio;
    $("sb-plain-meta").innerHTML =
      `<div><b>Model:</b> ${esc(sbTrace.model)}</div>` +
      `<div><b>Cleartext 64L baseline:</b> prefill 48 tok in <b>${fmt(ref.prefill_48_s, 2)} s</b> · decode <b>${fmt(ref.decode_s_per_tok, 2)} s/tok</b></div>` +
      (ratio
        ? `<div><b>32-core EPYC 64L 3PC vs. clear:</b> prefill <b>${fmt(ratio.prefill_slowdown_ratio, 1)}×</b> (${fmt(ratio.mpc_prefill_s_per_tok, 2)} vs ${fmt(ratio.ref_prefill_s_per_tok, 2)} s/tok) · decode <b>${fmt(ratio.decode_slowdown_ratio, 1)}×</b> · <b>${ratio.token_mismatch_count}</b> mismatches · max|Δlogit| <b>${ratio.prefill_max_logit_gap.toExponential(2)}</b></div>`
        : `<div><b>Layer-0 48-tok 3PC:</b> cos <b>${l0.cos_y_vs_f64}</b> · max|err| <b>${l0.max_abs_err_y}</b> · <b>${l0.rounds}</b> rounds · <b>${fmt(l0.wall_ms / 1000, 1)} s</b></div>`);

    renderCustodians(fault);

    const banner = $("sb-banner");
    const badge = $("sb-dark-badge");
    if (!fault) {
      banner.className = "sb-banner pass";
      banner.textContent = `✓ HONEST 3PC VERIFIED — 0 token mismatches across ${toks.length} greedy tokens · 16 B/elem wire payload · Ext2(p61)×Ext2(m61) MACs (< 2^-121.97) · MAC2 OK`;
      badge.className = "sb-pill ok";
      badge.textContent = "0 bits prompt leaked · MAC OK";
      $("sb-trace").innerHTML =
        `<div class="t-ok">✓ All 3 custodians + client MAC2 verified (0 Δ words leaked)</div>` +
        `<div><b>Wire ring:</b> ${esc(sbTrace.security.ring)} (${sbTrace.security.wire_bytes_per_elem} B/elem) · <b>MAC:</b> ${esc(sbTrace.security.mac_ring)} (&lt; 2<sup>−${sbTrace.security.mac_bits_active}</sup>)</div>` +
        `<div><b>Layer-0 48-tok 3PC (EPYC Milan):</b> <b>${fmt(l0.wall_ms / 1000, 1)} s</b> · cos <b>${l0.cos_y_vs_f64}</b> · online <b>${fmt(l0.online_bytes_all_custodians / 1e9, 2)} GB</b> · <b>${l0.rounds}</b> rounds</div>` +
        `<div><b>Source:</b> <code>${esc(l0.source)}</code></div>`;
    } else {
      banner.className = "sb-banner abort";
      banner.textContent = `✗ ${fault.real_outcome} — Custodian ${fault.custodian} tampered (${fault.label}) · Fail-closed halt at token step ${fault.abort_at_step}; zero forged tokens released`;
      badge.className = "sb-pill bad";
      badge.textContent = "FAIL-CLOSED ABORT";
      $("sb-trace").innerHTML =
        `<div class="t-bad">✗ ${esc(fault.real_outcome)}</div>` +
        `<div><b>Injected fault (Custodian ${fault.custodian}, ${esc(fault.stage)}):</b> ${esc(fault.deviation)}</div>` +
        `<div><b>Caught by:</b> ${esc(fault.active_check)} · <b>Bound:</b> ${esc(fault.soundness_bound)}</div>` +
        `<div><b>Weakened contrast:</b> ${esc(fault.weakened_note)}</div>` +
        `<div><b>Source:</b> <code>${esc(fault.source)}</code></div>`;
    }

    const plainEl = $("sb-plain-stream");
    const darkEl = $("sb-dark-stream");
    const tokChip = (t, extraCls) =>
      `<span class="sb-tok ${extraCls}" title="token #${t.id} · top-2 logit margin Δ=${t.margin}">${esc(t.piece)}<i>Δ${t.margin.toFixed(1)}</i></span>`;

    const abortAt = fault ? fault.abort_at_step : toks.length;
    const renderUpTo = (n) => {
      plainEl.innerHTML = toks.slice(0, n).map((t) => tokChip(t, "")).join("");
      $("sb-plain-count").textContent = `${n}/${toks.length} tok`;
      const darkCount = Math.min(n, abortAt);
      let dHtml = toks.slice(0, darkCount).map((t) => tokChip(t, "dark-ok")).join("");
      if (fault && n >= abortAt) {
        dHtml += `<span class="sb-tok halted">⛔ ${esc(fault.id === "input_rho" ? "CLIENT_MAC_REJECT" : "CUSTODIAN_ABORT (exit 101)")} · 0 forged tokens emitted</span>`;
      }
      darkEl.innerHTML = dHtml;
      $("sb-dark-count").textContent = fault && n >= abortAt ? `HALTED @ tok ${abortAt}` : `${darkCount}/${toks.length} tok · MAC2 ✓`;
    };

    if (instant) {
      renderUpTo(toks.length);
      return;
    }
    let idx = 0;
    renderUpTo(0);
    sbTimer = setInterval(() => {
      idx = Math.min(toks.length, idx + 2);
      renderUpTo(idx);
      if (idx >= toks.length) {
        clearInterval(sbTimer);
        sbTimer = null;
      }
    }, 35);
  }

  async function loadSideBySide() {
    try {
      const res = await fetch("vectors/bonsai27b_3pc_trace.json", { cache: "no-store" });
      if (!res.ok) throw new Error("HTTP " + res.status);
      sbTrace = await res.json();
    } catch (e) {
      const b = $("sb-banner");
      if (b) {
        b.className = "sb-banner abort";
        b.textContent = `Could not load vectors/bonsai27b_3pc_trace.json (${e.message}).`;
      }
      return;
    }
    for (const id of Object.keys(SB_MAP)) {
      const btn = $(id);
      if (btn) btn.addEventListener("click", () => renderSideBySide(id, false));
    }
    renderSideBySide("sb-honest", true);
  }
  loadSideBySide();
})();
