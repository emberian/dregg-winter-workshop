// SPDX-License-Identifier: Apache-2.0 OR MIT
// Page wiring for the Dark-PoUW microsite. All cryptography lives in verifier.js.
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
      $("prov").innerHTML = `<div class="loading">Could not load <code>vectors/real_bonsai27b_proof.json</code> (${esc(e.message)}). Browsers refuse <code>fetch</code> on <code>file://</code>; serve the folder, e.g. <code>python3 -m http.server -d docs</code>.</div>`;
      return;
    }
    vec = V.loadVector(js);
    const { sizes, proof } = V.decodeProof(vec.cbor);
    vec.sizes = sizes;
    renderProv(proof);
    renderSelfTest();
    renderBytes(sizes);
    renderNoise(proof);
    $("t-proof").textContent = int(sizes.total) + " B";
    $("t-dec").textContent = `${js.rust.decrypt_mismatches} / ${int(js.rust.decrypt_entries)}`;
    for (const b of document.querySelectorAll(".act")) b.disabled = false;
  }

  function renderProv(pf) {
    const h = js.header;
    const cells = [
      ["Model", js.model],
      ["Tensor", `${js.tensor}<br>rows ${js.slice.out_channels.join("–")} × cols ${js.slice.in_dims.join("–")} of ${js.slice.full_shape.join(" × ")}`],
      ["Weights", `${int(js.trits)} trits (${int(js.trits_nonzero)} nonzero) · integer group scales lq = ${js.lq} · |W| ≤ ${js.wmax}`],
      ["Encryption", `Q5 = ${int(js.q5)} · d<sub>LWE</sub> = ${js.d_lwe} · Δ = 2<sup>${js.delta_log2}</sup> · 3 custodians · ${esc(js.key_and_seeds)}`],
      ["Job", `T = ${js.t_tok} rows (padded to ${js.dims.m}) · K = ${js.dims.k} · N = ${js.dims.n} · r = ${js.dims.r} · planes ${js.primes.join(", ")}`],
      ["Winning tile", `plane ${pf.t} (p = ${js.primes[pf.t]}) · (i, l, j) = (${pf.i}, ${pf.l}, ${pf.j}) · sub (${pf.su}, ${pf.sv}) · ${js.rust_ms.winners} winners at η = ${h.eta}`],
      ["σ", h.sigma],
      ["root", h.root],
      ["target", "0x" + BigInt(js.target).toString(16).padStart(16, "0") + ` (≈ 2<sup>${Math.log2(Number(js.target)).toFixed(2)}</sup>)`],
    ];
    $("prov").innerHTML = cells.map(([k, v]) => `<div><dt>${k}</dt><dd>${v}</dd></div>`).join("");
  }

  function renderSelfTest() {
    const res = V.selfTest(js.kats);
    const empty = js.kats.turboshake256.find((k) => k.domain === 0x1f && k.msg === "");
    const rfcOk = empty && empty.digest.startsWith("367a329dafea871c7802ec67f905ae13");
    $("selftest").innerHTML =
      res.map((r) => `<span class="chip ${r.ok ? "ok" : "no"}">${esc(r.name)}</span>`).join("") +
      `<span class="chip ${rfcOk ? "ok" : "no"}">RFC 9861 TurboSHAKE256("") vector</span>`;
  }

  const SEG = [
    ["a_strip", "A′ strip 16×128 (ciphertext)", "#338ced"],
    ["b_strip", "W strip 128×16 (weights)", "#e76624"],
    ["m_sub", "sub-tile 16×16", "#00a888"],
    ["a_path", "A Merkle path", "#9887ef"],
    ["b_path", "W Merkle path", "#e24d8b"],
    ["cbor_framing", "CBOR framing", "#5b6573"],
  ];
  function renderBytes(sizes) {
    $("segbar").innerHTML = SEG.map(([k, label, c]) => `<div style="flex:${sizes[k]};background:${c}" title="${label}: ${sizes[k]} B"></div>`).join("");
    $("seglegend").innerHTML = SEG.map(([k, label, c]) => `<span style="--c:${c}">${label} <b>${int(sizes[k])} B</b></span>`).join("") + `<span>total <b>${int(sizes.total)} B</b></span>`;
  }

  function renderNoise(pf) {
    const p = js.primes[pf.t];
    $("noise-p").textContent = `t = ${pf.t} (p = ${p})`;
    const cv = $("noise"), ctx = cv.getContext("2d");
    const img = ctx.createImageData(1024, 8);
    for (let r = 0; r < 8; r++) for (let c = 0; c < 1024; c++) {
      const v = vec.bc[r * js.dims.k + c];
      const res = ((v % p) + p) % p;
      const g = Math.round((res / (p - 1)) * 255);
      const o = 4 * (r * 1024 + c);
      img.data[o] = g * 0.55; img.data[o + 1] = g * 0.9; img.data[o + 2] = g; img.data[o + 3] = 255;
    }
    ctx.putImageData(img, 0, 0);
    $("toks").innerHTML = js.tokens.map((t) => `<span title="encrypted, never sent to the miner">${esc(JSON.stringify(t).slice(1, -1))}</span>`).join("");
  }

  // ------------------------------------------------------------------ actions
  const ACTIONS = {
    "b-honest": {
      what: () => "The exported proof, header and settlement claim, unmodified.",
      build: () => ({ pub: vec, info: {} }),
      crate: () => ({ expectOk: js.rust.honest_tile && js.rust.honest_settle, notes: [] }),
    },
    "b-t1": {
      what: (i) => `Shortcut: the miner hashes A_strip·B_strip mod p without the GL₁₂₈ noise, then grinds two bytes of the tile until the ticket wins (${int(i.tries)} TurboSHAKE256 tries, ${fmt(i.grindMs)} ms, ${i.won ? "ticket wins" : "no win"}).`,
      build: () => V.tampers.shortcut(vec),
      crate: (i) => ({ expectOk: js.rust.t1_tile, notes: [[`grind tries ${i.tries} = crate ${js.rust.t1_grind_tries}`, i.tries === js.rust.t1_grind_tries]] }),
    },
    "b-t2": {
      what: (i) => `Flip one ternary trit inside the opened W strip: W[${i.k}, ${i.n}] = ${i.before} → ${i.after} (trit sign flip × integer group scale), in the public weights and in the proof.`,
      build: () => V.tampers.flipTrit(vec),
      crate: (i) => ({ expectOk: js.rust.t2_tile, notes: [[`flip site (${i.k}, ${i.n}) = crate (${js.rust.t2_flip.join(", ")})`, i.k === js.rust.t2_flip[0] && i.n === js.rust.t2_flip[1]], [`crate settlement on the flipped W: ${js.rust.t2_settle ? "accepted" : "rejected"}`, !js.rust.t2_settle]] }),
    },
    "b-t3": {
      what: (i) => `Replay the winning proof under nonce η = ${i.eta} instead of ${vec.header.eta}. The noise and the ticket both re-derive from the new header.`,
      build: () => V.tampers.replayNonce(vec),
      crate: (i, pub) => {
        const pf = V.decodeProof(vec.cbor).proof;
        const tk = V.ticketFrom(V.ticketMidstate(pub.header), pf, pf.m_sub).toString();
        return { expectOk: js.rust.t3_tile, notes: [[`replayed ticket = crate ${js.rust.t3_ticket}`, tk === js.rust.t3_ticket]] };
      },
    },
    "b-t4": {
      what: (i) => `Claim Y5[0, 0] = ${int(i.after)} instead of ${int(i.before)}: one output entry off by one, with the lift Z unchanged.`,
      build: () => V.tampers.forgeY(vec),
      crate: () => ({ expectOk: js.rust.t4_settle, notes: [] }),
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
      (res.ok ? "" : `<li class="skip"><span class="ic">·</span><span class="nm">remaining checks not reached: the first failure rejects</span><span class="ms"></span></li>`);
    const agree = res.ok === cross.expectOk;
    const notes = cross.notes.map(([t, ok]) => `<span class="${ok ? "match" : "mismatch"}">${ok ? "✓" : "✗"} ${esc(t)}</span>`).join("");
    $("foot").innerHTML =
      `<span>total <b>${fmt(res.totalMs)} ms</b></span><span><b>${int(res.perms)}</b> Keccak-p[1600,12] calls</span>` +
      `<span>proof <b>${int(pub.cbor.length)} B</b></span>` +
      `<span class="${agree ? "match" : "mismatch"}" id="crate-agree">${agree ? "✓" : "✗"} same verdict as the dark-pouw crate (${cross.expectOk ? "accept" : "reject"})</span>` + notes;
    if (id === "b-honest" && res.ok) $("t-verify").textContent = fmt(res.totalMs, 1) + " ms";
    $("foot-perm").textContent = `${int(V.perms())} Keccak-p[1600,12] permutations computed in this tab`;
  }
  for (const id of Object.keys(ACTIONS)) $(id).addEventListener("click", () => run(id));

  // ------------------------------------------------------------------ calculator + chart
  const R = 128;
  function factor(T, K, N, P, rho) {
    const M = Math.ceil(T / R) * R;
    return { M, f: P * (M / T) * (1 + 2 * R * (1 / M + 1 / K + 1 / N) + rho / R) };
  }
  function readCalc() {
    const T = Math.max(1, Math.round(2 ** parseFloat($("i-T").value)));
    const [K, N] = $("i-shape").value.split(",").map(Number);
    return { T, K, N, P: +$("i-P").value, rho: +$("i-rho").value, tops: Math.max(1, +$("i-tops").value || 1), cost: Math.max(0, +$("i-cost").value || 0) };
  }
  function money(x) {
    if (x >= 100) return "$" + int(Math.round(x));
    if (x >= 1) return "$" + fmt(x, 2);
    return "$" + x.toPrecision(2);
  }
  const SVG = { w: 640, h: 284, l: 48, r: 112, t: 14, b: 50 };
  const TMAX = 8192;
  const xs = (T) => SVG.l + (Math.log2(T) / Math.log2(TMAX)) * (SVG.w - SVG.l - SVG.r);
  let ymin = 1, ymax = 1000;
  const ys = (f) => SVG.t + (1 - (Math.log10(f) - Math.log10(ymin)) / (Math.log10(ymax) - Math.log10(ymin))) * (SVG.h - SVG.t - SVG.b);

  function renderCalc() {
    const c = readCalc();
    $("o-T").textContent = int(c.T);
    const { f } = factor(c.T, c.K, c.N, c.P, c.rho);
    $("k-factor").textContent = fmt(f, 1) + "×";
    $("k-useful").textContent = fmt(100 / f, 1) + "%";
    const clearPerPmac = (2e15 / (c.tops * 1e12)) / 3600 * c.cost;
    $("k-cost").textContent = money(f * clearPerPmac);
    $("k-subsidy").textContent = money(Math.max(0, f - 1) * clearPerPmac);

    const pts = [];
    for (let e = 0; e <= 13; e += 1 / 16) { const T = Math.round(2 ** e); pts.push([T, factor(T, c.K, c.N, c.P, c.rho).f]); }
    ymin = Math.min(1, ...pts.map((p) => p[1])) ; ymax = Math.max(...pts.map((p) => p[1])) * 1.2;
    ymin = 10 ** Math.floor(Math.log10(Math.min(ymin, 8 / 1.5)));
    const ticksY = [];
    for (let d = Math.ceil(Math.log10(ymin)); d <= Math.floor(Math.log10(ymax)); d++) ticksY.push(10 ** d);
    const ticksX = [1, 8, 32, 128, 512, 2048, 8192];
    let s = "";
    for (const ty of ticksY) s += `<line class="grid" x1="${SVG.l}" x2="${SVG.w - SVG.r}" y1="${ys(ty)}" y2="${ys(ty)}"/><g class="axis"><text x="${SVG.l - 8}" y="${ys(ty) + 4}" text-anchor="end">${int(ty)}×</text></g>`;
    for (const tx of ticksX) s += `<g class="axis"><text x="${xs(tx)}" y="${SVG.h - SVG.b + 16}" text-anchor="middle">${int(tx)}</text></g>`;
    s += `<line class="grid" x1="${SVG.l}" x2="${SVG.w - SVG.r}" y1="${SVG.h - SVG.b}" y2="${SVG.h - SVG.b}"/>`;
    s += `<g class="axis"><text x="${(SVG.l + SVG.w - SVG.r) / 2}" y="${SVG.h - 8}" text-anchor="middle">T (rows per batch, log scale)</text></g>`;
    s += `<path class="s2" d="M${xs(1)},${ys(8)} L${xs(TMAX)},${ys(8)}"/>`;
    s += `<path class="s1" d="${pts.map((p, i) => (i ? "L" : "M") + xs(p[0]).toFixed(1) + "," + ys(p[1]).toFixed(1)).join(" ")}"/>`;
    const last = pts[pts.length - 1];
    // Direct labels at the right end; when the two ends are close, push the upper label up and the lower one down.
    let yMiner = ys(last[1]) + 4, yShares = ys(8) + 4;
    if (Math.abs(yMiner - yShares) < 14) {
      const minerAbove = last[1] > 8;
      const mid = (yMiner + yShares) / 2;
      yMiner = mid + (minerAbove ? -7 : 7); yShares = mid + (minerAbove ? 7 : -7);
    }
    s += `<text class="lbl" x="${xs(TMAX) + 8}" y="${yMiner}">miner ${fmt(last[1], 1)}×</text>`;
    s += `<text class="lbl" x="${xs(TMAX) + 8}" y="${yShares}">on shares 8×</text>`;
    s += `<line class="xh" id="xh" x1="0" x2="0" y1="${SVG.t}" y2="${SVG.h - SVG.b}" visibility="hidden"/>`;
    s += `<circle class="cur" cx="${xs(c.T)}" cy="${ys(f)}" r="5"/>`;
    s += `<rect id="hit" x="${SVG.l}" y="${SVG.t}" width="${SVG.w - SVG.l - SVG.r}" height="${SVG.h - SVG.t - SVG.b}" fill="transparent"/>`;
    $("chart").innerHTML = s;
    bindHover(c);

    const rows = [1, 16, 40, 128, 512, 1024, 2048, 4096, 8192].map((T) => { const r = factor(T, c.K, c.N, c.P, c.rho); return `<tr><td>${int(T)}</td><td>${int(r.M)}</td><td>${fmt(r.f, 1)}×</td><td>${fmt(100 / r.f, 1)}%</td></tr>`; });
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
      const r = factor(T, c.K, c.N, c.P, c.rho);
      xh.setAttribute("x1", xs(T)); xh.setAttribute("x2", xs(T)); xh.setAttribute("visibility", "visible");
      tip.hidden = false;
      tip.innerHTML = `T = ${int(T)} (M = ${int(r.M)})<br>miner ${fmt(r.f, 1)}× · useful ${fmt(100 / r.f, 1)}%<br>on shares 8×`;
      const px = (xs(T) / SVG.w) * box.width;
      tip.style.left = Math.min(px + 12, box.width - 190) + "px";
      tip.style.top = "28px";
    });
    hit.addEventListener("mouseleave", () => { tip.hidden = true; xh.setAttribute("visibility", "hidden"); });
  }
  for (const id of ["i-T", "i-shape", "i-P", "i-rho", "i-tops", "i-cost"]) $(id).addEventListener("input", renderCalc);
  renderCalc();
  load();
})();
