(function () {
  "use strict";

  const BASE_ORDERS = [
    { id: "B0", buy: true, tick: 42, qty: 18 },
    { id: "B1", buy: true, tick: 38, qty: 24 },
    { id: "B2", buy: true, tick: 35, qty: 15 },
    { id: "B3", buy: true, tick: 28, qty: 20 },
    { id: "S0", buy: false, tick: 30, qty: 20 },
    { id: "S1", buy: false, tick: 35, qty: 22 },
    { id: "S2", buy: false, tick: 38, qty: 16 },
    { id: "S3", buy: false, tick: 44, qty: 14 },
  ];

  // Optimal uniform clearing: at price p* = 35, dual d* = 35:
  // Buys with tick >= 35: B0 (18) + B1 (24) + B2 (15) = 57
  // Sells with tick <= 35: S0 (20) + S1 (22) = 42
  // Max volume V* = 42. Strictly in-the-money buys (tick > 35): B0(18), B1(24) => sum = 42, B2 gets 0.
  // Sells with tick <= 35: S0(20), S1(22) => both full.
  // Surplus = (18*42 + 24*38) - (20*30 + 22*35) = (756 + 912) - (600 + 770) = 1668 - 1370 = 298.
  // Dual upper bound at d* = 35:
  // sum_{buy} qty * max(0, tick - d*) + sum_{sell} qty * max(0, d* - tick)
  // = (18*7 + 24*3 + 15*0) + (20*5 + 22*0) = (126 + 72) + 100 = 298! Strong duality holds.
  const SCENARIOS = {
    honest: {
      price: 35,
      dual: 35,
      fills: [18, 24, 0, 0, 20, 22, 0, 0],
      note: "Exact primal-dual equality (Surplus = 298 == Dual UB = 298). Every strictly in-the-money order fills 100%; Farkas dual refutes any strictly higher surplus.",
    },
    mev: {
      price: 35,
      dual: 35,
      fills: [10, 24, 8, 0, 20, 22, 0, 0],
      note: "A corrupt sequencer underfills B0 (tick 42 > d*=35) by 8 units to hand fills to B2 (tick 35). Balanced volume (42 == 42), but primal surplus drops to 242 < 298 and violates complementary slackness!",
    },
    unbalanced: {
      price: 35,
      dual: 35,
      fills: [18, 24, 4, 0, 20, 22, 0, 0],
      note: "Malicious fill vector mints 4 unbacked buy units (Buy sum 46 != Sell sum 42). Conservation constraint fails immediately.",
    },
    "bad-dual": {
      price: 35,
      dual: 38,
      fills: [18, 24, 0, 0, 20, 22, 0, 0],
      note: "Prover submits wrong Farkas dual d* = 38 instead of d* = 35. Dual upper bound rises to 316 != primal surplus 298, failing complementary slackness.",
    },
  };

  function verifyScenario(sc) {
    let buySum = 0;
    let sellSum = 0;
    let surplus = 0;
    let dualUb = 0;
    let boundsOk = true;
    let irOk = true;
    let csOk = true;

    const rows = BASE_ORDERS.map((o, i) => {
      const f = sc.fills[i];
      if (f < 0 || f > o.qty) boundsOk = false;
      if (o.buy) {
        buySum += f;
        surplus += f * o.tick;
        if (f > 0 && o.tick < sc.price) irOk = false;
        if (o.tick > sc.dual && f !== o.qty) csOk = false;
        if (o.tick < sc.dual && f !== 0) csOk = false;
        dualUb += o.qty * Math.max(0, o.tick - sc.dual);
      } else {
        sellSum += f;
        surplus -= f * o.tick;
        if (f > 0 && o.tick > sc.price) irOk = false;
        if (o.tick < sc.dual && f !== o.qty) csOk = false;
        if (o.tick > sc.dual && f !== 0) csOk = false;
        dualUb += o.qty * Math.max(0, sc.dual - o.tick);
      }
      let status = "Resting";
      let statusClass = "rest";
      if (f > 0 && f === o.qty) { status = "Filled"; statusClass = "ok"; }
      else if (f > 0) { status = "Partial"; statusClass = "ok"; }
      if ((o.buy && o.tick > sc.dual && f !== o.qty) || (!o.buy && o.tick < sc.dual && f !== o.qty)) {
        status = "MEV Underfill";
        statusClass = "bad";
      }
      return { ...o, fill: f, status, statusClass };
    });

    const balanced = buySum === sellSum;
    const strongDuality = surplus === dualUb;
    const accepted = boundsOk && balanced && irOk && csOk && strongDuality;

    return {
      rows,
      buySum,
      sellSum,
      surplus,
      dualUb,
      accepted,
      checks: [
        { ok: boundsOk, text: "0 <= fill_i <= qty_i for all N orders" },
        { ok: balanced, text: `Market balance: sum(buy)=${buySum} == sum(sell)=${sellSum}` },
        { ok: irOk, text: `Individual rationality at uniform price p*=${sc.price}` },
        { ok: csOk, text: `Complementary slackness at Farkas dual d*=${sc.dual} (no ITM underfill)` },
        { ok: strongDuality, text: `Strong LP duality: primal surplus (${surplus}) == dual UB (${dualUb})` },
      ],
    };
  }

  function renderFba(key) {
    const sc = SCENARIOS[key];
    const res = verifyScenario(sc);

    const tbody = document.getElementById("fba-tbody");
    tbody.innerHTML = res.rows
      .map(
        (r) => `<tr>
          <td><code>${r.id}</code></td>
          <td><span class="pill ${r.buy ? "buy" : "sell"}">${r.buy ? "BUY" : "SELL"}</span></td>
          <td><code>${r.tick}</code></td>
          <td><code>${r.qty}</code></td>
          <td><code>${r.fill}</code></td>
          <td><span class="pill ${r.statusClass}">${r.status}</span></td>
        </tr>`
      )
      .join("");

    const verdict = document.getElementById("fba-verdict");
    verdict.className = `verdict-box ${res.accepted ? "pass" : "fail"}`;
    verdict.innerHTML = `<span class="verdict-title">${
      res.accepted ? "ACCEPTED · FARKAS OPTIMAL (FBA1)" : "REJECTED · INVALID CLEARING CERTIFICATE"
    }</span>${sc.note}`;

    document.getElementById("fba-metrics").innerHTML = [
      ["Uniform Price p*", sc.price],
      ["Farkas Dual d*", sc.dual],
      ["Cleared Volume", `${res.buySum} / ${res.sellSum}`],
      ["Primal vs Dual UB", `${res.surplus} vs ${res.dualUb}`],
    ]
      .map(([k, v]) => `<div class="kv-item"><dt>${k}</dt><dd>${v}</dd></div>`)
      .join("");

    document.getElementById("fba-checks").innerHTML = res.checks
      .map((c) => `<li class="${c.ok ? "ok" : "fail"}">${c.ok ? "[PASS]" : "[FAIL]"} ${c.text}</li>`)
      .join("");
  }

  document.querySelectorAll(".chip[data-scenario]").forEach((btn) => {
    btn.addEventListener("click", () => {
      document.querySelectorAll(".chip[data-scenario]").forEach((b) => b.classList.remove("active"));
      btn.classList.add("active");
      renderFba(btn.dataset.scenario);
    });
  });

  const LAYERS = {
    realcrypto: {
      title: "dsig-realcrypto — zkTLS & WebAuthn Cryptographic Coprocessors",
      body: "Emits pinned Lean descriptors for SHA-256 single-block compression, AES-128-GCM tag & disclosed plaintext (shipped Rust circuits: blocks in {2, 4, 7} and ctr_blocks in {1, 4}, max 64 B ciphertext; Lean parametric theorem up to 2^20 blocks), NIST P-256 ECDSA verification, and FIPS 204 ML-DSA-65 (with 8 pinned Keccak-f tables). Default linked P-256 uses 400-bit QROM staggered WHIR PairProof (ZKU1), with an explicit classical/heuristic-FS Ring71Tail opt-in (ZKU2).",
      badges: ["Emit/Sha256CompressSound.lean", "Emit/Aes128GcmPtGctr.lean", "Emit/P256EcdsaSound.lean", "Emit/MlDsa65KSound.lean"],
      boundary: "Boundary: P-256 proofs do not re-prove curve order cofactor 1; ML-DSA-65 SampleInBall covers challenges completed within two SHAKE blocks.",
    },
    darkcoord: {
      title: "dsig-dark-coord — Distributed Dark FBA and Ext5 Simulation, Dispatch & CCE",
      body: "evaluate_role connects three UnixRing processes and checks multiplication batches by cut-and-choose. clear_ext5_fba holds all shares and keys in one process, checks Ext5 MACs and Beaver sacrifice, and emits Solana SBF clearing certificates. Its aborts report the failing phase.",
      badges: ["DarkFbaSound.lean (0 sorry)", "304-bit Ext5 MAC", "FBA1 SBF wire parity", "CceSound.lean"],
      boundary: "The distributed Checked protocol assumes at most one corrupt custodian and authenticated setup for pairwise tapes. SBF FBA1 settlement reveals resting orders after clearing.",
    },
    spine: {
      title: "dsig-spine, dsig-piop, dsig-whir & dsig-twist — Shared Bit-Table Engine",
      body: "The standalone dsig-spine library demonstrates one opening shared across heterogeneous coprocessor relations. Combines binary-tower BinPcs over GF(2^64)/GF(2^320), multilinear WHIR over Fp61/Ext5 with ArkLib-checked DKT26 Johnson-linear plans, Twist read/write memory arguments, and BitZ ring-switch bridges.",
      badges: ["Piop/PiopSoundSat.lean", "lean-proximity CWYZ26 Thm 4.10", "law1_ast_gate.rs", "dsig-satkat"],
      boundary: "Boundary: piop_sound covers the non-hiding verifier; hiding verify_zk refinement and a composed Fiat-Shamir ZK simulator remain open in notes/theorem-chain.md.",
    },
    certs: {
      title: "dsig-certs, dsig-agg & dsig-calltree — Guardrails, PQ Sigs & Certificates",
      body: "Provides Lean-emitted AKIA secret-absence NFA descriptors (driving keygate's 16.5 ms PQ broker guardrails), leanSPHINCS / leanXMSS aggregation with Keccak-GKR + Ring71/OuterLab wrapping (dsig-compress), integer LRAT/Farkas/tropical checkers, Kripke/mu-calculus, and three-hop notarized agent receipts.",
      badges: ["NfaAbsenceCircuit::akia()", "dsig-agg XMSS", "lrat_farkas::check_farkas_unsat", "callTreeJson_sound"],
      boundary: "Boundary: dsig-lattice-pcs (Ring71/OuterLab) is binding, not hiding; NFA absence checks a single 128-byte window per proof.",
    },
    gpu: {
      title: "dsig-vulkan & dsig-hypergraph — GPU Kernels & Tensor Programs",
      body: "The standalone dsig-vulkan crate implements Keccak traces, GKR chi rounds, TurboSHAKE256 Merkle trees, Ring71 NTT, and Akita tier-1 commitments in Vulkan compute shaders, verified differentially against CPU. dsig-hypergraph proves open-hypergraph tensor programs (Ternary Bonsai 27B Hadamard layers and LoRA training steps) via reverse-mode sumcheck and Shout lookups.",
      badges: ["Vulkan SPIR-V", "tests/differential.rs", "Shout lookups", "Pancake-Catena weld"],
      boundary: "Boundary: Catena lowering covers 30 of 2,495 corpus definitions in Rust with soundness open; earlier RX 6750 XT Vulkan JSON predates CPU refactors.",
    },
  };

  function renderLayer(key) {
    const l = LAYERS[key];
    document.getElementById("arch-detail").innerHTML = `
      <h3>${l.title}</h3>
      <p>${l.body}</p>
      <div class="arch-meta">${l.badges.map((b) => `<span class="meta-badge">${b}</span>`).join("")}</div>
      <p style="color: var(--muted); font-size: 0.86rem; margin-top: 0.4rem;">${l.boundary}</p>
    `;
  }

  document.querySelectorAll(".arch-node[data-layer]").forEach((btn) => {
    btn.addEventListener("click", () => {
      document.querySelectorAll(".arch-node[data-layer]").forEach((b) => {
        b.classList.remove("active");
        b.setAttribute("aria-selected", "false");
      });
      btn.classList.add("active");
      btn.setAttribute("aria-selected", "true");
      renderLayer(btn.dataset.layer);
    });
  });

  document.querySelectorAll(".copy-btn[data-copy]").forEach((btn) => {
    btn.addEventListener("click", () => {
      const text = btn.dataset.copy;
      if (navigator.clipboard && navigator.clipboard.writeText) {
        navigator.clipboard.writeText(text).catch(() => {});
      }
      const prev = btn.textContent;
      btn.textContent = "Copied";
      setTimeout(() => { btn.textContent = prev; }, 1200);
    });
  });

  renderFba("honest");
  renderLayer("realcrypto");
})();
