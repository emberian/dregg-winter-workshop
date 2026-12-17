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

  const honest = { price: 35, dual: 35, fills: [18, 24, 0, 0, 20, 22, 0, 0] };
  const SCENARIOS = {
    honest,
    "alternate-dual": { ...honest, dual: 38 },
    "bad-dual": { ...honest, dual: 39 },
    mev: { ...honest, fills: [10, 24, 8, 0, 20, 22, 0, 0] },
    unbalanced: { ...honest, fills: [18, 24, 4, 0, 20, 22, 0, 0] },
  };

  // Same tie breaks as dark_fba::scan_histogram. Bids at this tick count
  // toward volume, but only strictly higher bids count toward crossing.
  function scanBook() {
    const bids = Array(64).fill(0);
    const asks = Array(64).fill(0);
    for (const o of BASE_ORDERS) (o.buy ? bids : asks)[o.tick] += o.qty;
    let demand = bids.reduce((sum, qty) => sum + qty, 0);
    let supply = 0, volume = 0, price = 64, dual = 64;
    for (let tick = 0; tick < bids.length; tick++) {
      supply += asks[tick];
      const matched = Math.min(supply, demand);
      if (matched > volume) {
        volume = matched;
        price = tick;
      }
      demand -= bids[tick];
      if (dual === 64 && supply >= demand) dual = tick;
    }
    return { volume, price, dual };
  }
  const book = scanBook();

  function verifyScenario(sc) {
    let buySum = 0, sellSum = 0, surplus = 0, dualUb = 0;
    let boundsOk = true, irOk = true;
    const conflicts = [];

    const rows = BASE_ORDERS.map((o, i) => {
      const f = sc.fills[i];
      if (f < 0 || f > o.qty) boundsOk = false;
      if (o.buy) buySum += f;
      else sellSum += f;

      const sign = o.buy ? 1 : -1;
      surplus += sign * f * o.tick;
      if (f > 0 && sign * (o.tick - sc.price) < 0) irOk = false;
      const margin = sign * (o.tick - sc.dual);
      dualUb += o.qty * Math.max(0, margin);

      let status = f === 0 ? "Resting" : f === o.qty ? "Filled" : "Partial";
      let statusClass = f === 0 ? "rest" : "ok";
      if ((margin > 0 && f !== o.qty) || (margin < 0 && f !== 0)) {
        status = margin > 0 ? "Must fill" : "Must rest";
        statusClass = "bad";
        conflicts.push(o.id);
      }
      return { ...o, fill: f, status, statusClass };
    });

    const balanced = buySum === sellSum;
    const checks = [
      { ok: boundsOk, text: "Each fill is within the order quantity" },
      { ok: balanced, text: `Balance · ${buySum} bought, ${sellSum} sold` },
      { ok: irOk, text: `Order limits at price ${sc.price}` },
      { ok: conflicts.length === 0, text: `Complementary slackness at dual ${sc.dual}${conflicts.length ? " · check " + conflicts.join(", ") : ""}` },
      { ok: surplus === dualUb, text: `Strong duality · ${surplus} ${surplus === dualUb ? "=" : "≠"} ${dualUb}` },
      { ok: sc.price === book.price && balanced && buySum === book.volume,
        text: `First maximum volume · ${book.volume} units at price ${book.price}` },
      { ok: sc.dual === book.dual, text: `First crossing · required dual ${book.dual}, proposed ${sc.dual}` },
    ];
    return { rows, buySum, sellSum, surplus, dualUb, checks, accepted: checks.every(c => c.ok) };
  }

  function explain(sc, res) {
    if (res.buySum !== res.sellSum) {
      return `Buyers receive ${res.buySum} units while sellers supply ${res.sellSum}. The surplus comparison only applies to balanced trades.`;
    }
    if (res.surplus < res.dualUb) {
      const reason = sc.dual === book.dual
        ? "Moving units from B0 to the lower bid B2 keeps volume unchanged but reduces surplus."
        : `At dual ${sc.dual}, B1 must rest and S2 must fill. The proposed trades do the opposite.`;
      return `${reason} The bound of ${res.dualUb} exceeds the surplus of ${res.surplus} by ${res.dualUb - res.surplus}.`;
    }
    if (sc.dual !== book.dual) {
      return `Dual ${sc.dual} proves the same optimal surplus of ${res.surplus}. The certificate requires ${book.dual}, the first tick where supply covers all higher bids.`;
    }
    return `These trades reach the upper bound of ${res.dualUb}. No balanced allocation can earn more surplus. Try a different dual while keeping the fills fixed.`;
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
      res.accepted ? "CLEARING CERTIFICATE ACCEPTED" : "CLEARING CERTIFICATE REJECTED"
    }</span>${explain(sc, res)}`;

    document.getElementById("fba-metrics").innerHTML = [
      ["Trade price", sc.price],
      ["Proposed dual", sc.dual],
      ["Bought / sold", `${res.buySum} / ${res.sellSum}`],
      ["Surplus vs bound", `${res.surplus} vs ${res.dualUb}`],
    ]
      .map(([k, v]) => `<div class="kv-item"><dt>${k}</dt><dd>${v}</dd></div>`)
      .join("");

    document.getElementById("fba-checks").innerHTML = res.checks
      .map((c) => `<li class="${c.ok ? "ok" : "fail"}">${c.ok ? "[PASS]" : "[FAIL]"} ${c.text}</li>`)
      .join("");
  }

  document.querySelectorAll(".chip[data-scenario]").forEach((btn) => {
    btn.addEventListener("click", () => {
      document.querySelectorAll(".chip[data-scenario]").forEach((b) => {
        b.classList.toggle("active", b === btn);
        b.setAttribute("aria-pressed", String(b === btn));
      });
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
      body: "The standalone dsig-vulkan crate implements Keccak traces, GKR chi rounds, TurboSHAKE256 Merkle trees, Ring71 NTT, and OuterLab71 tier-1 commitments in Vulkan compute shaders, verified differentially against CPU. dsig-hypergraph proves open-hypergraph tensor programs (Ternary Bonsai 27B Hadamard layers and LoRA training steps) via reverse-mode sumcheck and Shout lookups.",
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
