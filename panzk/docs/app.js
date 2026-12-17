(function () {
  "use strict";

  const PROFILES = {
    "sidecar-e80": {
      totalBytes: 172732,
      segments: [
        { label: "Binary half (Pancake glue, SHA-256, clientDataJSON automaton)", bytes: 89292, color: "#34d399" },
        { label: "P-256 half: dsig-sidecar linked proof", bytes: 83383, color: "#a78bfa" },
        { label: "3x128-bit MAC Link Payload", bytes: 48, color: "#fbbf24" },
        { label: "Framing", bytes: 9, color: "#94a3b8" },
      ],
    },
    "sidecar-s128": {
      totalBytes: 269840,
      segments: [
        { label: "Binary half (Pancake glue, SHA-256, clientDataJSON automaton)", bytes: 109116, color: "#34d399" },
        { label: "P-256 half: dsig-sidecar linked proof", bytes: 160667, color: "#a78bfa" },
        { label: "3x128-bit MAC Link Payload", bytes: 48, color: "#fbbf24" },
        { label: "Framing", bytes: 9, color: "#94a3b8" },
      ],
    },
    "now-faest": {
      setup: "536.6 ms",
      firstProve: "7.29 s",
      warmProve: "7.67–7.89 s",
      verify: "352–456 ms",
      rss: "2,646 MiB",
      totalBytes: 445587,
      segments: [
        { label: "VOLE-in-the-head (faest-128s, dedup)", bytes: 151341, color: "#34d399" },
        { label: "400-bit WHIR-R0 Merkle Siblings", bytes: 142050, color: "#38bdf8" },
        { label: "Ring71 / OuterLab Tail", bytes: 90776, color: "#a78bfa" },
        { label: "WHIR-R0 Query Values + Salts", bytes: 41780, color: "#fbbf24" },
        { label: "Collapsed Col & Inverse Evals", bytes: 10523, color: "#f472b6" },
        { label: "Unified PIOP + WHIR Sumchecks", bytes: 8313, color: "#fb7185" },
        { label: "Roots, Framing & 48 B MACs", bytes: 804, color: "#94a3b8" },
      ],
    },
    "now-qrom": {
      setup: "536.6 ms",
      firstProve: "7.87 s",
      warmProve: "7.41–7.59 s",
      verify: "1,718–1,976 ms",
      rss: "3,457 MiB",
      totalBytes: 491919,
      segments: [
        { label: "VOLE-in-the-head (qrom-s, tau=14)", bytes: 199235, color: "#34d399" },
        { label: "400-bit WHIR-R0 Merkle Siblings", bytes: 140450, color: "#38bdf8" },
        { label: "Ring71 / OuterLab Tail", bytes: 90814, color: "#a78bfa" },
        { label: "WHIR-R0 Query Values + Salts", bytes: 41780, color: "#fbbf24" },
        { label: "Collapsed Col & Inverse Evals", bytes: 10523, color: "#f472b6" },
        { label: "Unified PIOP + WHIR Sumchecks", bytes: 8313, color: "#fb7185" },
        { label: "Roots, Framing & 48 B MACs", bytes: 804, color: "#94a3b8" },
      ],
    },
    "after-faest": {
      setup: "113.9 ms",
      firstProve: "11.50 s",
      warmProve: "8.80–11.22 s",
      verify: "255–348 ms",
      rss: "1,712 MiB",
      totalBytes: 947551,
      segments: [
        { label: "VOLE-in-the-head (faest-128s)", bytes: 158835, color: "#34d399" },
        { label: "P-256 Col & Inverse Evals", bytes: 397320, color: "#a78bfa" },
        { label: "WHIR Merkle Siblings", bytes: 214816, color: "#38bdf8" },
        { label: "WHIR Query Values + Salts", bytes: 130784, color: "#fbbf24" },
        { label: "PIOP + WHIR Sumchecks", bytes: 38800, color: "#fb7185" },
        { label: "Roots, Framing & 48 B MACs", bytes: 6996, color: "#94a3b8" },
      ],
    },
    "before-faest": {
      setup: "670–680 ms",
      firstProve: "62.16 s",
      warmProve: "9.30 s",
      verify: "265–268 ms",
      rss: "926 MiB",
      totalBytes: 1113166,
      segments: [
        { label: "VOLE-in-the-head (faest-128s)", bytes: 158835, color: "#34d399" },
        { label: "P-256 Col & Inverse Evals", bytes: 410920, color: "#a78bfa" },
        { label: "WHIR Merkle Siblings", bytes: 290304, color: "#38bdf8" },
        { label: "WHIR Query Values + Salts", bytes: 208000, color: "#fbbf24" },
        { label: "PIOP + WHIR Sumchecks", bytes: 32120, color: "#fb7185" },
        { label: "Roots, Framing & 48 B MACs", bytes: 12987, color: "#94a3b8" },
      ],
    },
    "after-qrom": {
      setup: "113.9 ms",
      firstProve: "11.45 s",
      warmProve: "10.58–11.12 s",
      verify: "492–503 ms",
      rss: "1,710 MiB",
      totalBytes: 1110557,
      segments: [
        { label: "VOLE-in-the-head (qrom-s)", bytes: 323409, color: "#34d399" },
        { label: "P-256 Joint WHIR + PIOP", bytes: 787100, color: "#a78bfa" },
        { label: "3x128-bit MAC Link Payload", bytes: 48, color: "#fbbf24" },
      ],
    },
    "before-qrom": {
      setup: "670–680 ms",
      firstProve: "66.50 s",
      warmProve: "9.99 s",
      verify: "656–713 ms",
      rss: "955 MiB",
      totalBytes: 1278268,
      segments: [
        { label: "VOLE-in-the-head (qrom-s)", bytes: 323409, color: "#34d399" },
        { label: "P-256 Split WHIR + PIOP", bytes: 954811, color: "#a78bfa" },
        { label: "3x128-bit MAC Link Payload", bytes: 48, color: "#fbbf24" },
      ],
    },
  };

  function fmtBytes(b) {
    return `${b.toLocaleString("en-US")} B (${(b / 1024).toFixed(1)} KiB)`;
  }

  function renderProfile(key) {
    const p = PROFILES[key];
    document.getElementById("pk-metrics").innerHTML = [
      ["Cold Setup", p.setup],
      ["First Prove", p.firstProve],
      ["Warm Prove", p.warmProve],
      ["Verify", p.verify],
      ["Peak RSS", p.rss],
    ]
      .filter(([, v]) => v !== undefined)
      .map(([k, v]) => `<div class="m-box"><span>${k}</span><strong>${v}</strong></div>`)
      .join("");

    document.getElementById("pk-total-label").textContent = fmtBytes(p.totalBytes);

    document.getElementById("pk-bar").innerHTML = p.segments
      .map((s) => {
        const pct = Math.max(0.6, (s.bytes / p.totalBytes) * 100);
        return `<div class="bar-seg" style="width:${pct.toFixed(2)}%;background:${s.color}" title="${s.label}: ${s.bytes.toLocaleString("en-US")} B"></div>`;
      })
      .join("");

    document.getElementById("pk-legend").innerHTML = p.segments
      .map(
        (s) => `<div class="leg-item">
          <span class="swatch" style="background:${s.color}"></span>
          <span>${s.label}</span>
          <span class="leg-val">${(s.bytes / 1024).toFixed(1)} KiB</span>
        </div>`
      )
      .join("");
  }

  document.querySelectorAll(".chip[data-profile]").forEach((btn) => {
    btn.addEventListener("click", () => {
      document.querySelectorAll(".chip[data-profile]").forEach((b) => b.classList.remove("active"));
      btn.classList.add("active");
      renderProfile(btn.dataset.profile);
    });
  });

  const STAGES = {
    pan: {
      title: "Stage 01 · panLang Frontend, CallInline & PanSafe",
      body: "Application logic is written in CakeML's panLang with parameterized entries, acyclic multi-function Call/DecCall inlining (CallInline.lean), and subword loads/stores (Subword.lean). panSafeB statically verifies variable scoping and word shapes so pan_sound_strong / pan_params_sound_strong require zero assumption of a non-failing run.",
      badges: ["PanSafe.lean", "CallInline.lean", "Subword.lean", "pan_sound_strong (0 sorry)"],
      note: "Limit: PanSafe excludes globals (localisedProg) and shared memory; loops carry per-loop static bounds < 2^64.",
    },
    crep: {
      title: "Stage 02 · crepLang, RVSDG Region.theta & O(1) TwistRam",
      body: "Ports CakeML's pan_to_crep pass (compile_prog_correct) and lowers structured loops to Region.theta with per-loop tight bounds (up to 213.9x smaller on nested loops). TwistRam.twistRegion replaces O(ncells^2) memory mux trees with O(1) (live, isWrite, addr, val) event ports proved against Dsig.Piop.Twist.twist_identities_iff.",
      badges: ["CompileProof.lean", "TwistRam.lean", "ToRegion.lean", "panzk-zkvm ProgramBundle"],
      note: "Limit: General .sexp System::wiring emission remains open; slice and zkTLS wirings are authored and falsifier-tested in Rust.",
    },
    desc: {
      title: "Stage 03 · Verified AngelicCert & PQ zkTLS 1.3 (panzk-zktls)",
      body: "AngelicCert.lean + crates/panzk-zkvm/src/angelic_cert.rs ship Lean-verified U256AddGlue, U256ModWitnessGlue, overflow-guarded FarkasCertGlue (y_i < 2^16), and branchless MerkleVerifyGlue (@blake3/@sha256). crates/panzk-zktls proves TLS 1.3 ChaCha20-Poly1305 records on Lean-emitted word gadgets (307 ms warm prove, 118 ms verify at 128-bit QROM); an oracle receipt binds a co-signing proxy's ML-DSA-44 attestation and a public, framing-checked HTTP header window.",
      badges: ["AngelicCert.lean", "angelic_cert.rs", "panzk-zktls", "ZkTlsProvenance.lean"],
      note: "Guarantee: Falsifiers check wraparound forgery, forged Poly1305 tags, records fabricated under a self-chosen key, transplanted or stale proxy attestations, Transfer-Encoding and Content-Length smuggling, and wrong TLS 1.3 0x17 content type.",
    },
    hybrid: {
      title: "Stage 04 · Sub-500 KB Passkey (VOLE + WHIR-R0 + Ring71 Tail)",
      body: "Binary glue + 3x SHA-256 + JSON suffix automaton run in wire-deduplicated VOLE-in-the-head (151.3 KB faest-128s / 199.2 KB qrom-s tau=14), while P-256 ECDSA runs a unified linked sumcheck with ec_collapse/fk_collapse, 61-bit packing, 400-bit Merkle WHIR Round-0, and a Ring71/OuterLab tail (292.6–294.2 KB P-256), bound by three 128-bit masked MACs.",
      badges: ["dsig-v2 @ 7c0e27b", "444 / 492 KB", "retired"],
      note: "Retired: the passkey's P-256 half is now dsig-sidecar's linked proof over the Lean-emitted circuit (p256Sidecar_sound); this stage's Fp61 opening, its JointWhirP256 schedule pins and zk_passkey_ring71_tail_rbr_sound were deleted (1a51e1381).",
    },
    hol: {
      title: "Stage 05 · HOL4 OpenTheory Kernel & CompilerBridge",
      body: "HolMeta/CompilerBridge.lean (hol_panSem_entry_sound, hol_panSem_params_sound, hol_panSem_callInline_sound, hol_panSem_twistRam_binary_sound, hol_panSem_subword_twist_sound, hol_panSem_appGlue_witness_sound) connects any standard HOL model (M, R) satisfying PanEvaluateEquations M R (non-vacuous via StdBase) directly to every compiled Pancake construct, with LinkFastSem proving defineTypeOp closure soundness.",
      badges: ["CompilerBridge.lean", "PanSemPort.lean", "LinkFastSem.lean", "BoolDefsTrue.lean"],
      note: "Limit: Automatically instantiating a concrete PanSemRep directly from the linked min/bool/panSem OpenTheory article closure remains an explicit open milestone.",
    },
  };

  function renderStage(key) {
    const s = STAGES[key];
    document.getElementById("stage-panel").innerHTML = `
      <h3>${s.title}</h3>
      <p style="margin:0;color:#c7cde0">${s.body}</p>
      <div class="stage-badges">${s.badges.map((b) => `<span class="s-badge">${b}</span>`).join("")}</div>
      <p style="margin:0.35rem 0 0;color:var(--muted);font-size:0.86rem">${s.note}</p>
    `;
  }

  document.querySelectorAll(".stage-btn[data-stage]").forEach((btn) => {
    btn.addEventListener("click", () => {
      document.querySelectorAll(".stage-btn[data-stage]").forEach((b) => {
        b.classList.remove("active");
        b.setAttribute("aria-selected", "false");
      });
      btn.classList.add("active");
      btn.setAttribute("aria-selected", "true");
      renderStage(btn.dataset.stage);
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

  renderProfile("sidecar-e80");
  renderStage("pan");
})();
