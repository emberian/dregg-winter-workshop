(function () {
  "use strict";

  const PROFILES = {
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
      title: "Stage 01 · panLang Frontend & Decidable PanSafe Check",
      body: "Application logic (such as WebAuthn payload checks or message parsers) is written in CakeML's panLang. panSafeB statically verifies variable scoping, word shapes, and absence of dropped memory reads so pan_sound_strong requires zero assumption of a non-failing run.",
      badges: ["PanSafe.lean", "PanCorrect.lean", "pan_sound_strong (0 sorry)"],
      note: "Limit: PanSafe excludes globals (localisedProg) and shared memory; loops unroll to a static bound < 2^64.",
    },
    crep: {
      title: "Stage 02 · crepLang & RVSDG Region IR (gamma / theta)",
      body: "Ports CakeML's pan_to_crep pass (pc_compile_correct, compile_prog_correct) and lowers structured control flow to single-entry, single-exit RVSDG Regions via lowerPanToRegion. No program counter or register-file fetch trace is emitted.",
      badges: ["CompileProof.lean", "FragSem.lean", "ToRegion.lean", "ProcToRegion.lean"],
      note: "Limit: Lean evaluators Pan.evaluate / Crep.evaluate are tested against HOL4 vectors, not yet proved equal to imported HOL4 panSem.",
    },
    desc: {
      title: "Stage 03 · TurboSHAKE-Pinned Canonical dCBOR Descriptor",
      body: "dsig-v2's proved compileRegion lowers the Region IR to a CanonicalDescriptor (16–512 rows, 11–270 gates + two 256-row byte/nibble LUTs on the word backend). panzk-emit writes the descriptor, honest witness, port map, and digest pin; panzk-prove verifies the pin and authors zero constraints.",
      badges: ["panzk-emit --check", "panzk-prove", "pan_valid / compile_valid"],
      note: "Guarantee: panzk-emit checks decode round-trip and every theorem hypothesis with proved decision procedures.",
    },
    hybrid: {
      title: "Stage 04 · Binary VOLE + Prime WHIR + 3x128-bit MAC Link",
      body: "For WebAuthn passkeys, binary glue + 3x SHA-256 (23,296 AND rows/block) + JSON suffix automaton run in VOLE-in-the-head, while P-256 ECDSA runs in hiding WHIR with cached IR and a staggered joint opening. Both halves share 768 interface bits bound by three 128-bit masked MACs derived after the VOLE commitment closes.",
      badges: ["MacLink.lean", "ZkPasskeySound.lean", "128.06 QROM bits", "tests/hiding.rs"],
      note: "Limit: Both Cargo and lean/lake-manifest.json now pin dsig-v2 @ 3752663 (421/421 lake build green); hiding verify_zk -> Sat refinement remains open.",
    },
    hol: {
      title: "Stage 05 · Vendored HOL4 Articles & Lean OpenTheory Checker",
      body: "Upstream CakeML panSem articles and their ancestors are vendored under articles/ and verified by an OpenTheory checker proved sound in lean/PanZk/HolMeta/. The target is to replace the Lean evaluator ports directly with the checked HOL4 definitions.",
      badges: ["lean/PanZk/OpenTheory/", "lean/PanZk/HolMeta/", "articles/"],
      note: "Status: OpenTheory kernel is proved sound; bridging checkText_sound models to Pan.evaluate is an explicit open milestone.",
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

  renderProfile("after-faest");
  renderStage("pan");
})();
