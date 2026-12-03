(function () {
  "use strict";

  const PACKETS = [
    { idx: 1, label: "Ev80 1-TX", flag: "SpendAtomic1Tx (op 1)", offset: 0, payload: 877, txBytes: 1081, slice: "Everyday80-1TX atomic spend: 1 B op + 8 B amount + 868 B JortsKeccak256 sig. Verifies via sol_keccak256, burns BeltLatch leaf, and transfers SOL in 84,957 CU live on Solana Devnet (1,113 B with distinct relayer)." },
    { idx: 2, label: "Std128 #1", flag: "Chunk 1/5 (op 3)", offset: 0, payload: 960, txBytes: 1167, slice: "Standard128 Dual-Auth: 8 B amount + 64 B Guard pk + JortsKeccak256-Std128 bytes 0–887." },
    { idx: 3, label: "Std128 #2", flag: "Chunk 2/5 (op 3)", offset: 960, payload: 960, txBytes: 1167, slice: "Standard128 Dual-Auth: JortsKeccak256-Std128 bytes 888–1,847." },
    { idx: 4, label: "Std128 #3", flag: "Chunk 3/5 (op 3)", offset: 1920, payload: 960, txBytes: 1167, slice: "Standard128 Dual-Auth: JortsKeccak256-Std128 bytes 1,848–2,407 + WOTS+C-Guard bytes 0–399." },
    { idx: 5, label: "Std128 #4", flag: "Chunk 4/5 (op 3)", offset: 2880, payload: 960, txBytes: 1167, slice: "Standard128 Dual-Auth: WOTS+C-Guard bytes 400–1,359." },
    { idx: 6, label: "Std128 #5", flag: "Chunk 5/5 + Settle", offset: 3840, payload: 724, txBytes: 931, slice: "Standard128 Dual-Auth: WOTS+C-Guard bytes 1,360–2,083 freezes stage at 4,564 B; VerifyAndSettleStd128 (270 B tx, 164k CU) verifies both signatures, pays SOL, and refunds full staging rent." },
  ];

  function renderTx(i) {
    const p = PACKETS[i];
    document.querySelectorAll(".tx-btn").forEach((b, j) => {
      b.classList.toggle("active", j === i);
    });
    document.getElementById("tx-detail").innerHTML = `
      <h3>${p.label} · ${p.flag} · ${p.txBytes} B / 1,232 B Solana MTU</h3>
      <p style="margin:0;color:#c7d5ec;font-size:0.9rem">${p.slice}</p>
      <div class="tx-kv">
        <div><span>Byte Offset</span><strong>${p.offset}–${p.offset + p.payload - 1}</strong></div>
        <div><span>Instruction Data</span><strong>${p.payload} B</strong></div>
        <div><span>Signed Tx Size</span><strong>${p.txBytes} B (headroom: ${1232 - p.txBytes} B)</strong></div>
        <div><span>CU Budget</span><strong>Default 200k CU (0 overrides)</strong></div>
      </div>
    `;
  }

  const txGrid = document.getElementById("tx-grid");
  txGrid.innerHTML = PACKETS.map(
    (p, i) => `<button class="tx-btn ${i === 0 ? "active" : ""}" data-tx="${i}" type="button">
      <span>${p.label}</span>
      <strong>${p.txBytes} B</strong>
      <small>${p.payload} B data</small>
    </button>`
  ).join("");
  txGrid.querySelectorAll(".tx-btn").forEach((btn) => {
    btn.addEventListener("click", () => renderTx(Number(btn.dataset.tx)));
  });

  // Optional read-only live Solana Devnet PQVAULT2 inspector (Mainnet-Beta hard-blocked).
  const DEVNET_RPC = "https://api.devnet.solana.com";
  const DEVNET_VAULT = "Aedd8NTk19mZTtcdC1rH558fa8ym5h9VoP72rgi8MYj7";
  const DEVNET_PROGRAM = "9heTwnYuQgmCTGm8oaEavYUBZRMtVqRvYPefrerJkThn";
  const devnetBtn = document.getElementById("btn-qsag-devnet-fetch");
  const devnetStatus = document.getElementById("qsag-devnet-status");
  if (devnetBtn && devnetStatus) {
    devnetBtn.addEventListener("click", async () => {
      devnetStatus.textContent = "Querying Solana Devnet (api.devnet.solana.com)...";
      devnetStatus.style.color = "var(--muted)";
      try {
        const rpc = async (method, params) => {
          const res = await fetch(DEVNET_RPC, {
            method: "POST",
            headers: { "Content-Type": "application/json" },
            body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
          });
          if (!res.ok) throw new Error(`HTTP ${res.status}`);
          const body = await res.json();
          if (body.error) throw new Error(body.error.message || JSON.stringify(body.error));
          return body.result;
        };
        const [genesis, slot, info] = await Promise.all([
          rpc("getGenesisHash", []),
          rpc("getSlot", [{ commitment: "confirmed" }]),
          rpc("getAccountInfo", [DEVNET_VAULT, { encoding: "base64", commitment: "confirmed" }]),
        ]);
        if (genesis === "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d") {
          throw new Error("Mainnet-Beta genesis hash blocked");
        }
        const val = info && info.value;
        if (!val || !val.data || !val.data[0]) {
          throw new Error("Vault account not found on Devnet");
        }
        const bin = atob(val.data[0]);
        const raw = Uint8Array.from(bin, (c) => c.charCodeAt(0));
        const magic = String.fromCharCode(...raw.slice(0, 8));
        const profile = raw[8];
        const profileName = profile === 1 ? "Ev80-1TX" : profile === 2 ? "Std128" : profile === 4 ? "Cat1-1TX" : `id=${profile}`;
        const latchLen = raw[105] | (raw[106] << 8);
        const latchMagic = String.fromCharCode(...raw.slice(107, 115));
        const nextEpoch = Number(new DataView(raw.buffer, raw.byteOffset + 115, 8).getBigUint64(0, false));
        const sol = (val.lamports / 1e9).toFixed(6);
        devnetStatus.style.color = "var(--ok)";
        devnetStatus.textContent =
          `LIVE DEVNET OK (slot ${Number(slot).toLocaleString("en-US")}) · owner=${val.owner === DEVNET_PROGRAM ? "qsag-solana-sbf ✓" : val.owner} · magic=${magic} · profile=${profileName} · latch=${latchMagic}(${latchLen}B) · next_leaf=${nextEpoch} (${1024 - nextEpoch} left) · balance=${sol} SOL`;
      } catch (err) {
        devnetStatus.style.color = "var(--rose)";
        devnetStatus.textContent = `Devnet RPC query failed (${err.message}). Static verified snapshot remains visible above.`;
      }
    });
  }

  const BENCH_TABLES = {
    beam: `<table>
      <thead><tr><th>Workload</th><th>Hardware</th><th>Measured Latency</th><th>Serialized Wire Size</th></tr></thead>
      <tbody>
        <tr><td><strong>Ethereum Beam 4 × 32 Jorts (128 signers)</strong></td><td>i9-12900 (24t) · TurboShake400</td><td><strong>4.02 ms</strong> all workers · 16.93 ms 1-core</td><td>2,072,874 B (0.15× ML-DSA-44)</td></tr>
        <tr><td><strong>Ethereum Beam 16 Jorts + 2 Corduroy</strong></td><td>i9-12900 (24t) · TurboShake400</td><td><strong>3.57 ms</strong> all workers · 9.12 ms 1-core</td><td>978,020 B (0.04× ML-DSA-44)</td></tr>
        <tr><td><strong>3-of-4 BFT Shamir Jorts signing</strong></td><td>i9-12900 (2.44 ms Zen 5)</td><td><strong>0.87 ms</strong></td><td>4,172 B</td></tr>
        <tr><td><strong>2-of-3 Prepared Jorts signing</strong></td><td>Zen 5 / simulated WAN</td><td><strong>1.0 ms</strong> mem · 81 ms WAN</td><td>4,328 B</td></tr>
        <tr><td><strong>OtMesh Blinded MAC (active Beaver)</strong></td><td>3-party pooled sacrifice</td><td><strong>31 µs</strong> online · 4.04 ms offline refill</td><td>&lt; 2^-255 per triple</td></tr>
        <tr><td><strong>Compact1122 verify 1,200 votes</strong></td><td>8 threads (1.23 s 1-core)</td><td><strong>158–187 ms</strong></td><td>1,122 B / vote</td></tr>
      </tbody>
    </table>`,
    ivc: `<table>
      <thead><tr><th>QSAGIVC2 Batch (TurboShakeJohnson400)</th><th>Leaf Budget</th><th>Proof Size</th><th>Notes</th></tr></thead>
      <tbody>
        <tr><td><strong>2 one-signer Jorts shards</strong></td><td>79,432 rows / leaf</td><td><strong>350,127 B</strong></td><td>42 B public roster / shard · 1 WHIR opening</td></tr>
        <tr><td><strong>16 one-signer Jorts shards</strong></td><td>79,432 rows / leaf</td><td><strong>477,147 B</strong></td><td>Zero extra R1CS rows for aggregation</td></tr>
        <tr><td><strong>64 one-signer Jorts shards</strong></td><td>79,432 rows / leaf</td><td><strong>585,707 B</strong></td><td>Deduplicates overlapping signer bitmaps</td></tr>
        <tr><td><strong>256 one-signer Jorts shards</strong></td><td>79,432 rows / leaf</td><td><strong>761,549 B</strong></td><td>Format ceiling: 131,072 (shard, signer) leaves</td></tr>
      </tbody>
    </table>`,
    vulkan: `<table>
      <thead><tr><th>Vulkan GPU Workload</th><th>Device &amp; Driver</th><th>CPU vs GPU</th><th>Speedup / Parity</th></tr></thead>
      <tbody>
        <tr><td><strong>Fused VRAM L=1, n=2^21 HemGl24</strong></td><td>RX 6750 XT · Mesa RADV Wave32</td><td>54.36 ms unfused → <strong>43.27 ms</strong> fused</td><td><strong>1.26×</strong> (16 MiB PCIe RT removed)</td></tr>
        <tr><td><strong>Fused VRAM L=5, n=2^19 ZkExtension</strong></td><td>RX 6750 XT · Mesa RADV Wave32</td><td>30.10 ms unfused → <strong>23.43 ms</strong> fused</td><td><strong>1.29×</strong> (20 MiB PCIe RT removed)</td></tr>
        <tr><td><strong>HemQuintic128 1-signer Poseidon2Gl24</strong></td><td>RX 6750 XT vs i9-12900</td><td>758.98 ms → <strong>317.20 ms</strong></td><td><strong>2.39×</strong> · bit-exact · 0 CPU fallbacks</td></tr>
        <tr><td><strong>Poseidon2-12 Merkle (2^20 leaves)</strong></td><td>RX 6750 XT vs i9-12900</td><td>2,940.28 ms → <strong>39.29 ms</strong></td><td><strong>74.8×</strong> (53.2× perm · 3.4× NTT)</td></tr>
        <tr><td><strong>Portable Public HemQuintic128 (1 &amp; 8 sig)</strong></td><td>Apple M2 Max · MoltenVK (sg=32)</td><td>TurboShake400 &amp; Poseidon2Gl24</td><td><strong>100% bit-exact</strong> GPU == CPU</td></tr>
      </tbody>
    </table>`,
  };

  function renderBench(key) {
    document.getElementById("bench-table-wrap").innerHTML = BENCH_TABLES[key];
  }

  document.querySelectorAll(".chip[data-bench]").forEach((btn) => {
    btn.addEventListener("click", () => {
      document.querySelectorAll(".chip[data-bench]").forEach((b) => {
        b.classList.remove("active");
        b.setAttribute("aria-selected", "false");
      });
      btn.classList.add("active");
      btn.setAttribute("aria-selected", "true");
      renderBench(btn.dataset.bench);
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

  renderTx(0);
  renderBench("beam");
})();
