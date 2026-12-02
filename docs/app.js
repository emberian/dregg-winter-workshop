(function () {
  "use strict";

  const PACKETS = [
    { idx: 1, flag: "APPEND (0x00)", offset: 0, payload: 959, txBytes: 1231, slice: "Spend header (amount + Compact1122 pk + leaf index) + JortsPoseidon2 bytes [0..886]" },
    { idx: 2, flag: "APPEND (0x00)", offset: 959, payload: 959, txBytes: 1231, slice: "JortsPoseidon2 threshold signature bytes [887..1845]" },
    { idx: 3, flag: "APPEND (0x00)", offset: 1918, payload: 959, txBytes: 1231, slice: "JortsPoseidon2 threshold signature bytes [1846..2804]" },
    { idx: 4, flag: "APPEND (0x00)", offset: 2877, payload: 959, txBytes: 1231, slice: "JortsPoseidon2 threshold signature bytes [2805..3763]" },
    { idx: 5, flag: "APPEND (0x00)", offset: 3836, payload: 959, txBytes: 1231, slice: "JortsPoseidon2 tail [3764..4327] + Compact1122 one-use sig [0..394]" },
    { idx: 6, flag: "FINAL (0x01)", offset: 4795, payload: 727, txBytes: 999, slice: "Compact1122 tail [395..1121] — receiver enforces exact assembled size == 5,522 B" },
  ];

  function renderTx(i) {
    const p = PACKETS[i];
    document.querySelectorAll(".tx-btn").forEach((b, j) => {
      b.classList.toggle("active", j === i);
    });
    document.getElementById("tx-detail").innerHTML = `
      <h3>Packet ${p.idx} of 6 · ${p.flag} · ${p.txBytes} B / 1,232 B Solana MTU</h3>
      <p style="margin:0;color:#c7d5ec;font-size:0.9rem">${p.slice}</p>
      <div class="tx-kv">
        <div><span>Byte Offset</span><strong>${p.offset} .. ${p.offset + p.payload}</strong></div>
        <div><span>Chunk Payload</span><strong>${p.payload} B (+ 3 B hdr)</strong></div>
        <div><span>Signed Tx Size</span><strong>${p.txBytes} B (headroom: ${1232 - p.txBytes} B)</strong></div>
        <div><span>Envelope Framing</span><strong>269 B (sig + 5 keys + bh + ix)</strong></div>
      </div>
    `;
  }

  const txGrid = document.getElementById("tx-grid");
  txGrid.innerHTML = PACKETS.map(
    (p, i) => `<button class="tx-btn ${i === 0 ? "active" : ""}" data-tx="${i}" type="button">
      <span>Tx #${p.idx}</span>
      <strong>${p.txBytes} B</strong>
      <small>${p.payload} B data</small>
    </button>`
  ).join("");
  txGrid.querySelectorAll(".tx-btn").forEach((btn) => {
    btn.addEventListener("click", () => renderTx(Number(btn.dataset.tx)));
  });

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
