# `dsig-v2` — Proof-Producing Kripke, Modal Fixpoint & Automata-to-PIOP Engine for Post-Quantum Consensus & Privacy

`dsig-v2` unifies four previously scattered lines of formal and cryptographic engineering—**finite Kripke / modal fixpoint arithmetization**, **compositional automata & parser certificates**, **Lean-emitted zero-Rust-constraint PIOPs (`Law #1`)**, and **128-bit QROM post-quantum signature/proof aggregation (`EIP-8141` / `EIP-8288`)**—into one zero-dependency, machine-checked Lean 4 + Rust workspace.

---

## Core Thesis: Proving Relational & Modal Structure Directly, Not Simulating a CPU

General-purpose zkVMs (such as `leanEthereum/leanVM` or `rv64im` STARK VMs) force the prover to commit to how a sequential von Neumann machine stepped (`PC`, `fp`, `ap`, `SET`, `DEREF`, `JUMP`). In `leanVM`'s own 500-`leanSPHINCS` benchmark (`2^{26.42}` committed cells), **90.7% of committed trace cells are VM instruction/memory glue**, while `KECCAK` occupies only **9.3%**.

`dsig-v2` eliminates the von Neumann middleman. Every statement—whether a post-quantum `leanSPHINCS` / `Baggy` / `leanXMSS` signature batch, an `EIP-8288` `(scheme, data_hash, vk_hash)` dependency frame, a JSON/CBOR capability policy, a modal epistemic/temporal guard, or an `ECDSA -> PQ` ownership rescue—is compiled **with a machine-checked Lean 4 soundness, completeness, and non-vacuity (`#tooth`) proof** directly into a **multi-sorted relational PIOP + cryptographic GKR coprocessor system**:

1. **Succinct Kripke & Modal $\mu$-Calculus Arithmetization (`Dsig.Kripke`)**:
   - Finite Kripke models $\mathcal{M} = (W, \{R_a\}_{a \in A}, V)$ are represented via sparse sorted-adjacency tables with committed out-degree boundaries `out_deg[w]`, avoiding dense $O(|W|^2)$ Boolean grounding:
     - **Existential / Diamond ($\Diamond_a \varphi$)**: $O(1)$ witness target $u \in W$ discharged by a single cleared-polynomial `LogUp` pull $(w, u) \in R_a$ plus `val(u, φ) = 1`.
     - **Universal / Box ($\Box_a \varphi$) without Omission**: Discharged by matching the edge-table multiplicity of $w$ against `out_deg[w]` while enforcing $\sum_{(w,u) \in R_a} (1 - \mathrm{val}(u, \varphi)) = 0$—making world omission algebraically impossible.
     - **Least Fixpoints ($\mu X.\,\Phi(X)$) & Guarded/GL Löb Induction ($\Box(\Box p \to p) \to \Box p$)**: Discharged by a witness rank $\tau : W \to \mathbb{N}$ checked via range-safe strict descent $\tau(u) < \tau(w)$ (`Before` weld) on supporting edges, paired with Gelfond–Lifschitz stratified stage ranks for negation-as-failure.
     - **Greatest Fixpoints ($\nu X.\,\Phi(X)$) & Safety Invariants**: Discharged directly as post-fixpoint closure $S \subseteq \Phi(S)$ with zero step-unrolling blowup.

2. **Compositional Automata & Parser Certificates (`Dsig.Automata`)**:
   - Proof-producing compilers from regular, visibly pushdown, tree, and $\omega$-automata directly into `LogUp + LinMem` constraints:
     - **Brzozowski Regex & Complement DFAs**: Exact Boolean algebra including complementation (`L(¬r) = Σ* \ L(r)`).
     - **Visibly Pushdown Automata (`DetVpa`, Alur–Madhusudan)**: Call/return sort-matched stack transitions lowered directly to `LinMem` multiset-balanced push/pop tuples (covering RFC 8259 JSON structure and span-redaction confinement in one pass).
     - **Bottom-Up Hedge Tree Automata (`TreeAut`)**: Canonical Det-CBOR / JSON tree runs checked node-locally (`1` horizontal transition lookup per child edge) with **both** `checkRun_sound` and `annotate_complete` mechanized.
     - **Synchronous Product ($A_1 \otimes A_2$) at Additive Width & Transducer Cascade ($A_1 \rhd A_2$) via `LogUp` Channels**: Running $A_1$ and $A_2$ over a shared committed stream costs column width $w(A_1) + w(A_2)$ rather than $|Q_1| \cdot |Q_2|$ state blowup; sequential cascades couple over a zero-materialization `LogUp` stream bus.

3. **`Law #1` Certified PIOP Emission & 128-Bit QROM Backend (`Dsig.Piop` + `crates/`)**:
   - **Zero Rust-Authored Constraints (`Law #1`)**: Rust contains no constraint-authoring AST constructors. Every polynomial gate, `LogUp` relation, `LinMem` bus, `Before` bound, and coprocessor boundary is emitted from proved Lean 4 modules into canonical descriptors and enforced by an AST CI gate.
   - **12-Round-Checkpointed `Keccak-f[1600]` GKR + Free 400-Bit `TurboSHAKE400` QROM Canopy**: Checkpoints `Keccak-f[1600]` via GKR without committing all 24 rounds to the LDE table. Using `capacity = 512` (`rate = 136` bytes), hashing two 50-byte (`400`-bit) child digests (`100 B <= 136 B`) fits in **one sponge permutation per internal Merkle node** (`0.5×` rounds with 12-round RFC 9861 `TurboSHAKE`), closing the $O(Q^3 / 2^{256})$ quantum collision gap of 256-bit `Keccak-256` at zero extra permutations.
   - **Pure-Quintic Extension + Unconditional Rate-1/2 WHIR (`Chai–Fan 2026/858`) + `< 3%` Frobenius-CRT HVZK**: Eliminates the $O(Q^2 \varepsilon_{\mathrm{RBR}})$ QROM collapse of 128-bit challenge fields without PoW grinding, proves Rate-1/2 (`|D_0| = 2N`) proximity unconditionally, and provides native honest-verifier zero knowledge (`zk-Hem v2` scalar mask line) so mempool privacy envelopes never leak to the first aggregator node.
   - **Sub-500ms `Symphony` High-Arity Commit-and-Open Tick Folding**: Folds `32..128` `EIP-8288` `DEP_VERIFY_FRAME_MODE` envelopes per `0.5 s` mempool tick with zero Keccak or Merkle gates inside the folding relation, paired with *Cut-the-Hash* `1 ms` hash-only threshold `leanSPHINCS` custody.

---

## Repository Layout

- [`GROUNDING.md`](GROUNDING.md) — Primary-source lineage map across prior formal/crypto prototypes: what is reused, what is upgraded, what flaws are retired, and concrete head-to-head targets against `leanEthereum/leanVM` and `EIP-8288`.
- `lean/` — Lean 4.35 (`0 sorry`, `0 native_decide`, `#guard_msgs`-audited `#print axioms`, `#tooth` mutant refutations) Kripke, modal fixpoint, automata-composition, and `Law #1` PIOP compiler + emitter.
- `crates/` — Zero-dependency Rust `Law #1` descriptor interpreter, 12-round-checkpointed `Keccak-GKR` prover/verifier, Rate-1/2 quintic HVZK WHIR backend, and `EIP-8288` mempool-tick aggregation & threshold `leanSPHINCS` suite.
