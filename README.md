# `dsig-v2` — Proof-Producing Relational, Modal & Hypergraph-to-PIOP Engine

`dsig-v2` unifies formal logic/automata compilation, open-hypergraph reverse-adjoint sumchecks, post-quantum hash/binary-tower commitments, and verifiable dark coordination into a zero-external-dependency Lean `4.36.0` + Rust workspace (`MIT OR Apache-2.0`).

---

## Core Architecture: Proving Relational, Modal & Hypergraph Structure Directly

General-purpose von Neumann zkVMs force the prover to commit to sequential instruction fetch, decode, and register/jump routing (`PC`, `fp`, `JUMP`, `DEREF`). `dsig-v2` compiles domain structure directly—with machine-checked Lean `4.36.0` soundness, completeness, and `#tooth` mutation-refutation proofs—into multi-sorted polynomial IOPs and specialized algebraic coprocessors serialized as deterministic RFC 8949 §4.2 `dCBOR` (`.dsig.cbor`) descriptors:

1. **Succinct Kripke, Modal $\mu$-Calculus, Parity Games & Coalition ATL (`Dsig.Kripke`)**:
   - Sparse indexed-adjacency Kripke frames $\mathcal{M} = (W, \{R_a\}_{a \in A}, V)$ anchored to caller-supplied wide commitments:
     - **Existential ($\Diamond_a \varphi$)**: $O(1)$ witness target discharged via a single cleared-polynomial `LogUp` pull.
     - **Universal ($\Box_a \varphi$) without Omission**: Strict target-order non-omission matched against committed `out_deg[w]`, blocking both omitted-world and duplicate-neighbor-pull forgeries.
     - **Fixpoints, Jurdziński Parity Progress & 2-Player ATL**: Least fixpoints ($\mu X.\,\Phi(X)$) via range-safe `Before` rank descent $\tau(u) < \tau(w)$, greatest fixpoints ($\nu X.\,\Phi(X)$) via post-fixpoint closure $S \subseteq \Phi(S)$, alternating parity games via single-word mixed-radix Jurdziński small progress measures (`O(|V| ⌈d/2⌉)`), and coalition strategy certificates $\langle\!\langle A \rangle\!\rangle \mu X.\,\Phi(X)$ + tropical Bellman–Ford dual potentials.

2. **Compositional Automata, `dCBOR` Tree Automata & Stratified Datalog (`Dsig.Automata`, `Dsig.Datalog`)**:
   - **Regular, NFA-Subset & Fresh-Register Automata**: Brzozowski complement DFAs, NFA upper-closed subset absence witnesses (avoiding $2^{|Q|}$ subset blowup), and fresh-register automata on `Shape B` multiplicity-carrying `LogUp` buses.
   - **Call-Epoch `DetVpa` & `dCBOR` Hedge `TreeAut`**: Alur–Madhusudan visibly pushdown stacks on `LinMem` with Blum `call_epoch` frame tags (blocking sibling-subtree stack swaps) and bottom-up deterministic CBOR tree automata (`checkRun_sound` + `annotate_complete`).
   - **Checked SCC Stratification & CALM Exact-Count Closure**: Verified Tarjan/SCC topological stratification and sorted-gap negative guards.

3. **Open Hypergraphs, `Optic` Reverse-Adjoints & `Law #1` Dual-Characteristic Rust Engine (`crates/`)**:
   - **`dsig-field` & `dsig-whir`**: Riesel prime $p_{61} = 2^{61} - 2^{54} + 1$, irreducible quintic extension `Ext5` ($X^5 - X - 5$, $|E| \approx 2^{304.94}$), 4-way SIMD `TurboSHAKE256` (400-bit / 336-bit QROM Merkle digests with Steiner-deduplicated Octopus multiproofs), `[DKT26]` linear-$n$ Johnson + non-uniform fold schedules (`~281–310 KiB` at $n = 20$), and Frobenius-CRT PCS masking.
   - **`dsig-piop`**: Zero-Rust-constraint (`Law #1` AST-gated) `.dsig.cbor` relational interpreter with `Libra` sumcheck HVZK, `Shape B` `LogUp`, `LinMem`, and `Before` buses.
   - **`dsig-binfield` & `dsig-keccak-gkr`**: Hardware `PCLMULQDQ`/`PMULL` `GF(2^64)` and recursive Wiedemann binary tower `GF(2) -> ... -> GF(2^256)` + `GF(2^320)` extension, 1-bit-per-bit Lin–Chung–Han additive-subspace BaseFold (`BinPcs`), and batched `Keccak-f[1600]` GKR.
   - **`dsig-hypergraph`**: Flat CSR open hypergraphs, functorial `Optic` reverse-mode cotangent sumcheck (`0` committed intermediate wires on linear layers; $2d$ rank-1 state on bilinear updates), and tensorized `Shout` one-hot lookups.
   - **`dsig-twist`**: the Twist read/write memory argument over bit columns and `GF(2^320)` challenges (one read and one write per cycle, `K` cells, `d` address digits), reduced to claims on one bit commitment; construction, measurements and open items in [`notes/twist.md`](notes/twist.md).
   - **`dsig-agg` & `dsig-dark-coord`**: Byte-exact `leanSPHINCS` verifier/signer, prefix-confined 2-of-3 bitsliced MPC threshold signing (`open_prefix`), succinct batch verification, and `< 500 KiB` WHIR-backed dark batch clearing (`dark_fba`) & convex dual-decomposition dispatch (`dark_dispatch`).

---

## Repository Layout

- [`GROUNDING.md`](GROUNDING.md) — Primary-source lineage map, soundness invariants, and architectural tradeoffs.
- `lean/` — Zero-Mathlib Lean `4.36.0` (`0 sorry`, `0 native_decide`) formalization and `lake exe dsig-emit` `.dsig.cbor` emitter.
- `crates/` — 10-crate Rust workspace (`dsig-field`, `dsig-binfield`, `dsig-whir`, `dsig-piop`, `dsig-keccak-gkr`, `dsig-hypergraph`, `dsig-lattice-pcs`, `dsig-ring-switch`, `dsig-agg`, `dsig-dark-coord`).
