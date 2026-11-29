# Theorem chain for panzk

The audit of whether panzk's theorems compose into "a Pancake program proved in ZK ran under
upstream HOL4 semantics" is in dsig-v2, `notes/theorem-chain.md`, section "Claim 1"
(https://github.com/emberian/dsig-v2/blob/main/notes/theorem-chain.md). It lists every link with
its statement copied from the source and its status. In short (2026-11-29):

- Every Lean link that exists is proved with axioms {propext, Classical.choice, Quot.sound} and
  has teeth.
- No HOL4 `panSem` article is imported, and no port equation relates the models of
  `checkText_sound` (`lean/PanZk/HolMeta/EndToEnd.lean`) to `Pan.evaluate`
  (`lean/PanZk/Pancake/Pan.lean`). The two theorems share no constant.
- `pan_sound` and `emitted_pan_sound` take `Pan.evaluate … = .ok` and `res ≠ some .Error` as
  hypotheses, so they do not say that the program ran. `emitted_sound` (crepLang) does.
- `binary_compile_sound` covers the crepLang fragment on the GF(2) path. Nothing connects it to
  `compile_prog_correct`.
- No theorem says an accepting verifier implies `Sat` on either back end: dsig-piop/WHIR, or
  spine/BinPcs.
