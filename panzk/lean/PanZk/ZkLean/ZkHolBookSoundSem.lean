import PanZk.ZkLean.SemVmBookSoundBase
import PanZk.ZkHol.Soundness
import PanZk.Zkvm.SemBookLookFree

/-!
# `PanZk.ZkLean.ZkHolBookSoundSem`: the statement's hashes, and the DAG in a run's heap

* `HolTablesWf` and `extendHolTables`: a public name table, and its extension by fresh names up to the counts the
  header claims.
* `holStatementBlocks`: the blocks hashed in forming a statement. `semAt_decTy_eq_on`, `semAt_decTm_eq_on`,
  `semAt_decL_eq_on`: when `H` is injective on the blocks in play, equal semantic hashes come from equal types, terms
  and hypothesis lists.
* `extractHolArena`, `extractHolMemo`, `extractHolDag`: the `PanZk.ZkHol.Dag` that a heap holds.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.ExecLookup
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean.SemVmBook
open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- Whole-book structural & active row-0 anchoring check for `zkHolSemBook` (`entryId = 0`). -/
theorem zkHolSemBook_anchors_ok : checkBookAnchors zkHolSemBook 0 = true :=
  PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook zkHolSemBook 0
    (by decide +kernel) (by decide +kernel)

/-- `BitVec.getLsbD_ushiftRight` with the index written `i + n`, the order the bit-packing proofs
of the zkHol regions use. -/
theorem getLsbD_ushiftRight_add {w : Nat} (x : BitVec w) (n i : Nat) :
    (x >>> n).getLsbD i = x.getLsbD (i + n) := by
  rw [BitVec.getLsbD_ushiftRight, Nat.add_comm]

/-- Monotonicity of HOL `Deriv` in its axiom list `axs`. -/
theorem deriv_mono_axs {axs₁ axs₂ : List (List Term × Term)}
    (hsub : ∀ seq ∈ axs₁, seq ∈ axs₂)
    {hs : List Term} {c : Term}
    (hd : Deriv axs₁ hs c) :
    Deriv axs₂ hs c := by
  induction hd with
  | ax hs c hmem hc hh => exact .ax hs c (hsub _ hmem) hc hh
  | refl t α w => exact .refl t α w
  | assume t w => exact .assume t w
  | eqMp h₁ h₂ l r _ _ ih₁ ih₂ => exact .eqMp h₁ h₂ l r ih₁ ih₂
  | absThm hs l r α name ty _ hf ih => exact .absThm hs l r α name ty ih hf
  | appThm h₁ h₂ f g x y a b _ _ ih₁ ih₂ => exact .appThm h₁ h₂ f g x y a b ih₁ ih₂
  | deduct h₁ h₂ t u _ _ ih₁ ih₂ => exact .deduct h₁ h₂ t u ih₁ ih₂
  | beta bty body cod arg wb wa => exact .beta bty body cod arg wb wa
  | instTy hs c σ _ ih => exact .instTy hs c σ ih
  | instTm hs c θ _ ih => exact .instTm hs c θ ih
  | weaken hs hs' c _ h1 h2 ih => exact .weaken hs hs' c ih h1 h2

/-! ### Self-Contained Finite Pigeonhole for `R_5: hol_sort` -/

private def removeOne (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: removeOne a xs

private theorem removeOne_length_of_mem {a : Nat} :
    ∀ {ys : List Nat}, a ∈ ys → (removeOne a ys).length + 1 = ys.length
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [removeOne]
    by_cases hx : x = a
    · simp [hx]
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hx
      · simp [hx, removeOne_length_of_mem hmem]

private theorem mem_removeOne_of_ne {a z : Nat} (hne : z ≠ a) :
    ∀ {ys : List Nat}, z ∈ ys → z ∈ removeOne a ys
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [removeOne]
    by_cases hx : x = a
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd hx hne
      · simp [hx, hmem]
    · rcases List.mem_cons.mp h with rfl | hmem
      · simp [hx]
      · simp [hx, mem_removeOne_of_ne hne hmem]

private theorem nodup_length_le :
    ∀ {xs ys : List Nat}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    obtain ⟨hxNotMem, hndTail⟩ := List.nodup_cons.mp hnd
    have hxIn : x ∈ ys := hsub x List.mem_cons_self
    have hTailSub : ∀ z ∈ xs, z ∈ removeOne x ys := by
      intro z hz
      have hne : z ≠ x := fun heq => hxNotMem (heq ▸ hz)
      exact mem_removeOne_of_ne hne (hsub z (List.mem_cons_of_mem _ hz))
    have hle := nodup_length_le hndTail hTailSub
    have hlen := removeOne_length_of_mem hxIn
    simp only [List.length_cons]
    omega

theorem nodup_lt_mem_all {L : List Nat} {n : Nat}
    (hnd : L.Nodup) (hlen : L.length = n) (hb : ∀ x ∈ L, x < n) :
    ∀ i < n, i ∈ L := by
  intro i hi
  by_cases hmem : i ∈ L
  · exact hmem
  · exfalso
    have hSub : ∀ x ∈ L, x ∈ removeOne i (List.range n) := by
      intro x hx
      have hne : x ≠ i := fun heq => hmem (heq ▸ hx)
      exact mem_removeOne_of_ne hne (List.mem_range.mpr (hb x hx))
    have hle := nodup_length_le hnd hSub
    have hrem := removeOne_length_of_mem (List.mem_range.mpr hi)
    rw [List.length_range] at hrem
    omega

/-! ### Public `Tables` Well-Formedness & Conservativity Extension (`extendHolTables`) -/

/-- Well-formedness of a public HOL symbol table `tb : PanZk.ZkHol.Tables`. -/
structure HolTablesWf (tb : Tables) : Prop where
  hEq : tb.names[NAME_EQ]? = some eqName
  hArrow : tb.names[NAME_ARROW]? = some arrowName
  hBool : tb.names[NAME_BOOL]? = some boolName
  hNamesNodup : tb.names.Nodup
  hStrsNodup : tb.strs.Nodup
  hNamesBound : tb.names.length < 2 ^ 32
  hStrsBound : tb.strs.length < 2 ^ 32

private def repX : Nat → String
  | 0 => ""
  | n + 1 => repX n ++ "x"

private theorem repX_length : ∀ n : Nat, (repX n).length = n
  | 0 => rfl
  | n + 1 => by
    simp only [repX, String.length_append]
    have h1 : ("x" : String).length = 1 := rfl
    rw [repX_length n, h1]

private def maxNameComps : List OTName → Nat
  | [] => 0
  | n :: ns => max n.comps.length (maxNameComps ns)

private theorem le_maxNameComps : ∀ {ns : List OTName} {n : OTName},
    n ∈ ns → n.comps.length ≤ maxNameComps ns
  | [], _, h => nomatch h
  | x :: xs, n, h => by
    simp only [maxNameComps]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxNameComps hm) (Nat.le_max_right _ _)

private def maxStrLen : List String → Nat
  | [] => 0
  | s :: ss => max s.length (maxStrLen ss)

private theorem le_maxStrLen : ∀ {ss : List String} {s : String},
    s ∈ ss → s.length ≤ maxStrLen ss
  | [], _, h => nomatch h
  | x :: xs, s, h => by
    simp only [maxStrLen]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxStrLen hm) (Nat.le_max_right _ _)

private def freshOTNames (base : Nat) : Nat → List OTName
  | 0 => []
  | c + 1 => ⟨List.replicate (base + 1) "x"⟩ :: freshOTNames (base + 1) c

private theorem freshOTNames_length (c : Nat) :
    ∀ base : Nat, (freshOTNames base c).length = c := by
  induction c with
  | zero => intro _; rfl
  | succ c ih => intro base; simp [freshOTNames, ih (base + 1)]

private theorem freshOTNames_gt (c : Nat) :
    ∀ {base : Nat} {n : OTName}, n ∈ freshOTNames base c → base < n.comps.length := by
  induction c with
  | zero => intro _ _ h; nomatch h
  | succ c ih =>
    intro base n h
    rcases List.mem_cons.mp h with rfl | hm
    · simp
    · have := ih hm; omega

private theorem freshOTNames_nodup (c : Nat) :
    ∀ base : Nat, (freshOTNames base c).Nodup := by
  induction c with
  | zero => intro _; exact List.nodup_nil
  | succ c ih =>
    intro base
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih (base + 1)⟩
    have hgt := freshOTNames_gt c hm
    simp at hgt

private def freshStrs (base : Nat) : Nat → List String
  | 0 => []
  | c + 1 => repX (base + 1) :: freshStrs (base + 1) c

private theorem freshStrs_length (c : Nat) :
    ∀ base : Nat, (freshStrs base c).length = c := by
  induction c with
  | zero => intro _; rfl
  | succ c ih => intro base; simp [freshStrs, ih (base + 1)]

private theorem freshStrs_gt (c : Nat) :
    ∀ {base : Nat} {s : String}, s ∈ freshStrs base c → base < s.length := by
  induction c with
  | zero => intro _ _ h; nomatch h
  | succ c ih =>
    intro base s h
    rcases List.mem_cons.mp h with rfl | hm
    · rw [repX_length]; omega
    · have := ih hm; omega

private theorem freshStrs_nodup (c : Nat) :
    ∀ base : Nat, (freshStrs base c).Nodup := by
  induction c with
  | zero => intro _; exact List.nodup_nil
  | succ c ih =>
    intro base
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih (base + 1)⟩
    have hgt := freshStrs_gt c hm
    rw [repX_length] at hgt
    omega

private theorem nodup_append_disjoint {α : Type} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ x ∈ xs, x ∉ ys) → (xs ++ ys).Nodup
  | [], _, _, hy, _ => hy
  | x :: xs, ys, hx, hy, hdisj => by
    obtain ⟨hxNot, hxTail⟩ := List.nodup_cons.mp hx
    refine List.nodup_cons.mpr ⟨fun hm => ?_,
      nodup_append_disjoint hxTail hy (fun z hz => hdisj z (List.mem_cons_of_mem _ hz))⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact hxNot hm
    · exact hdisj x List.mem_cons_self hm

/-- Extend `tb : Tables` conservatively with distinct fresh names/strings up to
`min reqNames (2^32)` and `min reqStrs (2^32)` so intermediate witness handles `a < 2^32`
never go out of bounds even when `mem (bundlePtr + 12)` sets high 32-bit bits above `pack32`. -/
def extendHolTables (tb : Tables) (reqNames reqStrs : Nat) : Tables :=
  let targetN := min reqNames (2 ^ 32)
  let targetS := min reqStrs (2 ^ 32)
  { names := tb.names ++ freshOTNames (maxNameComps tb.names) (targetN - tb.names.length)
  , strs  := tb.strs  ++ freshStrs (maxStrLen tb.strs) (targetS - tb.strs.length) }

theorem extendHolTables_props {tb : Tables} (hwf : HolTablesWf tb) (reqNames reqStrs : Nat) :
    let tbExt := extendHolTables tb reqNames reqStrs
    tbExt.names[NAME_EQ]? = some eqName ∧
    tbExt.names[NAME_ARROW]? = some arrowName ∧
    tbExt.names[NAME_BOOL]? = some boolName ∧
    tbExt.names.Nodup ∧
    tbExt.strs.Nodup ∧
    min reqNames (2 ^ 32) ≤ tbExt.names.length ∧
    min reqStrs (2 ^ 32) ≤ tbExt.strs.length ∧
    (∀ i < tb.names.length, nameAt tbExt i = nameAt tb i) ∧
    (∀ s < tb.strs.length, strAt tbExt s = strAt tb s) := by
  dsimp only [extendHolTables]
  have hlt0 : NAME_EQ < tb.names.length := (List.getElem?_eq_some_iff.mp hwf.hEq).1
  have hlt1 : NAME_ARROW < tb.names.length := (List.getElem?_eq_some_iff.mp hwf.hArrow).1
  have hlt2 : NAME_BOOL < tb.names.length := (List.getElem?_eq_some_iff.mp hwf.hBool).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_left hlt0]; exact hwf.hEq
  · rw [List.getElem?_append_left hlt1]; exact hwf.hArrow
  · rw [List.getElem?_append_left hlt2]; exact hwf.hBool
  · refine nodup_append_disjoint hwf.hNamesNodup (freshOTNames_nodup _ _) ?_
    intro x hx hy
    have h1 := le_maxNameComps hx
    have h2 := freshOTNames_gt _ hy
    omega
  · refine nodup_append_disjoint hwf.hStrsNodup (freshStrs_nodup _ _) ?_
    intro x hx hy
    have h1 := le_maxStrLen hx
    have h2 := freshStrs_gt _ hy
    omega
  · rw [List.length_append, freshOTNames_length]; omega
  · rw [List.length_append, freshStrs_length]; omega
  · intro i hi; simp [nameAt, List.getElem?_append_left hi]
  · intro s hs; simp [strAt, List.getElem?_append_left hs]

/-! ### Canonical Semantic AST Hashing (`holTySemHash?`, `holTmSemHash?`, `holListSemHash?`) -/

def findNameIdx? (tb : Tables) (nm : OTName) : Option Nat :=
  (List.range tb.names.length).find? (fun i => decide (tb.names[i]? = some nm))

def findStrIdx? (tb : Tables) (s : String) : Option Nat :=
  (List.range tb.strs.length).find? (fun i => decide (tb.strs[i]? = some s))

theorem findNameIdx?_spec {tb : Tables} {nm : OTName} {idx : Nat}
    (h : findNameIdx? tb nm = some idx) :
    idx < tb.names.length ∧ nameAt tb idx = nm := by
  unfold findNameIdx? at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  rw [List.mem_range] at hmem
  rw [decide_eq_true_eq] at hpred
  exact ⟨hmem, by simp [nameAt, hpred]⟩

theorem findStrIdx?_spec {tb : Tables} {s : String} {idx : Nat}
    (h : findStrIdx? tb s = some idx) :
    idx < tb.strs.length ∧ strAt tb idx = s := by
  unfold findStrIdx? at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  rw [List.mem_range] at hmem
  rw [decide_eq_true_eq] at hpred
  exact ⟨hmem, by simp [strAt, hpred]⟩

/-- Canonical `TurboShake12` semantic hash of a `PanZk.HolMeta.HolType` over `tb : Tables`,
matching `zhNodeSrc` (`R_4`, tags `0..3`) bit-for-bit. -/
def holTySemHash? (H : Sponge64) (tb : Tables) : HolType → Option Hash256
  | .mk 0 (.var s) => do
    let idx ← findStrIdx? tb s
    some (H (domHolSem, 0#64, BitVec.ofNat 64 idx, 0#64, 0#64, 0#64, 0#64, 0#64))
  | .mk 0 (.op nm .undef []) => do
    let idx ← findNameIdx? tb nm
    some (H (domHolSem, 1#64, BitVec.ofNat 64 idx, 0#64, 0#64, 0#64, 0#64, 0#64))
  | .mk 0 (.op nm .undef [a]) => do
    let idx ← findNameIdx? tb nm
    let bh ← holTySemHash? H tb a
    some (H (domHolSem, 2#64, BitVec.ofNat 64 idx, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64))
  | .mk 0 (.op nm .undef [a, b]) => do
    let idx ← findNameIdx? tb nm
    let bh ← holTySemHash? H tb a
    let ch ← holTySemHash? H tb b
    let pc := hashPair H bh ch
    some (H (domHolSem, 3#64, BitVec.ofNat 64 idx, pc.1, pc.2.1, pc.2.2.1, pc.2.2.2, 0#64))
  | _ => none

/-- Canonical `TurboShake12` semantic hash of a `PanZk.HolMeta.Term` over `tb : Tables`,
matching `zhNodeSrc` (`R_4`, tags `4..8`) bit-for-bit. -/
def holTmSemHash? (H : Sponge64) (tb : Tables) : Term → Option Hash256
  | .mk 0 (.const nm .undef ty) => do
    let idx ← findNameIdx? tb nm
    let bh ← holTySemHash? H tb ty
    some (H (domHolSem, 4#64, BitVec.ofNat 64 idx, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64))
  | .mk 0 (.fvar nm ty) => do
    let idx ← findNameIdx? tb nm
    let bh ← holTySemHash? H tb ty
    some (H (domHolSem, 5#64, BitVec.ofNat 64 idx, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64))
  | .mk 0 (.bvar i ty) =>
    if i < 2 ^ 32 then do
      let bh ← holTySemHash? H tb ty
      some (H (domHolSem, 6#64, BitVec.ofNat 64 i, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64))
    else none
  | .mk 0 (.app f x ty) => do
    let ah ← holTmSemHash? H tb f
    let bh ← holTmSemHash? H tb x
    let ch ← holTySemHash? H tb ty
    let pab := hashPair H ah bh
    let pc := hashPair H pab ch
    some (H (domHolSem, 7#64, 0#64, pc.1, pc.2.1, pc.2.2.1, pc.2.2.2, 0#64))
  | .mk 0 (.abs bty body ty) => do
    let ah ← holTySemHash? H tb bty
    let bh ← holTmSemHash? H tb body
    let ch ← holTySemHash? H tb ty
    let pab := hashPair H ah bh
    let pc := hashPair H pab ch
    some (H (domHolSem, 8#64, 0#64, pc.1, pc.2.1, pc.2.2.1, pc.2.2.2, 0#64))
  | _ => none

/-- Canonical `TurboShake12` semantic hash of a hypothesis list `List Term` over `tb : Tables`,
matching `zhNodeSrc` (`R_4`, tags `9, 10`) bit-for-bit. -/
def holListSemHash? (H : Sponge64) (tb : Tables) : List Term → Option Hash256
  | [] => some (H (domHolSem, 9#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64))
  | t :: ts => do
    let ah ← holTmSemHash? H tb t
    let bh ← holListSemHash? H tb ts
    let pab := hashPair H ah bh
    some (H (domHolSem, 10#64, 0#64, pab.1, pab.2.1, pab.2.2.1, pab.2.2.2, 0#64))

/-- Canonical 48-byte (`Digest48`) `goal_expr_hash` of a HOL sequent `(hyps, concl)` (`zhRootSrc` lines 3679-3684). -/
def holSequentHash48? (H : Sponge64) (tb : Tables) (hyps : List Term) (concl : Term) : Option Digest48 := do
  let hh ← holListSemHash? H tb hyps
  let ch ← holTmSemHash? H tb concl
  let lo := hashPair H hh ch
  let hi := H (domZoleanGoal ^^^ 1#64, lo.1, lo.2.1, lo.2.2.1, lo.2.2.2, 0#64, 0#64, 0#64)
  some { lo := lo, w4 := hi.1, w5 := hi.2.1 }

/-- Canonical 256-bit `HolTheory` Merkle leaf hash of theory axiom `idx` (`zhStepSrc` lines 3502-3504). -/
def holAxiomLeafHash? (H : Sponge64) (tb : Tables) (idx : Nat) (hyps : List Term) (concl : Term) : Option Hash256 := do
  let hh ← holListSemHash? H tb hyps
  let ch ← holTmSemHash? H tb concl
  let axSeq := hashPair H hh ch
  some (H (domHolLeaf, BitVec.ofNat 64 idx, axSeq.1, axSeq.2.1, axSeq.2.2.1, axSeq.2.2.2, 0#64, 0#64))

/-- Canonical 48-byte (`Digest48`) `HolTheoryRoot` (`zhRootSrc` lines 3632-3643). -/
def holTheoryRootHash48 (H : Sponge64) (tb : Tables) (tablesDigest : Digest48)
    (thDepth : Nat) (thMerkleRoot : Hash256) : Digest48 :=
  let nsPacked : BitVec 64 :=
    (BitVec.ofNat 64 tb.names.length &&& 0xFFFFFFFF#64) ||| ((BitVec.ofNat 64 tb.strs.length) <<< 32)
  let tf := H (domHolRoot ^^^ 2#64, nsPacked,
    tablesDigest.lo.1, tablesDigest.lo.2.1, tablesDigest.lo.2.2.1, tablesDigest.lo.2.2.2,
    tablesDigest.w4, tablesDigest.w5)
  let lo := H (domHolRoot, BitVec.ofNat 64 thDepth, nsPacked, tf.1,
    thMerkleRoot.1, thMerkleRoot.2.1, thMerkleRoot.2.2.1, thMerkleRoot.2.2.2)
  let hi := H (domHolRoot ^^^ 1#64,
    thMerkleRoot.1, thMerkleRoot.2.1, thMerkleRoot.2.2.1, thMerkleRoot.2.2.2,
    tf.2.1, tf.2.2.1, tf.2.2.2 ^^^ lo.1)
  let w5 := (hi.2.1 &&& 0xFFFFFFFFFFFFFF00#64) ||| (BitVec.ofNat 64 thDepth &&& 0xFF#64)
  { lo := lo, w4 := hi.1, w5 := w5 }



/-! ### Explicit Finite Statement-Block Collectors & Trace-Scoped Semantic Hash Injectivity -/

/-- All 8-word sponge blocks hashed when computing `holTySemHash? H tb τ`. -/
def holTySemBlocks (H : Sponge64) (tb : Tables) : HolType → List Block64
  | .mk 0 (.var s) =>
    match findStrIdx? tb s with
    | some idx => [(domHolSem, 0#64, BitVec.ofNat 64 idx, 0#64, 0#64, 0#64, 0#64, 0#64)]
    | none => []
  | .mk 0 (.op nm .undef []) =>
    match findNameIdx? tb nm with
    | some idx => [(domHolSem, 1#64, BitVec.ofNat 64 idx, 0#64, 0#64, 0#64, 0#64, 0#64)]
    | none => []
  | .mk 0 (.op nm .undef [a]) =>
    match findNameIdx? tb nm, holTySemHash? H tb a with
    | some idx, some bh =>
      (domHolSem, 2#64, BitVec.ofNat 64 idx, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64) ::
        holTySemBlocks H tb a
    | _, _ => []
  | .mk 0 (.op nm .undef [a, b]) =>
    match findNameIdx? tb nm, holTySemHash? H tb a, holTySemHash? H tb b with
    | some idx, some bh, some ch =>
      let pc := hashPair H bh ch
      (domHolSem, 3#64, BitVec.ofNat 64 idx, pc.1, pc.2.1, pc.2.2.1, pc.2.2.2, 0#64) ::
        hashPairBlock bh ch :: (holTySemBlocks H tb a ++ holTySemBlocks H tb b)
    | _, _, _ => []
  | _ => []

/-- All 8-word sponge blocks hashed when computing `holTmSemHash? H tb t`. -/
def holTmSemBlocks (H : Sponge64) (tb : Tables) : Term → List Block64
  | .mk 0 (.const nm .undef ty) =>
    match findNameIdx? tb nm, holTySemHash? H tb ty with
    | some idx, some bh =>
      (domHolSem, 4#64, BitVec.ofNat 64 idx, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64) ::
        holTySemBlocks H tb ty
    | _, _ => []
  | .mk 0 (.fvar nm ty) =>
    match findNameIdx? tb nm, holTySemHash? H tb ty with
    | some idx, some bh =>
      (domHolSem, 5#64, BitVec.ofNat 64 idx, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64) ::
        holTySemBlocks H tb ty
    | _, _ => []
  | .mk 0 (.bvar i ty) =>
    if i < 2 ^ 32 then
      match holTySemHash? H tb ty with
      | some bh =>
        (domHolSem, 6#64, BitVec.ofNat 64 i, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64) ::
          holTySemBlocks H tb ty
      | none => []
    else []
  | .mk 0 (.app f x ty) =>
    match holTmSemHash? H tb f, holTmSemHash? H tb x, holTySemHash? H tb ty with
    | some ah, some bh, some ch =>
      let pab := hashPair H ah bh
      let pc := hashPair H pab ch
      (domHolSem, 7#64, 0#64, pc.1, pc.2.1, pc.2.2.1, pc.2.2.2, 0#64) ::
        hashPairBlock pab ch :: hashPairBlock ah bh ::
        (holTmSemBlocks H tb f ++ (holTmSemBlocks H tb x ++ holTySemBlocks H tb ty))
    | _, _, _ => []
  | .mk 0 (.abs bty body ty) =>
    match holTySemHash? H tb bty, holTmSemHash? H tb body, holTySemHash? H tb ty with
    | some ah, some bh, some ch =>
      let pab := hashPair H ah bh
      let pc := hashPair H pab ch
      (domHolSem, 8#64, 0#64, pc.1, pc.2.1, pc.2.2.1, pc.2.2.2, 0#64) ::
        hashPairBlock pab ch :: hashPairBlock ah bh ::
        (holTySemBlocks H tb bty ++ (holTmSemBlocks H tb body ++ holTySemBlocks H tb ty))
    | _, _, _ => []
  | _ => []

/-- All 8-word sponge blocks hashed when computing `holListSemHash? H tb hs`. -/
def holListSemBlocks (H : Sponge64) (tb : Tables) : List Term → List Block64
  | [] => [(domHolSem, 9#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64)]
  | t :: ts =>
    match holTmSemHash? H tb t, holListSemHash? H tb ts with
    | some ah, some bh =>
      let pab := hashPair H ah bh
      (domHolSem, 10#64, 0#64, pab.1, pab.2.1, pab.2.2.1, pab.2.2.2, 0#64) ::
        hashPairBlock ah bh :: (holTmSemBlocks H tb t ++ holListSemBlocks H tb ts)
    | _, _ => []

/-- All 8-word sponge blocks hashed when computing `holSequentHash48? H tb hyps concl`. -/
def holSequentBlocks (H : Sponge64) (tb : Tables) (hyps : List Term) (concl : Term) : List Block64 :=
  match holListSemHash? H tb hyps, holTmSemHash? H tb concl with
  | some hh, some ch =>
    let lo := hashPair H hh ch
    (domZoleanGoal ^^^ 1#64, lo.1, lo.2.1, lo.2.2.1, lo.2.2.2, 0#64, 0#64, 0#64) ::
      hashPairBlock hh ch :: (holListSemBlocks H tb hyps ++ holTmSemBlocks H tb concl)
  | _, _ => []

/-- All 8-word sponge blocks hashed when computing `holAxiomLeafHash? H tb idx hyps concl`. -/
def holAxiomLeafBlocks (H : Sponge64) (tb : Tables) (idx : Nat) (hyps : List Term) (concl : Term) :
    List Block64 :=
  match holListSemHash? H tb hyps, holTmSemHash? H tb concl with
  | some hh, some ch =>
    let axSeq := hashPair H hh ch
    (domHolLeaf, BitVec.ofNat 64 idx, axSeq.1, axSeq.2.1, axSeq.2.2.1, axSeq.2.2.2, 0#64, 0#64) ::
      hashPairBlock hh ch :: (holListSemBlocks H tb hyps ++ holTmSemBlocks H tb concl)
  | _, _ => []

/-- All 8-word sponge blocks hashed across `theoryAxioms` indexed from `startIdx`. -/
def holAllAxiomsBlocks (H : Sponge64) (tb : Tables) :
    Nat → List (List Term × Term) → List Block64
  | _, [] => []
  | idx, (hs, c) :: rest =>
      holAxiomLeafBlocks H tb idx hs c ++ holAllAxiomsBlocks H tb (idx + 1) rest

theorem holAxiomLeafBlocks_sub_all (H : Sponge64) (tb : Tables) :
    ∀ (axs : List (List Term × Term)) (start offset : Nat) (hs : List Term) (c : Term),
      axs[offset]? = some (hs, c) →
      ∀ b ∈ holAxiomLeafBlocks H tb (start + offset) hs c,
        b ∈ holAllAxiomsBlocks H tb start axs
  | [], _, _, _, _, h => by simp at h
  | (hs0, c0) :: rest, start, 0, hs, c, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    intro b hb
    rw [Nat.add_zero] at hb
    exact List.mem_append_left _ hb
  | _ :: rest, start, offset + 1, hs, c, h => by
    simp only [List.getElem?_cons_succ] at h
    intro b hb
    have hEq : start + (offset + 1) = (start + 1) + offset := by omega
    rw [hEq] at hb
    exact List.mem_append_right _ (holAxiomLeafBlocks_sub_all H tb rest (start + 1) offset hs c h b hb)

/-- The 3 blocks hashed by `holTheoryRootHash48`. -/
def holTheoryRootBlocks (H : Sponge64) (tb : Tables) (tablesDigest : Digest48)
    (thDepth : Nat) (thMerkleRoot : Hash256) : List Block64 :=
  let nsPacked : BitVec 64 :=
    (BitVec.ofNat 64 tb.names.length &&& 0xFFFFFFFF#64) ||| ((BitVec.ofNat 64 tb.strs.length) <<< 32)
  let bTf : Block64 := (domHolRoot ^^^ 2#64, nsPacked,
    tablesDigest.lo.1, tablesDigest.lo.2.1, tablesDigest.lo.2.2.1, tablesDigest.lo.2.2.2,
    tablesDigest.w4, tablesDigest.w5)
  let tf := H bTf
  let bLo : Block64 := (domHolRoot, BitVec.ofNat 64 thDepth, nsPacked, tf.1,
    thMerkleRoot.1, thMerkleRoot.2.1, thMerkleRoot.2.2.1, thMerkleRoot.2.2.2)
  let lo := H bLo
  let bHi : Block64 := (domHolRoot ^^^ 1#64,
    thMerkleRoot.1, thMerkleRoot.2.1, thMerkleRoot.2.2.1, thMerkleRoot.2.2.2,
    tf.2.1, tf.2.2.1, tf.2.2.2 ^^^ lo.1)
  [bLo, bTf, bHi]

/-- Complete finite list of 8-word blocks hashed by a `zkHolSemBook` public statement
`(tb, tablesDigest, thDepth, thTree, theoryAxioms, goalHyps, goalConcl)`. -/
def holStatementBlocks {thDepth : Nat} (H : Sponge64) (tb : Tables) (tablesDigest : Digest48)
    (thTree : MerkleTree H thDepth) (theoryAxioms : List (List Term × Term))
    (goalHyps : List Term) (goalConcl : Term) : List Block64 :=
  holTheoryRootBlocks H tb tablesDigest thDepth thTree.root ++
    merkleTreeBlocks thTree ++
    holAllAxiomsBlocks H tb 0 theoryAxioms ++
    holSequentBlocks H tb goalHyps goalConcl

/-- Validity of `thTree : MerkleTree H thDepth` committing `theoryAxioms : List (List Term × Term)`. -/
def HolTheoryTreeCommits {thDepth : Nat} (H : Sponge64) (tb : Tables)
    (thTree : MerkleTree H thDepth) (theoryAxioms : List (List Term × Term)) : Prop :=
  theoryAxioms.length ≤ 2 ^ thDepth ∧
  ∀ idx < 2 ^ thDepth,
    match theoryAxioms[idx]? with
    | some (hs, c) => holAxiomLeafHash? H tb idx hs c = some (thTree.getLeaf idx)
    | none => thTree.getLeaf idx = zeroHash256

/-- The leaf hashes of `axs`, the first at index `start`. -/
def holTheoryLeaves? (H : Sponge64) (tb : Tables) : Nat → List (List Term × Term) → Option (List Hash256)
  | _, [] => some []
  | start, (hs, c) :: rest => do
    let h ← holAxiomLeafHash? H tb start hs c
    let t ← holTheoryLeaves? H tb (start + 1) rest
    some (h :: t)

theorem holTheoryLeaves?_get {H : Sponge64} {tb : Tables} :
    ∀ {axs : List (List Term × Term)} {start : Nat} {ls : List Hash256}, holTheoryLeaves? H tb start axs = some ls →
      ∀ i, match axs[i]? with
        | some (hs, c) => ∃ h, holAxiomLeafHash? H tb (start + i) hs c = some h ∧ ls[i]? = some h
        | none => ls[i]? = none
  | [], _, ls, h, i => by
    simp only [holTheoryLeaves?, Option.some.injEq] at h
    subst h; simp
  | (hs, c) :: rest, start, ls, h, i => by
    simp only [holTheoryLeaves?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨h0, e0, t, et, rfl⟩ := h
    cases i with
    | zero => exact ⟨h0, e0, rfl⟩
    | succ i =>
      have ih := holTheoryLeaves?_get et i
      simp only [List.getElem?_cons_succ]
      rw [show start + (i + 1) = start + 1 + i by omega]
      exact ih

theorem holTheoryLeaves?_isSome {H : Sponge64} {tb : Tables} :
    ∀ (axs : List (List Term × Term)) (start : Nat),
      (∀ i hs c, axs[i]? = some (hs, c) → (holAxiomLeafHash? H tb (start + i) hs c).isSome) →
      (holTheoryLeaves? H tb start axs).isSome
  | [], _, _ => rfl
  | (hs, c) :: rest, start, h => by
    obtain ⟨h0, e0⟩ := Option.isSome_iff_exists.mp (h 0 hs c rfl)
    obtain ⟨t, et⟩ := Option.isSome_iff_exists.mp (holTheoryLeaves?_isSome rest (start + 1) fun i hs' c' hi => by
      rw [show start + 1 + i = start + (i + 1) by omega]
      exact h (i + 1) hs' c' hi)
    rw [Nat.add_zero] at e0
    simp [holTheoryLeaves?, e0, et]

/-- The tree of depth `thDepth` over the axioms' leaf hashes, zero past them. There is none when the axioms do not fit
or one of them uses a name outside `tb`. -/
def buildHolTheoryTree (H : Sponge64) (tb : Tables) (thDepth : Nat) (theoryAxioms : List (List Term × Term)) :
    Option (MerkleTree H thDepth) :=
  if theoryAxioms.length ≤ 2 ^ thDepth then
    (holTheoryLeaves? H tb 0 theoryAxioms).map fun ls => merkleOfLeaves H thDepth fun i => (ls[i]?).getD zeroHash256
  else none

/-- **The built tree commits the theory.** -/
theorem buildHolTheoryTree_commits {H : Sponge64} {tb : Tables} {thDepth : Nat}
    {theoryAxioms : List (List Term × Term)} {thTree : MerkleTree H thDepth}
    (h : buildHolTheoryTree H tb thDepth theoryAxioms = some thTree) :
    HolTheoryTreeCommits H tb thTree theoryAxioms := by
  unfold buildHolTheoryTree at h
  split at h
  · next hlen =>
    obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨hlen, fun i hi => ?_⟩
    have hg := holTheoryLeaves?_get hls i
    rw [getLeaf_merkleOfLeaves H thDepth _ i hi]
    split at hg
    · obtain ⟨x, h1, h2⟩ := hg
      rw [h2]
      rw [Nat.zero_add] at h1
      exact h1
    · rw [hg]; rfl
  · cases h

/-- The tree exists when the axioms fit and each has a leaf hash. -/
theorem buildHolTheoryTree_isSome {H : Sponge64} {tb : Tables} {thDepth : Nat}
    {theoryAxioms : List (List Term × Term)} (hlen : theoryAxioms.length ≤ 2 ^ thDepth)
    (hhash : ∀ i hs c, theoryAxioms[i]? = some (hs, c) → (holAxiomLeafHash? H tb i hs c).isSome) :
    (buildHolTheoryTree H tb thDepth theoryAxioms).isSome := by
  simp only [buildHolTheoryTree, hlen, ↓reduceIte, Option.isSome_map]
  exact holTheoryLeaves?_isSome theoryAxioms 0 fun i hs c hi => by rw [Nat.zero_add]; exact hhash i hs c hi

/-- Trace-scoped per-node semantic hash invariant established by `zhNodeSrc` (`R_4`). -/
def NodeSemHashStep (H : Sponge64) (QRun : Block64 → Prop) (ar : List Node)
    (semAt : Nat → Hash256) (h : Nat) : Prop :=
  match viewAt ar h with
  | .tyvar s =>
      let blk : Block64 := (domHolSem, 0#64, BitVec.ofNat 64 s, 0#64, 0#64, 0#64, 0#64, 0#64)
      s < 2 ^ 32 ∧ QRun blk ∧ semAt h = H blk
  | .tyop0 n =>
      let blk : Block64 := (domHolSem, 1#64, BitVec.ofNat 64 n, 0#64, 0#64, 0#64, 0#64, 0#64)
      n < 2 ^ 32 ∧ QRun blk ∧ semAt h = H blk
  | .tyop1 n b =>
      let bh := semAt b
      let blk : Block64 := (domHolSem, 2#64, BitVec.ofNat 64 n, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64)
      n < 2 ^ 32 ∧ b < h ∧ QRun blk ∧ semAt h = H blk
  | .tyop2 n b c =>
      let pblk := hashPairBlock (semAt b) (semAt c)
      let pc := hashPair H (semAt b) (semAt c)
      let blk : Block64 := (domHolSem, 3#64, BitVec.ofNat 64 n, pc.1, pc.2.1, pc.2.2.1, pc.2.2.2, 0#64)
      n < 2 ^ 32 ∧ b < h ∧ c < h ∧ QRun pblk ∧ QRun blk ∧ semAt h = H blk
  | .const n b =>
      let bh := semAt b
      let blk : Block64 := (domHolSem, 4#64, BitVec.ofNat 64 n, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64)
      n < 2 ^ 32 ∧ b < h ∧ QRun blk ∧ semAt h = H blk
  | .fvar n b =>
      let bh := semAt b
      let blk : Block64 := (domHolSem, 5#64, BitVec.ofNat 64 n, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64)
      n < 2 ^ 32 ∧ b < h ∧ QRun blk ∧ semAt h = H blk
  | .bvar i b =>
      let bh := semAt b
      let blk : Block64 := (domHolSem, 6#64, BitVec.ofNat 64 i, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64)
      i < 2 ^ 32 ∧ b < h ∧ QRun blk ∧ semAt h = H blk
  | .app a b c =>
      let pblk1 := hashPairBlock (semAt a) (semAt b)
      let pab := hashPair H (semAt a) (semAt b)
      let pblk2 := hashPairBlock pab (semAt c)
      let pc := hashPair H pab (semAt c)
      let blk : Block64 := (domHolSem, 7#64, 0#64, pc.1, pc.2.1, pc.2.2.1, pc.2.2.2, 0#64)
      a < h ∧ b < h ∧ c < h ∧ QRun pblk1 ∧ QRun pblk2 ∧ QRun blk ∧ semAt h = H blk
  | .abs a b c =>
      let pblk1 := hashPairBlock (semAt a) (semAt b)
      let pab := hashPair H (semAt a) (semAt b)
      let pblk2 := hashPairBlock pab (semAt c)
      let pc := hashPair H pab (semAt c)
      let blk : Block64 := (domHolSem, 8#64, 0#64, pc.1, pc.2.1, pc.2.2.1, pc.2.2.2, 0#64)
      a < h ∧ b < h ∧ c < h ∧ QRun pblk1 ∧ QRun pblk2 ∧ QRun blk ∧ semAt h = H blk
  | .hnil =>
      let blk : Block64 := (domHolSem, 9#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64)
      QRun blk ∧ semAt h = H blk
  | .hcons a b =>
      let pblk := hashPairBlock (semAt a) (semAt b)
      let pab := hashPair H (semAt a) (semAt b)
      let blk : Block64 := (domHolSem, 10#64, 0#64, pab.1, pab.2.1, pab.2.2.1, pab.2.2.2, 0#64)
      a < h ∧ b < h ∧ QRun pblk ∧ QRun blk ∧ semAt h = H blk
  | .bad => False

theorem nat_eq_of_bv64_lt32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (heq : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact h

private def viewSemTag : View → Nat
  | .tyvar _ => 0 | .tyop0 _ => 1 | .tyop1 _ _ => 2 | .tyop2 _ _ _ => 3
  | .const _ _ => 4 | .fvar _ _ => 5 | .bvar _ _ => 6 | .app _ _ _ => 7
  | .abs _ _ _ => 8 | .hnil => 9 | .hcons _ _ => 10 | .bad => 99

private theorem nodeSemHashStep_tag_eq_on {H : Sponge64} {Q QRun : Block64 → Prop}
    (hInj : SpongeInjOn H Q) (hRun : ∀ b, QRun b → Q b)
    {ar : List Node} {semAt : Nat → Hash256} {h : Nat}
    (hStep : NodeSemHashStep H QRun ar semAt h)
    {expTag : BitVec 64} {a b c d e f : BitVec 64}
    (hExpQ : Q (domHolSem, expTag, a, b, c, d, e, f))
    (hEq : semAt h = H (domHolSem, expTag, a, b, c, d, e, f)) :
    BitVec.ofNat 64 (viewSemTag (viewAt ar h)) = expTag := by
  unfold NodeSemHashStep at hStep
  cases hv : viewAt ar h <;> rw [hv] at hStep
  case tyvar => exact (block64_eq (hInj _ _ (hRun _ hStep.2.1) hExpQ (hStep.2.2.symm.trans hEq))).2.1
  case tyop0 => exact (block64_eq (hInj _ _ (hRun _ hStep.2.1) hExpQ (hStep.2.2.symm.trans hEq))).2.1
  case tyop1 => exact (block64_eq (hInj _ _ (hRun _ hStep.2.2.1) hExpQ (hStep.2.2.2.symm.trans hEq))).2.1
  case tyop2 => exact (block64_eq (hInj _ _ (hRun _ hStep.2.2.2.2.1) hExpQ (hStep.2.2.2.2.2.symm.trans hEq))).2.1
  case const => exact (block64_eq (hInj _ _ (hRun _ hStep.2.2.1) hExpQ (hStep.2.2.2.symm.trans hEq))).2.1
  case fvar => exact (block64_eq (hInj _ _ (hRun _ hStep.2.2.1) hExpQ (hStep.2.2.2.symm.trans hEq))).2.1
  case bvar => exact (block64_eq (hInj _ _ (hRun _ hStep.2.2.1) hExpQ (hStep.2.2.2.symm.trans hEq))).2.1
  case app => exact (block64_eq (hInj _ _ (hRun _ hStep.2.2.2.2.2.1) hExpQ (hStep.2.2.2.2.2.2.symm.trans hEq))).2.1
  case abs => exact (block64_eq (hInj _ _ (hRun _ hStep.2.2.2.2.2.1) hExpQ (hStep.2.2.2.2.2.2.symm.trans hEq))).2.1
  case hnil => exact (block64_eq (hInj _ _ (hRun _ hStep.1) hExpQ (hStep.2.symm.trans hEq))).2.1
  case hcons => exact (block64_eq (hInj _ _ (hRun _ hStep.2.2.2.1) hExpQ (hStep.2.2.2.2.symm.trans hEq))).2.1
  case bad => exact False.elim hStep

/-- Trace-scoped collision-resistant `HolType` decoding theorem (`semAt_decTy_eq_on`). -/
theorem semAt_decTy_eq_on {H : Sponge64} {Q QRun : Block64 → Prop}
    (hInj : SpongeInjOn H Q) (hRun : ∀ b, QRun b → Q b)
    {tb tbExt : Tables} (hwf : HolTablesWf tb)
    (hAgreeN : ∀ i < tb.names.length, nameAt tbExt i = nameAt tb i)
    (hAgreeS : ∀ s < tb.strs.length, strAt tbExt s = strAt tb s)
    {ar : List Node} {semAt : Nat → Hash256}
    (hSem : ∀ k < ar.length, NodeSemHashStep H QRun ar semAt k) :
    ∀ (τ : HolType) {h : Nat} {sh : Hash256},
      h < ar.length →
      holTySemHash? H tb τ = some sh →
      (∀ b ∈ holTySemBlocks H tb τ, Q b) →
      semAt h = sh →
      decTy ar tbExt h = τ ∧ decTy ar tb h = τ
  | .mk (id + 1) _, _, _, _, hTy, _, _ => by simp [holTySemHash?] at hTy
  | .mk 0 (.var s), h, sh, hh, hTy, hQ, hEq => by
    simp only [holTySemHash?, Option.bind_eq_bind] at hTy
    cases hfs : findStrIdx? tb s with
    | none => simp [hfs] at hTy
    | some idx =>
      simp only [hfs, Option.bind_some, Option.some.injEq] at hTy
      subst hTy
      have hTopQ : Q (domHolSem, 0#64, BitVec.ofNat 64 idx, 0#64, 0#64, 0#64, 0#64, 0#64) :=
        hQ _ (by simp [holTySemBlocks, hfs])
      obtain ⟨hIdxLt, hStrEq⟩ := findStrIdx?_spec hfs
      have hTag := nodeSemHashStep_tag_eq_on hInj hRun (hSem h hh) hTopQ hEq
      have hStep := hSem h hh
      unfold NodeSemHashStep at hStep
      cases hv : viewAt ar h <;> rw [hv] at hStep hTag
      case tyvar sIdx =>
        obtain ⟨hs32, hqR, hsh⟩ := hStep
        obtain ⟨_, _, hw2, _, _, _, _, _⟩ := block64_eq (hInj _ _ (hRun _ hqR) hTopQ (hsh.symm.trans hEq))
        have hIdxEq := nat_eq_of_bv64_lt32 hs32 (Nat.lt_trans hIdxLt hwf.hStrsBound) hw2
        subst hIdxEq
        rw [decTy_tyvar hv, decTy_tyvar hv, hAgreeS _ hIdxLt, hStrEq]
        exact ⟨rfl, rfl⟩
      all_goals exact absurd hTag (by simp [viewSemTag])
  | .mk 0 (.op _ (.def _ _) _), _, _, _, hTy, _, _ => by simp [holTySemHash?] at hTy
  | .mk 0 (.op nm .undef []), h, sh, hh, hTy, hQ, hEq => by
    simp only [holTySemHash?, Option.bind_eq_bind] at hTy
    cases hfn : findNameIdx? tb nm with
    | none => simp [hfn] at hTy
    | some idx =>
      simp only [hfn, Option.bind_some, Option.some.injEq] at hTy
      subst hTy
      have hTopQ : Q (domHolSem, 1#64, BitVec.ofNat 64 idx, 0#64, 0#64, 0#64, 0#64, 0#64) :=
        hQ _ (by simp [holTySemBlocks, hfn])
      obtain ⟨hIdxLt, hNmEq⟩ := findNameIdx?_spec hfn
      have hTag := nodeSemHashStep_tag_eq_on hInj hRun (hSem h hh) hTopQ hEq
      have hStep := hSem h hh
      unfold NodeSemHashStep at hStep
      cases hv : viewAt ar h <;> rw [hv] at hStep hTag
      case tyop0 nIdx =>
        obtain ⟨hn32, hqR, hsh⟩ := hStep
        obtain ⟨_, _, hw2, _, _, _, _, _⟩ := block64_eq (hInj _ _ (hRun _ hqR) hTopQ (hsh.symm.trans hEq))
        have hIdxEq := nat_eq_of_bv64_lt32 hn32 (Nat.lt_trans hIdxLt hwf.hNamesBound) hw2
        subst hIdxEq
        rw [decTy_tyop0 hv, decTy_tyop0 hv, hAgreeN _ hIdxLt, hNmEq]
        exact ⟨rfl, rfl⟩
      all_goals exact absurd hTag (by simp [viewSemTag])
  | .mk 0 (.op nm .undef [a]), h, sh, hh, hTy, hQ, hEq => by
    simp only [holTySemHash?, Option.bind_eq_bind] at hTy
    cases hfn : findNameIdx? tb nm with
    | none => simp [hfn] at hTy
    | some idx =>
      cases hfa : holTySemHash? H tb a with
      | none => simp [hfn, hfa] at hTy
      | some bh =>
        simp only [hfn, hfa, Option.bind_some, Option.some.injEq] at hTy
        subst hTy
        have hTopQ : Q (domHolSem, 2#64, BitVec.ofNat 64 idx, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64) :=
          hQ _ (by simp [holTySemBlocks, hfn, hfa])
        have hSubQ : ∀ x ∈ holTySemBlocks H tb a, Q x :=
          fun x hx => hQ x (by simp [holTySemBlocks, hfn, hfa, hx])
        obtain ⟨hIdxLt, hNmEq⟩ := findNameIdx?_spec hfn
        have hTag := nodeSemHashStep_tag_eq_on hInj hRun (hSem h hh) hTopQ hEq
        have hStep := hSem h hh
        unfold NodeSemHashStep at hStep
        cases hv : viewAt ar h <;> rw [hv] at hStep hTag
        case tyop1 nIdx bIdx =>
          obtain ⟨hn32, hbLt, hqR, hsh⟩ := hStep
          obtain ⟨_, _, hw2, hw3, hw4, hw5, hw6, _⟩ := block64_eq (hInj _ _ (hRun _ hqR) hTopQ (hsh.symm.trans hEq))
          have hIdxEq := nat_eq_of_bv64_lt32 hn32 (Nat.lt_trans hIdxLt hwf.hNamesBound) hw2
          subst hIdxEq
          have hbh : semAt bIdx = bh := hash256_of_words hw3 hw4 hw5 hw6
          obtain ⟨iha1, iha2⟩ := semAt_decTy_eq_on hInj hRun hwf hAgreeN hAgreeS hSem a (Nat.lt_trans hbLt hh) hfa hSubQ hbh
          rw [decTy_tyop1 hv hbLt, decTy_tyop1 hv hbLt, hAgreeN _ hIdxLt, hNmEq, iha1, iha2]
          exact ⟨rfl, rfl⟩
        all_goals exact absurd hTag (by simp [viewSemTag])
  | .mk 0 (.op nm .undef [a, b]), h, sh, hh, hTy, hQ, hEq => by
    simp only [holTySemHash?, Option.bind_eq_bind] at hTy
    cases hfn : findNameIdx? tb nm with
    | none => simp [hfn] at hTy
    | some idx =>
      cases hfa : holTySemHash? H tb a with
      | none => simp [hfn, hfa] at hTy
      | some bh =>
        cases hfb : holTySemHash? H tb b with
        | none => simp [hfn, hfa, hfb] at hTy
        | some ch =>
          simp only [hfn, hfa, hfb, Option.bind_some, Option.some.injEq] at hTy
          subst hTy
          have hTopQ : Q (domHolSem, 3#64, BitVec.ofNat 64 idx, (hashPair H bh ch).1, (hashPair H bh ch).2.1,
              (hashPair H bh ch).2.2.1, (hashPair H bh ch).2.2.2, 0#64) :=
            hQ _ (by simp [holTySemBlocks, hfn, hfa, hfb])
          have hPairQ : Q (hashPairBlock bh ch) :=
            hQ _ (by simp [holTySemBlocks, hfn, hfa, hfb])
          have hSubA : ∀ x ∈ holTySemBlocks H tb a, Q x :=
            fun x hx => hQ x (by simp [holTySemBlocks, hfn, hfa, hfb, hx])
          have hSubB : ∀ x ∈ holTySemBlocks H tb b, Q x :=
            fun x hx => hQ x (by simp [holTySemBlocks, hfn, hfa, hfb, hx])
          obtain ⟨hIdxLt, hNmEq⟩ := findNameIdx?_spec hfn
          have hTag := nodeSemHashStep_tag_eq_on hInj hRun (hSem h hh) hTopQ hEq
          have hStep := hSem h hh
          unfold NodeSemHashStep at hStep
          cases hv : viewAt ar h <;> rw [hv] at hStep hTag
          case tyop2 nIdx bIdx cIdx =>
            obtain ⟨hn32, hbLt, hcLt, hqP, hqR, hsh⟩ := hStep
            obtain ⟨_, _, hw2, hw3, hw4, hw5, hw6, _⟩ := block64_eq (hInj _ _ (hRun _ hqR) hTopQ (hsh.symm.trans hEq))
            have hIdxEq := nat_eq_of_bv64_lt32 hn32 (Nat.lt_trans hIdxLt hwf.hNamesBound) hw2
            subst hIdxEq
            obtain ⟨hbh, hch⟩ := hInj.hashPair_inj (hRun _ hqP) hPairQ (hash256_of_words hw3 hw4 hw5 hw6)
            obtain ⟨iha1, iha2⟩ := semAt_decTy_eq_on hInj hRun hwf hAgreeN hAgreeS hSem a (Nat.lt_trans hbLt hh) hfa hSubA hbh
            obtain ⟨ihb1, ihb2⟩ := semAt_decTy_eq_on hInj hRun hwf hAgreeN hAgreeS hSem b (Nat.lt_trans hcLt hh) hfb hSubB hch
            rw [decTy_tyop2 hv hbLt hcLt, decTy_tyop2 hv hbLt hcLt, hAgreeN _ hIdxLt, hNmEq, iha1, iha2, ihb1, ihb2]
            exact ⟨rfl, rfl⟩
          all_goals exact absurd hTag (by simp [viewSemTag])
  | .mk 0 (.op _ .undef (_ :: _ :: _ :: _)), _, _, _, hTy, _, _ => by simp [holTySemHash?] at hTy

/-- Trace-scoped collision-resistant `Term` decoding theorem (`semAt_decTm_eq_on`). -/
theorem semAt_decTm_eq_on {H : Sponge64} {Q QRun : Block64 → Prop}
    (hInj : SpongeInjOn H Q) (hRun : ∀ b, QRun b → Q b)
    {tb tbExt : Tables} (hwf : HolTablesWf tb)
    (hAgreeN : ∀ i < tb.names.length, nameAt tbExt i = nameAt tb i)
    (hAgreeS : ∀ s < tb.strs.length, strAt tbExt s = strAt tb s)
    {ar : List Node} {semAt : Nat → Hash256}
    (hSem : ∀ k < ar.length, NodeSemHashStep H QRun ar semAt k) :
    ∀ (t : Term) {h : Nat} {sh : Hash256},
      h < ar.length →
      holTmSemHash? H tb t = some sh →
      (∀ b ∈ holTmSemBlocks H tb t, Q b) →
      semAt h = sh →
      decTm ar tbExt h = t ∧ decTm ar tb h = t
  | .mk (id + 1) _, _, _, _, hTm, _, _ => by simp [holTmSemHash?] at hTm
  | .mk 0 (.const _ (.def _) _), _, _, _, hTm, _, _ => by simp [holTmSemHash?] at hTm
  | .mk 0 (.const _ (.abs _ _) _), _, _, _, hTm, _, _ => by simp [holTmSemHash?] at hTm
  | .mk 0 (.const _ (.rep _ _) _), _, _, _, hTm, _, _ => by simp [holTmSemHash?] at hTm
  | .mk 0 (.const nm .undef ty), h, sh, hh, hTm, hQ, hEq => by
    simp only [holTmSemHash?, Option.bind_eq_bind] at hTm
    cases hfn : findNameIdx? tb nm with
    | none => simp [hfn] at hTm
    | some idx =>
      cases hty : holTySemHash? H tb ty with
      | none => simp [hfn, hty] at hTm
      | some bh =>
        simp only [hfn, hty, Option.bind_some, Option.some.injEq] at hTm
        subst hTm
        have hTopQ : Q (domHolSem, 4#64, BitVec.ofNat 64 idx, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64) :=
          hQ _ (by simp [holTmSemBlocks, hfn, hty])
        have hSubTy : ∀ x ∈ holTySemBlocks H tb ty, Q x :=
          fun x hx => hQ x (by simp [holTmSemBlocks, hfn, hty, hx])
        obtain ⟨hIdxLt, hNmEq⟩ := findNameIdx?_spec hfn
        have hTag := nodeSemHashStep_tag_eq_on hInj hRun (hSem h hh) hTopQ hEq
        have hStep := hSem h hh
        unfold NodeSemHashStep at hStep
        cases hv : viewAt ar h <;> rw [hv] at hStep hTag
        case const nIdx bIdx =>
          obtain ⟨hn32, hbLt, hqR, hsh⟩ := hStep
          obtain ⟨_, _, hw2, hw3, hw4, hw5, hw6, _⟩ := block64_eq (hInj _ _ (hRun _ hqR) hTopQ (hsh.symm.trans hEq))
          have hIdxEq := nat_eq_of_bv64_lt32 hn32 (Nat.lt_trans hIdxLt hwf.hNamesBound) hw2
          subst hIdxEq
          obtain ⟨hty1, hty2⟩ := semAt_decTy_eq_on hInj hRun hwf hAgreeN hAgreeS hSem ty (Nat.lt_trans hbLt hh) hty hSubTy
            (hash256_of_words hw3 hw4 hw5 hw6)
          rw [decTm_const hv, decTm_const hv, hAgreeN _ hIdxLt, hNmEq, hty1, hty2]
          exact ⟨rfl, rfl⟩
        all_goals exact absurd hTag (by simp [viewSemTag])
  | .mk 0 (.fvar nm ty), h, sh, hh, hTm, hQ, hEq => by
    simp only [holTmSemHash?, Option.bind_eq_bind] at hTm
    cases hfn : findNameIdx? tb nm with
    | none => simp [hfn] at hTm
    | some idx =>
      cases hty : holTySemHash? H tb ty with
      | none => simp [hfn, hty] at hTm
      | some bh =>
        simp only [hfn, hty, Option.bind_some, Option.some.injEq] at hTm
        subst hTm
        have hTopQ : Q (domHolSem, 5#64, BitVec.ofNat 64 idx, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64) :=
          hQ _ (by simp [holTmSemBlocks, hfn, hty])
        have hSubTy : ∀ x ∈ holTySemBlocks H tb ty, Q x :=
          fun x hx => hQ x (by simp [holTmSemBlocks, hfn, hty, hx])
        obtain ⟨hIdxLt, hNmEq⟩ := findNameIdx?_spec hfn
        have hTag := nodeSemHashStep_tag_eq_on hInj hRun (hSem h hh) hTopQ hEq
        have hStep := hSem h hh
        unfold NodeSemHashStep at hStep
        cases hv : viewAt ar h <;> rw [hv] at hStep hTag
        case fvar nIdx bIdx =>
          obtain ⟨hn32, hbLt, hqR, hsh⟩ := hStep
          obtain ⟨_, _, hw2, hw3, hw4, hw5, hw6, _⟩ := block64_eq (hInj _ _ (hRun _ hqR) hTopQ (hsh.symm.trans hEq))
          have hIdxEq := nat_eq_of_bv64_lt32 hn32 (Nat.lt_trans hIdxLt hwf.hNamesBound) hw2
          subst hIdxEq
          obtain ⟨hty1, hty2⟩ := semAt_decTy_eq_on hInj hRun hwf hAgreeN hAgreeS hSem ty (Nat.lt_trans hbLt hh) hty hSubTy
            (hash256_of_words hw3 hw4 hw5 hw6)
          rw [decTm_fvar hv, decTm_fvar hv, hAgreeN _ hIdxLt, hNmEq, hty1, hty2]
          exact ⟨rfl, rfl⟩
        all_goals exact absurd hTag (by simp [viewSemTag])
  | .mk 0 (.bvar i ty), h, sh, hh, hTm, hQ, hEq => by
    simp only [holTmSemHash?, Option.bind_eq_bind] at hTm
    split at hTm
    · next hi32 =>
      cases hty : holTySemHash? H tb ty with
      | none => simp [hty] at hTm
      | some bh =>
        simp only [hty, Option.bind_some, Option.some.injEq] at hTm
        subst hTm
        have hTopQ : Q (domHolSem, 6#64, BitVec.ofNat 64 i, bh.1, bh.2.1, bh.2.2.1, bh.2.2.2, 0#64) :=
          hQ _ (by simp [holTmSemBlocks, hi32, hty])
        have hSubTy : ∀ x ∈ holTySemBlocks H tb ty, Q x :=
          fun x hx => hQ x (by simp [holTmSemBlocks, hi32, hty, hx])
        have hTag := nodeSemHashStep_tag_eq_on hInj hRun (hSem h hh) hTopQ hEq
        have hStep := hSem h hh
        unfold NodeSemHashStep at hStep
        cases hv : viewAt ar h <;> rw [hv] at hStep hTag
        case bvar iIdx bIdx =>
          obtain ⟨hiIdx32, hbLt, hqR, hsh⟩ := hStep
          obtain ⟨_, _, hw2, hw3, hw4, hw5, hw6, _⟩ := block64_eq (hInj _ _ (hRun _ hqR) hTopQ (hsh.symm.trans hEq))
          have hIdxEq := nat_eq_of_bv64_lt32 hiIdx32 hi32 hw2
          subst hIdxEq
          obtain ⟨hty1, hty2⟩ := semAt_decTy_eq_on hInj hRun hwf hAgreeN hAgreeS hSem ty (Nat.lt_trans hbLt hh) hty hSubTy
            (hash256_of_words hw3 hw4 hw5 hw6)
          rw [decTm_bvar hv, decTm_bvar hv, hty1, hty2]
          exact ⟨rfl, rfl⟩
        all_goals exact absurd hTag (by simp [viewSemTag])
    · simp at hTm
  | .mk 0 (.app f x ty), h, sh, hh, hTm, hQ, hEq => by
    simp only [holTmSemHash?, Option.bind_eq_bind] at hTm
    cases hf : holTmSemHash? H tb f with
    | none => simp [hf] at hTm
    | some ah =>
      cases hx : holTmSemHash? H tb x with
      | none => simp [hf, hx] at hTm
      | some bh =>
        cases hty : holTySemHash? H tb ty with
        | none => simp [hf, hx, hty] at hTm
        | some ch =>
          simp only [hf, hx, hty, Option.bind_some, Option.some.injEq] at hTm
          subst hTm
          let pab := hashPair H ah bh
          let pc := hashPair H pab ch
          have hTopQ : Q (domHolSem, 7#64, 0#64, pc.1, pc.2.1, pc.2.2.1, pc.2.2.2, 0#64) :=
            hQ _ (by simp [holTmSemBlocks, hf, hx, hty, pab, pc])
          have hP2Q : Q (hashPairBlock pab ch) :=
            hQ _ (by simp [holTmSemBlocks, hf, hx, hty, pab])
          have hP1Q : Q (hashPairBlock ah bh) :=
            hQ _ (by simp [holTmSemBlocks, hf, hx, hty])
          have hSubF : ∀ z ∈ holTmSemBlocks H tb f, Q z :=
            fun z hz => hQ z (by simp [holTmSemBlocks, hf, hx, hty, hz])
          have hSubX : ∀ z ∈ holTmSemBlocks H tb x, Q z :=
            fun z hz => hQ z (by simp [holTmSemBlocks, hf, hx, hty, hz])
          have hSubT : ∀ z ∈ holTySemBlocks H tb ty, Q z :=
            fun z hz => hQ z (by simp [holTmSemBlocks, hf, hx, hty, hz])
          have hTag := nodeSemHashStep_tag_eq_on hInj hRun (hSem h hh) hTopQ hEq
          have hStep := hSem h hh
          unfold NodeSemHashStep at hStep
          cases hv : viewAt ar h <;> rw [hv] at hStep hTag
          case app aIdx bIdx cIdx =>
            obtain ⟨haLt, hbLt, hcLt, hqP1, hqP2, hqR, hsh⟩ := hStep
            obtain ⟨_, _, _, hw3, hw4, hw5, hw6, _⟩ := block64_eq (hInj _ _ (hRun _ hqR) hTopQ (hsh.symm.trans hEq))
            obtain ⟨hpab, hch⟩ := hInj.hashPair_inj (hRun _ hqP2) hP2Q (hash256_of_words hw3 hw4 hw5 hw6)
            obtain ⟨hah, hbh⟩ := hInj.hashPair_inj (hRun _ hqP1) hP1Q hpab
            obtain ⟨ihf1, ihf2⟩ := semAt_decTm_eq_on hInj hRun hwf hAgreeN hAgreeS hSem f (Nat.lt_trans haLt hh) hf hSubF hah
            obtain ⟨ihx1, ihx2⟩ := semAt_decTm_eq_on hInj hRun hwf hAgreeN hAgreeS hSem x (Nat.lt_trans hbLt hh) hx hSubX hbh
            obtain ⟨iht1, iht2⟩ := semAt_decTy_eq_on hInj hRun hwf hAgreeN hAgreeS hSem ty (Nat.lt_trans hcLt hh) hty hSubT hch
            rw [decTm_app hv haLt hbLt, decTm_app hv haLt hbLt, ihf1, ihf2, ihx1, ihx2, iht1, iht2]
            exact ⟨rfl, rfl⟩
          all_goals exact absurd hTag (by simp [viewSemTag])
  | .mk 0 (.abs bty body ty), h, sh, hh, hTm, hQ, hEq => by
    simp only [holTmSemHash?, Option.bind_eq_bind] at hTm
    cases ha : holTySemHash? H tb bty with
    | none => simp [ha] at hTm
    | some ah =>
      cases hb : holTmSemHash? H tb body with
      | none => simp [ha, hb] at hTm
      | some bh =>
        cases hty : holTySemHash? H tb ty with
        | none => simp [ha, hb, hty] at hTm
        | some ch =>
          simp only [ha, hb, hty, Option.bind_some, Option.some.injEq] at hTm
          subst hTm
          let pab := hashPair H ah bh
          let pc := hashPair H pab ch
          have hTopQ : Q (domHolSem, 8#64, 0#64, pc.1, pc.2.1, pc.2.2.1, pc.2.2.2, 0#64) :=
            hQ _ (by simp [holTmSemBlocks, ha, hb, hty, pab, pc])
          have hP2Q : Q (hashPairBlock pab ch) :=
            hQ _ (by simp [holTmSemBlocks, ha, hb, hty, pab])
          have hP1Q : Q (hashPairBlock ah bh) :=
            hQ _ (by simp [holTmSemBlocks, ha, hb, hty])
          have hSubA : ∀ z ∈ holTySemBlocks H tb bty, Q z :=
            fun z hz => hQ z (by simp [holTmSemBlocks, ha, hb, hty, hz])
          have hSubB : ∀ z ∈ holTmSemBlocks H tb body, Q z :=
            fun z hz => hQ z (by simp [holTmSemBlocks, ha, hb, hty, hz])
          have hSubT : ∀ z ∈ holTySemBlocks H tb ty, Q z :=
            fun z hz => hQ z (by simp [holTmSemBlocks, ha, hb, hty, hz])
          have hTag := nodeSemHashStep_tag_eq_on hInj hRun (hSem h hh) hTopQ hEq
          have hStep := hSem h hh
          unfold NodeSemHashStep at hStep
          cases hv : viewAt ar h <;> rw [hv] at hStep hTag
          case abs aIdx bIdx cIdx =>
            obtain ⟨haLt, hbLt, hcLt, hqP1, hqP2, hqR, hsh⟩ := hStep
            obtain ⟨_, _, _, hw3, hw4, hw5, hw6, _⟩ := block64_eq (hInj _ _ (hRun _ hqR) hTopQ (hsh.symm.trans hEq))
            obtain ⟨hpab, hch⟩ := hInj.hashPair_inj (hRun _ hqP2) hP2Q (hash256_of_words hw3 hw4 hw5 hw6)
            obtain ⟨hah, hbh⟩ := hInj.hashPair_inj (hRun _ hqP1) hP1Q hpab
            obtain ⟨iha1, iha2⟩ := semAt_decTy_eq_on hInj hRun hwf hAgreeN hAgreeS hSem bty (Nat.lt_trans haLt hh) ha hSubA hah
            obtain ⟨ihb1, ihb2⟩ := semAt_decTm_eq_on hInj hRun hwf hAgreeN hAgreeS hSem body (Nat.lt_trans hbLt hh) hb hSubB hbh
            obtain ⟨iht1, iht2⟩ := semAt_decTy_eq_on hInj hRun hwf hAgreeN hAgreeS hSem ty (Nat.lt_trans hcLt hh) hty hSubT hch
            rw [decTm_abs hv hbLt, decTm_abs hv hbLt, iha1, iha2, ihb1, ihb2, iht1, iht2]
            exact ⟨rfl, rfl⟩
          all_goals exact absurd hTag (by simp [viewSemTag])

/-- Trace-scoped collision-resistant `List Term` decoding theorem (`semAt_decL_eq_on`). -/
theorem semAt_decL_eq_on {H : Sponge64} {Q QRun : Block64 → Prop}
    (hInj : SpongeInjOn H Q) (hRun : ∀ b, QRun b → Q b)
    {tb tbExt : Tables} (hwf : HolTablesWf tb)
    (hAgreeN : ∀ i < tb.names.length, nameAt tbExt i = nameAt tb i)
    (hAgreeS : ∀ s < tb.strs.length, strAt tbExt s = strAt tb s)
    {ar : List Node} {semAt : Nat → Hash256}
    (hSem : ∀ k < ar.length, NodeSemHashStep H QRun ar semAt k) :
    ∀ (hs : List Term) {h : Nat} {sh : Hash256},
      h < ar.length →
      holListSemHash? H tb hs = some sh →
      (∀ b ∈ holListSemBlocks H tb hs, Q b) →
      semAt h = sh →
      decL ar tbExt h = hs ∧ decL ar tb h = hs
  | [], h, sh, hh, hL, hQ, hEq => by
    simp only [holListSemHash?, Option.some.injEq] at hL
    subst hL
    have hTopQ : Q (domHolSem, 9#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64) :=
      hQ _ (by simp [holListSemBlocks])
    have hTag := nodeSemHashStep_tag_eq_on hInj hRun (hSem h hh) hTopQ hEq
    cases hv : viewAt ar h <;> rw [hv] at hTag
    case hnil =>
      rw [decL_hnil hv, decL_hnil hv]; exact ⟨rfl, rfl⟩
    all_goals exact absurd hTag (by simp [viewSemTag])
  | t :: ts, h, sh, hh, hL, hQ, hEq => by
    simp only [holListSemHash?, Option.bind_eq_bind] at hL
    cases ht : holTmSemHash? H tb t with
    | none => simp [ht] at hL
    | some ah =>
      cases hts : holListSemHash? H tb ts with
      | none => simp [ht, hts] at hL
      | some bh =>
        simp only [ht, hts, Option.bind_some, Option.some.injEq] at hL
        subst hL
        let pab := hashPair H ah bh
        have hTopQ : Q (domHolSem, 10#64, 0#64, pab.1, pab.2.1, pab.2.2.1, pab.2.2.2, 0#64) :=
          hQ _ (by simp [holListSemBlocks, ht, hts, pab])
        have hPQ : Q (hashPairBlock ah bh) :=
          hQ _ (by simp [holListSemBlocks, ht, hts])
        have hSubT : ∀ z ∈ holTmSemBlocks H tb t, Q z :=
          fun z hz => hQ z (by simp [holListSemBlocks, ht, hts, hz])
        have hSubTs : ∀ z ∈ holListSemBlocks H tb ts, Q z :=
          fun z hz => hQ z (by simp [holListSemBlocks, ht, hts, hz])
        have hTag := nodeSemHashStep_tag_eq_on hInj hRun (hSem h hh) hTopQ hEq
        have hStep := hSem h hh
        unfold NodeSemHashStep at hStep
        cases hv : viewAt ar h <;> rw [hv] at hStep hTag
        case hcons aIdx bIdx =>
          obtain ⟨haLt, hbLt, hqP, hqR, hsh⟩ := hStep
          obtain ⟨_, _, _, hw3, hw4, hw5, hw6, _⟩ := block64_eq (hInj _ _ (hRun _ hqR) hTopQ (hsh.symm.trans hEq))
          obtain ⟨hah, hbh⟩ := hInj.hashPair_inj (hRun _ hqP) hPQ (hash256_of_words hw3 hw4 hw5 hw6)
          obtain ⟨iht1, iht2⟩ := semAt_decTm_eq_on hInj hRun hwf hAgreeN hAgreeS hSem t (Nat.lt_trans haLt hh) ht hSubT hah
          obtain ⟨ihts1, ihts2⟩ := semAt_decL_eq_on hInj hRun hwf hAgreeN hAgreeS hSem ts (Nat.lt_trans hbLt hh) hts hSubTs hbh
          rw [decL_hcons hv hbLt, decL_hcons hv hbLt, iht1, iht2, ihts1, ihts2]
          exact ⟨rfl, rfl⟩
        all_goals exact absurd hTag (by simp [viewSemTag])

/-- Decode a 2-word (`120`-bit) HOL `Node` from `(w0, w1)`. -/
def decodeHolNode (w0 w1 : BitVec 64) : Node :=
  { tag := UInt8.ofNat (w0 &&& 0xFF#64).toNat
  , rng := UInt16.ofNat ((w0 >>> 8) &&& 0xFFFF#64).toNat
  , a   := UInt32.ofNat (w0 >>> 32).toNat
  , b   := UInt32.ofNat (w1 &&& 0xFFFFFFFF#64).toNat
  , c   := UInt32.ofNat (w1 >>> 32).toNat }

theorem decodeHolNode_fields (w0 w1 : BitVec 64) :
    (decodeHolNode w0 w1).tag.toNat = (w0 &&& 0xFF#64).toNat ∧
    (decodeHolNode w0 w1).rng.toNat = ((w0 >>> 8) &&& 0xFFFF#64).toNat ∧
    (decodeHolNode w0 w1).a.toNat = (w0 >>> 32).toNat ∧
    (decodeHolNode w0 w1).b.toNat = (w1 &&& 0xFFFFFFFF#64).toNat ∧
    (decodeHolNode w0 w1).c.toNat = (w1 >>> 32).toNat := by
  have h8 : (w0 &&& 0xFF#64).toNat < 256 := by
    rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]; omega
  have h16 : ((w0 >>> 8) &&& 0xFFFF#64).toNat < 65536 := by
    rw [BitVec.toNat_and, show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]; omega
  have h32a : (w0 >>> 32).toNat < 4294967296 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := w0.isLt; omega
  have h32b : (w1 &&& 0xFFFFFFFF#64).toNat < 4294967296 := by
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]; omega
  have h32c : (w1 >>> 32).toNat < 4294967296 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := w1.isLt; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [decodeHolNode]; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h8]
  · dsimp only [decodeHolNode]; rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt h16]
  · dsimp only [decodeHolNode]; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h32a]
  · dsimp only [decodeHolNode]; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h32b]
  · dsimp only [decodeHolNode]; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h32c]

theorem packNodeWords_decodeHolNode {w0 w1 : BitVec 64}
    (hpad : ((w0 >>> 24) &&& 0xFF#64) = 0#64) :
    packNodeWords (decodeHolNode w0 w1) = (w0.toNat, w1.toNat) := by
  obtain ⟨ht, hr, ha, hb, hc⟩ := decodeHolNode_fields w0 w1
  have hp : ((w0 >>> 24) &&& 0xFF#64).toNat = 0 := by rw [hpad]; rfl
  rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod] at ht
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod] at hr
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod] at hp
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at ha hc
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod] at hb
  have hw0 := w0.isLt
  have hw1 := w1.isLt
  unfold packNodeWords
  rw [ht, hr, ha, hb, hc]
  ext <;> dsimp <;> omega

/-- Extract the HOL arena `ar : List Node` from `nodeCertArr` (`0 .. nA - 1`). -/
def extractHolArena (mem : Heap) (bundlePtr : BitVec 64) : List Node :=
  let nodeCertArr := (mem (bundlePtr + 2#64)).1
  let nA := ((mem (bundlePtr + 13#64)).2 &&& 0xFFFF#64).toNat
  (List.range nA).map fun i =>
    let recPtr := (mem (nodeCertArr + BitVec.ofNat 64 i)).2
    decodeHolNode (mem recPtr).1 (mem recPtr).2

/-- Extract the 256-bit semantic AST hash stored at `nodeCertArr[i] + 2`. -/
def extractHolSemAt (mem : Heap) (bundlePtr : BitVec 64) (i : Nat) : Hash256 :=
  let nodeCertArr := (mem (bundlePtr + 2#64)).1
  let recPtr := (mem (nodeCertArr + BitVec.ofNat 64 i)).2
  readHash4 mem (recPtr + 2#64)

theorem extractHolArena_length (mem : Heap) (bundlePtr : BitVec 64) :
    (extractHolArena mem bundlePtr).length = ((mem (bundlePtr + 13#64)).2 &&& 0xFFFF#64).toNat := by
  simp [extractHolArena]

theorem extractHolArena_getElem? {mem : Heap} {bundlePtr : BitVec 64} {idx : BitVec 64}
    (hLt : idx.toNat < ((mem (bundlePtr + 13#64)).2 &&& 0xFFFF#64).toNat) :
    (extractHolArena mem bundlePtr)[idx.toNat]? =
      some (let recPtr := (mem ((mem (bundlePtr + 2#64)).1 + idx)).2
            decodeHolNode (mem recPtr).1 (mem recPtr).2) := by
  unfold extractHolArena
  rw [List.getElem?_map, List.getElem?_range hLt]
  simp [bv64_ofNat_toNat]

theorem viewAt_extractHolArena {mem : Heap} {bundlePtr : BitVec 64} {idx : BitVec 64}
    (hLt : idx.toNat < ((mem (bundlePtr + 13#64)).2 &&& 0xFFFF#64).toNat) :
    let recPtr := (mem ((mem (bundlePtr + 2#64)).1 + idx)).2
    viewAt (extractHolArena mem bundlePtr) idx.toNat =
      (decodeHolNode (mem recPtr).1 (mem recPtr).2).view ∧
    rngAt (extractHolArena mem bundlePtr) idx.toNat =
      (((mem recPtr).1 >>> 8) &&& 0xFFFF#64).toNat := by
  dsimp only
  rw [viewAt, rngAt, extractHolArena_getElem? hLt]
  exact ⟨rfl, (decodeHolNode_fields _ _).2.1⟩

theorem decodeHolNode_view_isTy {w0 w1 : BitVec 64} :
    (decodeHolNode w0 w1).view.isTy = true ↔ (w0 &&& 0xFF#64).toNat < 4 := by
  obtain ⟨ht, _⟩ := decodeHolNode_fields w0 w1
  unfold Node.view View.isTy
  rw [ht]
  generalize (w0 &&& 0xFF#64).toNat = k
  rcases k with _|_|_|_|_|_|_|_|_|_|_|k <;> simp

theorem decodeHolNode_view_isTm {w0 w1 : BitVec 64} :
    (decodeHolNode w0 w1).view.isTm = true ↔
      (4 ≤ (w0 &&& 0xFF#64).toNat ∧ (w0 &&& 0xFF#64).toNat < 9) := by
  obtain ⟨ht, _⟩ := decodeHolNode_fields w0 w1
  unfold Node.view View.isTm
  rw [ht]
  generalize (w0 &&& 0xFF#64).toNat = k
  rcases k with _|_|_|_|_|_|_|_|_|_|_|k <;> simp

theorem decodeHolNode_view_isList {w0 w1 : BitVec 64} :
    (decodeHolNode w0 w1).view.isList = true ↔
      ((w0 &&& 0xFF#64) = 9#64 ∨ (w0 &&& 0xFF#64) = 10#64) := by
  obtain ⟨ht, _⟩ := decodeHolNode_fields w0 w1
  unfold Node.view View.isList
  rw [ht]
  constructor
  · intro h
    match hn : (w0 &&& 0xFF#64).toNat with
    | 9 => left; apply BitVec.eq_of_toNat_eq; exact hn
    | 10 => right; apply BitVec.eq_of_toNat_eq; exact hn
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 11 => rw [hn] at h; simp at h
  · rintro (h | h) <;> (rw [h]; rfl)

theorem decodeHolNode_view_ty {w0 w1 : BitVec 64}
    (htm : 4 ≤ (w0 &&& 0xFF#64).toNat ∧ (w0 &&& 0xFF#64).toNat < 9) :
    (decodeHolNode w0 w1).view.ty =
      (if 7 ≤ (w0 &&& 0xFF#64).toNat then (w1 >>> 32) else (w1 &&& 0xFFFFFFFF#64)).toNat := by
  obtain ⟨ht, _, _, hb, hc⟩ := decodeHolNode_fields w0 w1
  unfold Node.view View.ty
  rw [ht]
  match hn : (w0 &&& 0xFF#64).toNat with
  | 4 | 5 | 6 => simp [hb]
  | 7 | 8 => simp [hc]
  | 0 | 1 | 2 | 3 | _ + 9 => omega

/-- Canonical unused-field zeroing enforced by `zhNodeSrc` (`R_4`, lines 2800-2805). -/
def NodeCanonicalFields (n : Node) : Prop :=
  n.tag.toNat < 11 ∧
  (n.tag.toNat = 9 → n.a.toNat = 0) ∧
  ((n.tag.toNat = 0 ∨ n.tag.toNat = 1 ∨ n.tag.toNat = 9) → n.b.toNat = 0) ∧
  (¬ (n.tag.toNat = 3 ∨ n.tag.toNat = 7 ∨ n.tag.toNat = 8) → n.c.toNat = 0) ∧
  ((n.tag.toNat < 4 ∨ n.tag.toNat = 9 ∨ n.tag.toNat = 10) → n.rng.toNat = 0)

theorem nodeCanonical_unused_eq {n₁ n₂ : Node}
    (hc₁ : NodeCanonicalFields n₁) (hc₂ : NodeCanonicalFields n₂)
    (hv : n₁.view = n₂.view) :
    n₁.a = n₂.a ∧ n₁.b = n₂.b ∧ n₁.c = n₂.c := by
  obtain ⟨ht1, ha1, hb1, hcc1, _⟩ := hc₁
  obtain ⟨ht2, ha2, hb2, hcc2, _⟩ := hc₂
  unfold Node.view at hv
  have toU32 : ∀ {x y : UInt32}, x.toNat = y.toNat → x = y := fun h => UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  match m1 : n₁.tag.toNat, m2 : n₂.tag.toNat with
  | 0, 0 =>
    rw [m1, m2] at hv; simp only [View.tyvar.injEq] at hv
    exact ⟨toU32 hv, toU32 ((hb1 (Or.inl m1)).trans (hb2 (Or.inl m2)).symm),
      toU32 ((hcc1 (by omega)).trans (hcc2 (by omega)).symm)⟩
  | 1, 1 =>
    rw [m1, m2] at hv; simp only [View.tyop0.injEq] at hv
    exact ⟨toU32 hv, toU32 ((hb1 (Or.inr (Or.inl m1))).trans (hb2 (Or.inr (Or.inl m2))).symm),
      toU32 ((hcc1 (by omega)).trans (hcc2 (by omega)).symm)⟩
  | 2, 2 =>
    rw [m1, m2] at hv; simp only [View.tyop1.injEq] at hv
    exact ⟨toU32 hv.1, toU32 hv.2, toU32 ((hcc1 (by omega)).trans (hcc2 (by omega)).symm)⟩
  | 3, 3 =>
    rw [m1, m2] at hv; simp only [View.tyop2.injEq] at hv
    exact ⟨toU32 hv.1, toU32 hv.2.1, toU32 hv.2.2⟩
  | 4, 4 =>
    rw [m1, m2] at hv; simp only [View.const.injEq] at hv
    exact ⟨toU32 hv.1, toU32 hv.2, toU32 ((hcc1 (by omega)).trans (hcc2 (by omega)).symm)⟩
  | 5, 5 =>
    rw [m1, m2] at hv; simp only [View.fvar.injEq] at hv
    exact ⟨toU32 hv.1, toU32 hv.2, toU32 ((hcc1 (by omega)).trans (hcc2 (by omega)).symm)⟩
  | 6, 6 =>
    rw [m1, m2] at hv; simp only [View.bvar.injEq] at hv
    exact ⟨toU32 hv.1, toU32 hv.2, toU32 ((hcc1 (by omega)).trans (hcc2 (by omega)).symm)⟩
  | 7, 7 =>
    rw [m1, m2] at hv; simp only [View.app.injEq] at hv
    exact ⟨toU32 hv.1, toU32 hv.2.1, toU32 hv.2.2⟩
  | 8, 8 =>
    rw [m1, m2] at hv; simp only [View.abs.injEq] at hv
    exact ⟨toU32 hv.1, toU32 hv.2.1, toU32 hv.2.2⟩
  | 9, 9 =>
    exact ⟨toU32 ((ha1 m1).trans (ha2 m2).symm),
      toU32 ((hb1 (Or.inr (Or.inr m1))).trans (hb2 (Or.inr (Or.inr m2))).symm),
      toU32 ((hcc1 (by omega)).trans (hcc2 (by omega)).symm)⟩
  | 10, 10 =>
    rw [m1, m2] at hv; simp only [View.hcons.injEq] at hv
    exact ⟨toU32 hv.1, toU32 hv.2, toU32 ((hcc1 (by omega)).trans (hcc2 (by omega)).symm)⟩
  | _ + 11, _ => omega
  | _, _ + 11 => omega
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 | 0, 9 | 0, 10
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 | 1, 9 | 1, 10
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8 | 2, 9 | 2, 10
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7 | 3, 8 | 3, 9 | 3, 10
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 4, 9 | 4, 10
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7 | 5, 8 | 5, 9 | 5, 10
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7 | 6, 8 | 6, 9 | 6, 10
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 8 | 7, 9 | 7, 10
  | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 9 | 8, 10
  | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9, 4 | 9, 5 | 9, 6 | 9, 7 | 9, 8 | 9, 10
  | 10, 0 | 10, 1 | 10, 2 | 10, 3 | 10, 4 | 10, 5 | 10, 6 | 10, 7 | 10, 8 | 10, 9 =>
    rw [m1, m2] at hv; simp at hv

theorem arenaOk_rng_eq_of_view_eq {ar : List Node} {tb : Tables}
    (hA : arenaOk ar tb = true) {i j : Nat} (hi : i < ar.length) (hj : j < ar.length)
    (hci : NodeCanonicalFields ar[i]) (hcj : NodeCanonicalFields ar[j])
    (hv : ar[i].view = ar[j].view) :
    ar[i].rng = ar[j].rng := by
  have ri := arenaOk_row hA hi
  have rj := arenaOk_row hA hj
  have hvi : viewAt ar i = ar[i].view := by simp [viewAt, List.getElem?_eq_getElem hi]
  have hvj : viewAt ar j = ar[j].view := by simp [viewAt, List.getElem?_eq_getElem hj]
  have hri : rngAt ar i = ar[i].rng.toNat := by simp [rngAt, List.getElem?_eq_getElem hi]
  have hrj : rngAt ar j = ar[j].rng.toNat := by simp [rngAt, List.getElem?_eq_getElem hj]
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ar[i].rng.toNat = ar[j].rng.toNat
  have nonTmTag : ∀ (n : Node),
      (match n.view with
       | .tyvar _ | .tyop0 _ | .tyop1 _ _ | .tyop2 _ _ _ | .hnil | .hcons _ _ => True
       | _ => False) →
      (n.tag.toNat < 4 ∨ n.tag.toNat = 9 ∨ n.tag.toNat = 10) := by
    intro n hn
    unfold Node.view at hn
    match mt : n.tag.toNat with
    | 0 | 1 | 2 | 3 | 9 | 10 => omega
    | 4 | 5 | 6 | 7 | 8 | _ + 11 => rw [mt] at hn; exact False.elim hn
  rw [← hri, ← hrj]
  unfold rowOk at ri rj
  rw [hvi] at ri; rw [hvj, ← hv] at rj
  cases hView : ar[i].view <;> rw [hView] at ri rj
  case tyvar | tyop0 | tyop1 | tyop2 | hnil | hcons =>
    rw [hri, hrj, hci.2.2.2.2 (nonTmTag ar[i] (by rw [hView]; trivial)),
        hcj.2.2.2.2 (nonTmTag ar[j] (by rw [← hv, hView]; trivial))]
  case const | fvar | bvar | app | abs =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ri rj
    rw [ri.2, rj.2]
  case bad => simp at ri


-- Draft of Part B2: Environment, Memo, Step Extraction & 12-Region zkHolSemBook Soundness
section ZkHolFullSoundness

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol

/-- Encode a 64-bit `envCertArr` key matching `zhMemoSrc:3202-3204` and `zhEnvEntrySrc:2936-2940`. -/
def encodeHolEnvKey64 (isFv : Bool) (envId key32 : Nat) : BitVec 64 :=
  let hi : BitVec 64 :=
    (BitVec.ofNat 64 envId &&& 0x3FFFFFFF#64) |||
      (0x40000000#64 ||| (if isFv then 0x80000000#64 else 0#64))
  (BitVec.ofNat 64 key32 &&& 0xFFFFFFFF#64) ||| (hi <<< 32)

structure RawEnvEntry where
  isFv  : Bool
  envId : Nat
  key32 : Nat
  val   : Nat
  deriving DecidableEq, Repr

def decodeRawEnvEntry (key64 val : BitVec 64) : RawEnvEntry :=
  let key32 := (key64 &&& 0xFFFFFFFF#64).toNat
  let hi32  := (key64 >>> 32).toNat
  { isFv  := decide ((hi32 >>> 31) ≠ 0)
  , envId := (hi32 &&& 0x3FFFFFFF)
  , key32 := key32
  , val   := val.toNat }

def extractRawEnvEntries (mem : Heap) (bundlePtr : BitVec 64) : List RawEnvEntry :=
  let envCertArr := (mem (bundlePtr + 3#64)).2
  let nEnvAll := ((mem (bundlePtr + 13#64)).2 >>> 48).toNat
  (List.range (nEnvAll - 2)).map fun k =>
    let recPtr := (mem (envCertArr + BitVec.ofNat 64 (k + 1))).2
    decodeRawEnvEntry (mem recPtr).1 (mem recPtr).2

def extractHolTyEnvs (mem : Heap) (bundlePtr : BitVec 64) : List (List (Nat × Nat)) :=
  let entries := extractRawEnvEntries mem bundlePtr
  let numTy := entries.foldl (fun m e => if !e.isFv then max m (e.envId + 1) else m) 0
  (List.range numTy).map fun eid =>
    (entries.filter (fun e => !e.isFv && e.envId == eid)).map (fun e => (e.key32, e.val))

def extractHolFvEnvs (mem : Heap) (bundlePtr : BitVec 64) : List (List (Nat × Nat)) :=
  let entries := extractRawEnvEntries mem bundlePtr
  let numFv := entries.foldl (fun m e => if e.isFv then max m (e.envId + 1) else m) 0
  (List.range numFv).map fun eid =>
    (entries.filter (fun e => e.isFv && e.envId == eid)).map (fun e => (e.key32, e.val))

def normalizeMemoEnv (kind : Nat) (rawEnv : BitVec 64) : Nat :=
  if kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 10 then
    (rawEnv &&& 0x3FFFFFFF#64).toNat
  else
    rawEnv.toNat

def decodeHolMRow (mw0 mw1 mw2 m2_m3 : BitVec 64) : MRow :=
  let kind := (mw0 &&& 0xFFFFFFFF#64).toNat
  { kind := kind
  , src  := (mw1 &&& 0xFFFFFFFF#64).toNat
  , env  := normalizeMemoEnv kind (mw1 >>> 32)
  , cut  := (mw0 >>> 32).toNat
  , dst  := (mw2 &&& 0xFFFFFFFF#64).toNat
  , m1   := (mw2 >>> 32).toNat
  , m2   := (m2_m3 &&& 0xFFFFFFFF#64).toNat
  , m3   := (m2_m3 >>> 32).toNat }

def extractHolMemo (mem : Heap) (bundlePtr : BitVec 64) : List MRow :=
  let nM := (((mem (bundlePtr + 13#64)).2 >>> 16) &&& 0xFFFF#64).toNat
  let memoArr := (mem (mem (bundlePtr + 14#64)).1).2
  (List.range nM).map fun j =>
    let itemPtr := (mem (memoArr + BitVec.ofNat 64 j)).2
    let (_, mw0, mw1, mw2) := readHash4 mem itemPtr
    let (m2_m3, _, _, _) := readHash4 mem (itemPtr + 2#64)
    decodeHolMRow mw0 mw1 mw2 m2_m3

def extractHolWitness (mem : Heap) (bundlePtr : BitVec 64) (tbExt : Tables) : Witness :=
  { ar     := extractHolArena mem bundlePtr
  , tb     := tbExt
  , memo   := extractHolMemo mem bundlePtr
  , tyEnvs := extractHolTyEnvs mem bundlePtr
  , fvEnvs := extractHolFvEnvs mem bundlePtr }

def isHolAxiomStepAt (mem : Heap) (bundlePtr : BitVec 64) (k : Nat) : Bool :=
  let stepArr := (mem ((mem (bundlePtr + 14#64)).1 + 1#64)).1
  let itemPtr := (mem (stepArr + BitVec.ofNat 64 k)).2
  let (_, rule_aux, _, _) := readHash4 mem itemPtr
  (rule_aux &&& 0xFFFFFFFF#64) == 10#64

def holAxiomStepIndices (mem : Heap) (bundlePtr : BitVec 64) (upto : Nat) : List Nat :=
  (List.range upto).filter (isHolAxiomStepAt mem bundlePtr)

def holAxiomPairAt (mem : Heap) (bundlePtr : BitVec 64) (k : Nat) : Nat × Nat :=
  let stepArr := (mem ((mem (bundlePtr + 14#64)).1 + 1#64)).1
  let memoCertArr := (mem (bundlePtr + 2#64)).2
  let itemPtr := (mem (stepArr + BitVec.ofNat 64 k)).2
  let (_, _, _, hyps_concl) := readHash4 mem itemPtr
  let (o1_o2, _, _, _) := readHash4 mem (itemPtr + 2#64)
  let o1 := o1_o2 &&& 0xFFFFFFFF#64
  let o1Rec := (mem (memoCertArr + o1)).2
  let (_, o1Mw1, _, _) := readHash4 mem o1Rec
  ((o1Mw1 &&& 0xFFFFFFFF#64).toNat, (hyps_concl >>> 32).toNat)

def decodeHolStep (mem : Heap) (bundlePtr : BitVec 64) (k : Nat)
    (rule_aux p0_p1 hyps_concl o1_o2 o3_o4 : BitVec 64) : Step :=
  let rule := (rule_aux &&& 0xFFFFFFFF#64).toNat
  let rawAux := rule_aux >>> 32
  let aux :=
    if rule = 10 then (holAxiomStepIndices mem bundlePtr k).length
    else if rule = 8 ∨ rule = 9 then (rawAux &&& 0x3FFFFFFF#64).toNat
    else rawAux.toNat
  { rule  := rule
  , p0    := (p0_p1 &&& 0xFFFFFFFF#64).toNat
  , p1    := (p0_p1 >>> 32).toNat
  , aux   := aux
  , hyps  := (hyps_concl &&& 0xFFFFFFFF#64).toNat
  , concl := (hyps_concl >>> 32).toNat
  , o1    := (o1_o2 &&& 0xFFFFFFFF#64).toNat
  , o2    := (o1_o2 >>> 32).toNat
  , o3    := (o3_o4 &&& 0xFFFFFFFF#64).toNat
  , o4    := (o3_o4 >>> 32).toNat }

def extractHolDag (mem : Heap) (bundlePtr : BitVec 64) (tbExt : Tables) : Dag :=
  let nS := (((mem (bundlePtr + 13#64)).2 >>> 32) &&& 0xFFFF#64).toNat
  let stepArr := (mem ((mem (bundlePtr + 14#64)).1 + 1#64)).1
  { w     := extractHolWitness mem bundlePtr tbExt
  , axs   := (holAxiomStepIndices mem bundlePtr nS).map (holAxiomPairAt mem bundlePtr)
  , steps := (List.range nS).map fun k =>
      let itemPtr := (mem (stepArr + BitVec.ofNat 64 k)).2
      let (_, rule_aux, p0_p1, hyps_concl) := readHash4 mem itemPtr
      let (o1_o2, o3_o4, _, _) := readHash4 mem (itemPtr + 2#64)
      decodeHolStep mem bundlePtr k rule_aux p0_p1 hyps_concl o1_o2 o3_o4 }

end ZkHolFullSoundness

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zkHolSemBook_anchors_ok
  PanZk.ZkLean.SemVmBookSound.deriv_mono_axs
  PanZk.ZkLean.SemVmBookSound.nodup_lt_mem_all
  PanZk.ZkLean.SemVmBookSound.extendHolTables_props
  PanZk.ZkLean.SemVmBookSound.semAt_decTy_eq_on
  PanZk.ZkLean.SemVmBookSound.semAt_decTm_eq_on
  PanZk.ZkLean.SemVmBookSound.semAt_decL_eq_on
