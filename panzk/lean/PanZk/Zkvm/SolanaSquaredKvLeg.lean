-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredRvCfgLeg

/-!
# Sparse contract state for a registered RV64IMC guest

A guest reads and returns the same strictly ordered set of (u32, four words)
rows. It sees place, caller and intent after the old rows. The private heap
holds the sibling paths, with the root after each change. Both climbs of
a row use the same siblings and the same 32 index bits. Thus the next row
opens against the result of this update, including when paths overlap.

The ledger authenticates a caller by its own leg. The entry recomputes
the exact transaction name with the caller immediately before this account.
The salt binds every pair's intent. Zero exits, one to three pairs.
-/
namespace PanZk.Zkvm.SolanaSquared.KvLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.MosaicLeg (Wire commit)

set_option autoImplicit false

/-- Convert the CPU book's LSB-first check to the ledger's sparse tree
relation. Without the range check the CPU book would accept an alias
modulo the path width. -/
theorem path_of_climb {H : Comp} {Q : Asked} {siblings : List Dg} {i : Nat} {v : Dg}
    (hi : i < 2 ^ siblings.length) (asked : RvCfgLeg.PathIn H Q v i siblings) :
    Path H Q siblings i v (RvCfgLeg.climbPath H v i siblings) := by
  induction siblings generalizing i v with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at hi
    exact ⟨by omega, rfl⟩
  | cons s ss ih =>
    rw [List.length_cons, Nat.pow_succ] at hi
    have bound : i / 2 < 2 ^ ss.length := by omega
    by_cases odd : i % 2 = 1
    · simp only [RvCfgLeg.PathIn, RvCfgLeg.climbPath, Path, ite_eq_left odd] at asked ⊢
      exact ⟨asked.1, ih bound asked.2⟩
    · simp only [RvCfgLeg.PathIn, RvCfgLeg.climbPath, Path, ite_eq_right odd] at asked ⊢
      exact ⟨asked.1, ih bound asked.2⟩

/-- One KV row. In particular the resulting tree is again covered by Q,
so the conclusion feeds the next row, even with a shared path prefix. -/
theorem update {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q) {f : Nat → Dg}
    {i : Nat} {v w : Dg} {siblings : List Dg} (n : siblings.length = 32)
    (hi : i < 2 ^ 32) (ht : TreeIn H Q 32 f)
    (old : RvCfgLeg.PathIn H Q v i siblings) (new : RvCfgLeg.PathIn H Q w i siblings)
    (root : RvCfgLeg.climbPath H v i siblings = treeRoot H 32 f) :
    v = f i ∧ RvCfgLeg.climbPath H w i siblings = treeRoot H 32 (set f i w) ∧
    TreeIn H Q 32 (set f i w) ∧ ∀ j, j ≠ i → set f i w j = f j := by
  rw [← n] at hi ht root
  have h := path_opens nb ht (path_of_climb hi old) (path_of_climb hi new) root
  rw [n] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2, fun _ ne => set_else ne⟩

def leafTag : Word := 0x5353514b564c4631#64

/-- A nonempty slot opened by one caller cannot be opened as another
caller's, even when both chose the very same u32 index and value. -/
#tooth tooth_kv_other_caller :
    ∀ {H : Comp} {Q : Asked} {a b x y : Dg}, ¬ Book.Broken H Q → a ≠ b →
      let tag : Dg := ⟨leafTag, 0#64, 0#64, 0#64⟩
      Q tag a → Q tag b → Q (H tag a) x → Q (H tag b) y →
      H (H tag a) x ≠ H (H tag b) y := by
  intro H Q a b x y nb ne tag qa qb qx qy e
  exact ne (block_inj nb qa qb (block_inj nb qx qy e).1).2

/-- A nonempty slot opened by one caller cannot be opened as empty (`Dg.zero`),
so another caller cannot overwrite an occupied slot by treating it as absent. -/
#tooth tooth_kv_nonempty_not_zero :
    ∀ {H : Comp} {Q : Asked} {a x : Dg}, ¬ Book.Broken H Q →
      let tag : Dg := ⟨leafTag, 0#64, 0#64, 0#64⟩
      Q (H tag a) x →
      H (H tag a) x ≠ Dg.zero := by
  intro H Q a x nb tag qx
  exact block_ne_zero nb qx

#assert_std_axioms path_of_climb update tooth_kv_other_caller tooth_kv_nonempty_not_zero

private def equal (a b : DW) : SemM (W .mask) := do
  let ab ← (← eqW a.a b.a) &&w (← eqW a.b b.b)
  let cd ← (← eqW a.c b.c) &&w (← eqW a.d b.d)
  ab &&w cd

private def leaf (domain value z : DW) : SemM DW := do
  muxD (← equal z value) z (← hashD domain value)

/-- The manifest is at an even cell. It holds (count, index), padding, a
unique salt, then up to three (caller, account, action hash) triples. The
unselected actions are opaque here. Their own bound legs check them. -/
private def checkTx (manifest : Wire) (tx caller account action z : DW) : SemM Unit := do
  let (count, index) ← consReadW manifest.toConsPtr
  requireLtW index count
  requireLtW count (← constW 4#64)
  let tag ← constW 0x5353514b56545831#64
  let salt ← readD (← addKW manifest 2#64)
  let mut digest ← chainM z [⟨tag, count, z.a, z.a⟩, salt]
  let mut pairs : Array (DW × DW × W .mask) := #[]
  for i in [:3] do
    let j ← constW (BitVec.ofNat 64 i)
    let active ← ltW j count
    let chosen ← eqW j index
    let p ← addKW manifest (BitVec.ofNat 64 (4 + 6 * i))
    let who ← readD p
    let acct ← readD (← addKW p 2#64)
    let args ← readD (← addKW p 4#64)
    whenW active (do
      requireW (← ~w (← equal who acct))
      requireW (← ~w (← equal who account))
      requireW (← ~w (← equal acct caller))
      requireEqW (← equal acct account) chosen
      requireEqW (← equal who caller) chosen)
    whenW chosen (sameD args action)
    let item ← hashD (← hashD who acct) args
    digest ← muxD active (← hashD digest item) digest
    pairs := pairs.push (who, acct, active)
  let mut name ← hashD z (← hashD digest z)
  for (who, acct, active) in pairs do
    name ← muxD active (← chainM name [who, acct]) name
  sameD tx name

private def check (slots : Nat) (asset : UInt64) : RvCfgLeg.StateCheck := fun ptr len input output => do
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let n := 5 * slots
  let atW := fun i => input.getD i zero
  let out := fun i => output.getD i zero
  let block := fun (f : Nat → Wire) (i : Nat) => (⟨f i, f (i+1), f (i+2), f (i+3)⟩ : DW)
  requireEqW len (← constW (BitVec.ofNat 64 (8 * (n + 22))))
  -- The caller suffix may start on the second word of a cell.
  let offset := n + RvCfgLeg.placeWords
  let mut suffix := #[]
  for i in [offset / 2 : (offset + 9) / 2] do
    let p ← addKW ptr (BitVec.ofNat 64 i)
    let (lo, hi) ← consReadW p.toConsPtr
    suffix := (suffix.push lo).push hi
  let tail := fun i => suffix.getD (i + offset % 2) zero
  let caller := block tail 0
  let params := block tail 4
  requireEqW params.a (← constW asset.toBitVec)
  requireEqW params.b (out n)
  requireEqW params.c (out (n + 1))
  let (paths, manifest) ← consReadW (← constW 6#64).toConsPtr
  let keys := (List.range slots).map fun i => atW (5*i)
  let action ← hashD params (← commit keys zero)
  checkTx manifest (block atW n) caller (block atW (n+6)) action z
  let domain ← hashD ⟨← constW leafTag, zero, zero, zero⟩ caller
  let region ← constW (BitVec.ofNat 64 RvCfgLeg.merkleId)
  let depth ← constW 32#64
  let mut root := dwAt 2
  for i in [:slots] do
    let key := atW (5*i)
    requireLtW key (← constW 0x100000000#64)
    if i > 0 then requireLtW (atW (5*(i-1))) key
    requireEqW (out (5*i)) key
    let p ← addKW paths (BitVec.ofNat 64 (66*i))
    let next ← readD p
    let siblings ← addKW p 2#64
    let old ← leaf domain (block atW (5*i+1)) z
    let new ← leaf domain (block out (5*i+1)) z
    let _ ← callW region siblings depth (old.wires ++ [key] ++ root.wires)
    let _ ← callW region siblings depth (new.wires ++ [key] ++ next.wires)
    root := next
  return root

def emit (key mosvk : String) (slots : Nat) (asset : UInt64) (dest : String) : IO Unit := do
  unless 1 ≤ slots && slots ≤ 8 do throw (IO.userError "expected 1..8 touched slots")
  RvCfgLeg.emit key mosvk (5 * slots) dest (some asset) (some (check slots asset))

end PanZk.Zkvm.SolanaSquared.KvLeg
