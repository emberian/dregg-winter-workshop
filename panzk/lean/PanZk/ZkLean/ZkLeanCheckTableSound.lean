import PanZk.ZkLean.ZkLeanRegionsLevel

/-!
# `PanZk.ZkLean.ZkLeanCheckTableSound`: `R_4` (`check_table`) and `R_24` (`port_tree`)

A lane of `R_4` certifies one row of a table and calls for the next (`zlCheckTableSrc_eval_sound`), so the lane at row `i`
certifies the table from `i` on (`table_certified`). A lane of `R_24` is one node of the ports' Merkle tree.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- The rows of table `kind`: the levels, the expressions, the cut facts. -/
abbrev tableCount (mem : Heap) (b : BitVec 64) (kind : Nat) : Nat :=
  if kind = 0 then nLvl mem b else if kind = 1 then nExpr mem b else nCut mem b

/-- Row `i` of table `kind` is certified: its item names a rule region of the table, that region accepted it in a call of the
run, and the record the table holds at `i` is what the call returned. A level's or an expression's item names `i`. -/
def SlotCertified (mem : Heap) (b : BitVec 64) (CallOk : SRec → Prop) (kind : Nat) (i : BitVec 64) : Prop :=
  let arrs := (mem (b + 11#64)).1
  let item := mem ((if kind = 0 then (mem arrs).1 else if kind = 1 then (mem arrs).2 else (mem (arrs + 1#64)).1) + i)
  (kind = 0 → item.1 = 5#64 ∧ (mem item.2).1 &&& 0xFFFFFFFF#64 = i ∧ ∃ p, Called CallOk item.1 item.2 b p ∧
    (lvlPtr mem b i).getLsbD 0 = false ∧ readHash4 mem (mem p).1 = readHash4 mem (lvlPtr mem b i) ∧
    readHash4 mem (mem p).2 = readHash4 mem (lvlPtr mem b i + 2#64)) ∧
  (kind = 1 → (item.1 = 6#64 ∨ item.1 = 7#64) ∧ (mem item.2).1 &&& 0xFFFFFFFF#64 = i ∧ ∃ p, Called CallOk item.1 item.2 b p ∧
    (exprPtr mem b i).getLsbD 0 = false ∧ readHash4 mem (mem p).1 = readHash4 mem (exprPtr mem b i) ∧
    readHash4 mem (mem p).2 = readHash4 mem (exprPtr mem b i + 2#64)) ∧
  (kind = 2 → FactRegion item.1 ∧ ∃ p, Called CallOk item.1 item.2 b p ∧
    (cutPtr mem b i).getLsbD 0 = false ∧ readHash4 mem p = readHash4 mem (cutPtr mem b i))

/-- One lane of `R_4`: the row its argument names is certified, and the next one, if there is one, was called for. -/
def CheckTableSpec (mem : Heap) (a0 b : BitVec 64) (CallOk : SRec → Prop) : Prop :=
  let i := (a0 >>> 16) &&& 0xFFFFFFFF#64
  ∃ kind : Nat, kind < 3 ∧ a0 &&& 0xFF#64 = BitVec.ofNat 64 kind ∧ i.toNat < tableCount mem b kind ∧
    SlotCertified mem b CallOk kind i ∧
    ((i + 1#64).toNat < tableCount mem b kind → ∃ r, Called CallOk 4#64 (BitVec.ofNat 64 kind ||| (i + 1#64) <<< 16) b r)

theorem zlCheckTableSrc_eval_sound (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 b fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlCheckTableSrc a0 b fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckTableSrc a0 b fuelIn [] rs).log, EnvLogOk mem sponge CallOk qr) :
    CheckTableSpec mem a0 b CallOk := by
  apply evalSrc_of_opsBWP0 zlCheckTableSrc (by decide +kernel) mem sponge CallOk a0 b fuelIn rs
    (fun _ => CheckTableSpec mem a0 b CallOk) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  clear hok hlog
  rcases hn1 with (hk | hk) | hk
  · zl_fire [hk] at hcall87 hn2 hn3 hn6 hn7 hn8 hn9 he10
    exact ⟨0, by decide, hk, hn2, ⟨fun _ => ⟨hn3, hn6, _, ⟨_, _, hcall87⟩, hn7,
        hash256_of_words hn8.1 hn8.2.1 hn8.2.2.1 hn8.2.2.2, hash256_of_words hn9.1 hn9.2.1 hn9.2.2.1 hn9.2.2.2⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, fun h => ⟨_, _, _, he10 h⟩⟩
  · zl_fire [hk] at hcall87 hn2 hn4 hn6 hn7 hn8 hn9 he10
    exact ⟨1, by decide, hk, hn2, ⟨fun h => absurd h (by decide), fun _ => ⟨hn4, hn6, _, ⟨_, _, hcall87⟩, hn7,
        hash256_of_words hn8.1 hn8.2.1 hn8.2.2.1 hn8.2.2.2, hash256_of_words hn9.1 hn9.2.1 hn9.2.2.1 hn9.2.2.2⟩,
      fun h => absurd h (by decide)⟩, fun h => ⟨_, _, _, he10 h⟩⟩
  · zl_fire [hk] at hcall87 hn2 hn5 hn7 hn8 he10
    refine ⟨2, by decide, hk, hn2, ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨?_, _, ⟨_, _, hcall87⟩, hn7,
      hash256_of_words hn8.1 hn8.2.1 hn8.2.2.1 hn8.2.2.2⟩⟩, fun h => ⟨_, _, _, he10 h⟩⟩
    rcases hn5 with ((h | h) | h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- **A lane of `R_4` certifies its table from its row on**, if every lane it called for is one. By induction on the rows left. -/
theorem table_certified {mem : Heap} {b : BitVec 64} {CallOk : SRec → Prop}
    (hR : ∀ {a0 r : BitVec 64}, Called CallOk 4#64 a0 b r → CheckTableSpec mem a0 b CallOk) {kind : Nat} (hk : kind < 3)
    (hcnt : tableCount mem b kind < 65536) :
    ∀ (n i : Nat) {a0 r : BitVec 64}, tableCount mem b kind - i = n → i < 65536 → a0 &&& 0xFF#64 = BitVec.ofNat 64 kind →
      (a0 >>> 16) &&& 0xFFFFFFFF#64 = BitVec.ofNat 64 i → Called CallOk 4#64 a0 b r →
      ∀ j, i ≤ j → j < tableCount mem b kind → SlotCertified mem b CallOk kind (BitVec.ofNat 64 j) := by
  intro n
  induction n with
  | zero => intro i a0 r hn _ _ _ _ j hij hj; omega
  | succ n ih =>
    intro i a0 r hn hi hka hia h j hij hj
    obtain ⟨k', hk', hke, _, hs, hnext⟩ := hR h
    have hkk : k' = kind := by
      have := congrArg BitVec.toNat (hke.symm.trans hka)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    subst hkk
    rw [hia] at hs hnext
    by_cases hji : j = i
    · rw [hji]; exact hs
    have e1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add i 1).symm
    rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnext
    obtain ⟨r', hr'⟩ := hnext (by omega)
    obtain ⟨p1, p2⟩ := table_arg (kind := k') (i := i + 1) (by omega) (by omega)
    exact ih (i + 1) (by omega) (by omega) p1 p2 hr' j (by omega) hj

/-- One lane of `R_24`: a node over `2 ^ depth` slots is the hash of its halves' nodes; a slot below the count holds a port that
names it, and gives that port's hash; a slot past the count gives zero. -/
def PortTreeSpec (H : Sponge64) (Q : Block64 → Prop) (CallOk : SRec → Prop) (mem : Heap) (a0 b ret : BitVec 64) : Prop :=
  let d := (a0 >>> 8) &&& 0xFF#64
  let i := (a0 >>> 16) &&& 0xFFFFFFFF#64
  let n := (mem (b + 10#64)).2 >>> 48
  let p := (mem ((mem ((mem (b + 11#64)).1 + 1#64)).2 + i)).2
  let leaf : Block64 := (domDrgLinkB, (mem p).1, (mem p).2, (mem (p + 2#64)).1, (mem (p + 2#64)).2,
    (mem (p + 2#64 ^^^ 1#64)).1, (mem (p + 2#64 ^^^ 1#64)).2, 0#64)
  d.toNat < 30 ∧
  (d ≠ 0#64 → ∃ l r, Called CallOk 24#64 ((d - 1#64) <<< 8 ||| i <<< 16) b l ∧
    Called CallOk 24#64 ((d - 1#64) <<< 8 ||| (i + pow2Shift5Val (d - 1#64)) <<< 16) b r ∧
    Q (hashPairBlock (readHash4 mem l) (readHash4 mem r)) ∧
    readHash4 mem ret = hashPair H (readHash4 mem l) (readHash4 mem r)) ∧
  (d = 0#64 → i.toNat < n.toNat → (mem p).1 >>> 1 = i ∧ Q leaf ∧ readHash4 mem ret = H leaf) ∧
  (d = 0#64 → ¬ i.toNat < n.toNat → readHash4 mem ret = zeroHash256)

theorem zlPortTreeSrc_eval_sound (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (CallOk : SRec → Prop)
    (a0 b fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlPortTreeSrc a0 b fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlPortTreeSrc a0 b fuelIn [] rs).log, EnvLogOk mem (ScopedSemSponge H Q) CallOk qr) :
    PortTreeSpec H Q CallOk mem a0 b (evalSrc zlPortTreeSrc a0 b fuelIn [] rs).ret := by
  apply evalSrc_of_opsBWP0 zlPortTreeSrc (by decide +kernel) mem (ScopedSemSponge H Q) CallOk a0 b fuelIn rs
    (fun ret => PortTreeSpec H Q CallOk mem a0 b ret) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  clear hok hlog
  refine ⟨hn1, fun hd => ?_, fun hd hi => ?_, fun hd hi => ?_⟩
  · have hd : ¬ a0 >>> 8 &&& 255#64 = 0#64 := hd
    zl_fire [hd] at he2 he4 he6 he8 ⊢
    obtain ⟨hq, hh⟩ := pair_block (a := readHash4 mem v42) (b := readHash4 mem v45) he6
    refine ⟨v42, v45, ⟨_, _, he2⟩, ⟨fuel41, fuel44, ?_⟩, hq, (readHash4_of_alloc he8.1 he8.2).trans hh⟩
    simp only [pow2Shift5Val, muxVal64, maskOf_getLsbD_zero, shiftOp_srl, shiftOp_sll, UInt8.reduceToNat]
    exact he4
  · have hd : a0 >>> 8 &&& 255#64 = 0#64 := hd
    have hi : (a0 >>> 16 &&& 4294967295#64).toNat < ((mem (b + 10#64)).2 >>> 48).toNat := hi
    zl_fire [hd, hi] at hn10 he11 he13 ⊢
    have hm : ∀ x : BitVec 64, maskOf true &&& x = x := fun x => by
      rw [show maskOf true = BitVec.allOnes 64 from rfl]; exact BitVec.allOnes_and
    simp only [hm] at he13
    exact ⟨hn10, he11.1, (readHash4_of_alloc he13.1 he13.2).trans he11.2⟩
  · have hd : a0 >>> 8 &&& 255#64 = 0#64 := hd
    have hi : ¬ (a0 >>> 16 &&& 4294967295#64).toNat < ((mem (b + 10#64)).2 >>> 48).toNat := hi
    zl_fire [hd, hi] at he13 ⊢
    have hm : ∀ x : BitVec 64, maskOf false &&& x = 0#64 := fun x => by
      rw [show maskOf false = 0#64 from rfl]; exact BitVec.zero_and
    simp only [hm] at he13
    exact readHash4_of_alloc he13.1 he13.2

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlCheckTableSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.table_certified
  PanZk.ZkLean.SemVmBookSound.zlPortTreeSrc_eval_sound
