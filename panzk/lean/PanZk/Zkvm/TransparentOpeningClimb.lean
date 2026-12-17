import PanZk.Zkvm.TransparentOpeningQuery
import PanZk.Zkvm.TransparentOpeningFe
import PanZk.WitnessedCall.ValueCommitGadgets

/-! # The opening's climb chains from their runs

A stage's climb chain (`climbSrc`) runs one lane per step of the queue climb of
`OpeningEncoding.merged`: lane `(hp, tp)` reads the queue item at `hp` (and its partner at `hp + 1`
when the queue holds two), hashes it with its partner or with the next sibling into the node one
level up (`nodeHash48`, one `Keccak-p[1600, 12]` permutation), checks that the queue item at `tp`
is that node, and calls the next lane, until the node is the root (index `1`), which it checks
against the stage's root with every sibling consumed.

`perm_hashNode`: the six words `nodeHash48` takes from its permutation are, as bytes,
`BinPcsVerify.hashNode` of the node's words: one `TurboSHAKE256` block with domain byte `0x1B`
(`ValueCommitGadgets.turboShake_eq`), its lanes the block's words (`SemVmTranscript.placed_wordsBytes`),
its permutation `keccakP12` (`ValueCommitGadgets.perm_lane`), its first 48 squeezed bytes the
first six lanes (`squeeze_words`).

`tri_climbProg`: one lane of the climb region (`climbProg`, `climbSrc_eq`), over the real sponge,
establishes `ClimbLane`: the merge or the sibling it takes, the queue item at its tail as the parent
index and node hash, the root and the consumed siblings when the parent is the root, and the call of
the next lane otherwise. It is proved step by step with `tri_then`, which keeps the value ids below
the counter (`Ids`) and takes each step's fact into the context. -/

namespace PanZk.Zkvm.TransparentOpeningClimb

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SpGrows (simpleX xouts)
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (cellWord)
open PanZk.Zkvm.TransparentDuplex (perm)
open Dsig.Spine.BinPcsVerify (le64 Bytes hashNode climbOne)
open Dsig.Emit (KeccakState keccakP12 getLaneKs xorByteKs xorLaneKs squeezeByteList keccakRate)
open Dsig.Emit.Duplex (wordBytes wordsBytes)
open PanZk.WitnessedCall.Text (lanesOf perm_lane absorbFin turboShake_eq squeeze_eq)
open PanZk.Zkvm.SemVmTranscript (placed placed_wordsBytes xorBytesFrom lane_xorBytesFrom getLane_xorLane)

set_option autoImplicit false

/-! ## The node hash -/

theorem le64_wordBytes (w : UInt64) : le64 w.toNat = wordBytes w := by
  apply List.ext_getElem (by simp [le64, wordBytes])
  intro i h1 _
  have hi : i < 8 := by simpa [le64] using h1
  apply UInt8.toNat_inj.mp
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals simp [le64, wordBytes, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]

/-- The bytes a state squeezes from lane `k` on, eight per lane. -/
theorem squeeze_words (X : KeccakState) : ∀ m k, 8 * k + 8 * m ≤ 136 →
    squeezeByteList (8 * m) (8 * k) X = ((List.range m).map fun i => getLaneKs X (k + i)).flatMap wordBytes
  | 0, k, _ => by simp [squeezeByteList]
  | m + 1, k, h => by
    have e : 8 * (m + 1) = 8 * m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [e]
    have hk : ∀ i < 8, (8 * k + i) / 8 = k ∧ (8 * k + i) % 8 = i := fun i hi => ⟨by omega, by omega⟩
    have hn : ∀ i < 7, (8 * k + i + 1 == keccakRate) = false := fun i hi => by
      simp only [keccakRate, beq_eq_false_iff_ne]; omega
    have h7 : (8 * k + 7 + 1 == keccakRate && decide (8 * m > 0)) = false := by
      by_cases hm : m = 0
      · subst hm; simp
      · simp only [keccakRate, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; left; omega
    have e8 : 8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 8 * (k + 1) := by omega
    have ih := squeeze_words X m (k + 1) (by omega)
    simp only [squeezeByteList, hn 0 (by omega), hn 1 (by omega), hn 2 (by omega), hn 3 (by omega),
      hn 4 (by omega), hn 5 (by omega), hn 6 (by omega), Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have h7' : (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 == keccakRate && decide (8 * m > 0)) = false := by
      rw [show 8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 8 * k + 7 + 1 by omega]; exact h7
    rw [h7']
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [e8, ih, List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.map_map]
    have d0 : 8 * k / 8 = k := by omega
    have d1 : (8 * k + 1) / 8 = k := by omega
    have d2 : (8 * k + 1 + 1) / 8 = k := by omega
    have d3 : (8 * k + 1 + 1 + 1) / 8 = k := by omega
    have d4 : (8 * k + 1 + 1 + 1 + 1) / 8 = k := by omega
    have d5 : (8 * k + 1 + 1 + 1 + 1 + 1) / 8 = k := by omega
    have d6 : (8 * k + 1 + 1 + 1 + 1 + 1 + 1) / 8 = k := by omega
    have d7 : (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1) / 8 = k := by omega
    have m0 : 8 * k % 8 = 0 := by omega
    have m1 : (8 * k + 1) % 8 = 1 := by omega
    have m2 : (8 * k + 1 + 1) % 8 = 2 := by omega
    have m3 : (8 * k + 1 + 1 + 1) % 8 = 3 := by omega
    have m4 : (8 * k + 1 + 1 + 1 + 1) % 8 = 4 := by omega
    have m5 : (8 * k + 1 + 1 + 1 + 1 + 1) % 8 = 5 := by omega
    have m6 : (8 * k + 1 + 1 + 1 + 1 + 1 + 1) % 8 = 6 := by omega
    have m7 : (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 8 = 7 := by omega
    rw [d0, d1, d2, d3, d4, d5, d6, d7, m0, m1, m2, m3, m4, m5, m6, m7]
    simp only [Nat.add_zero, wordBytes, List.cons_append, List.nil_append, Function.comp_def,
      show ∀ i, k + 1 + i = k + (i + 1) from fun i => by omega]
    rfl

/-- The 48 bytes of six words, little-endian. -/
def dig6 (w : Nat → BitVec 64) : Bytes := (List.range 6).flatMap fun i => le64 (w i).toNat

theorem wordsBytes_flatMap (ws : List UInt64) : wordsBytes ws = ws.flatMap wordBytes := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [wordsBytes, ih, List.flatMap_cons]

theorem dig6_congr (w w' : Nat → BitVec 64) (h : ∀ i < 6, w i = w' i) : dig6 w = dig6 w' := by
  unfold dig6
  exact TransparentOpeningSound.flatMap_congr _ _ _ fun i hi => by rw [h i (List.mem_range.mp hi)]

theorem dig6_list (l : List (BitVec 64)) (hl : l.length = 6) : dig6 (l.getD · 0#64) = l.flatMap fun w => le64 w.toNat := by
  unfold dig6
  have : (List.range 6).map (l.getD · 0#64) = l := by
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  conv => rhs; rw [← this]
  rw [List.flatMap_map]

theorem dig6_lanes (X : KeccakState) : dig6 (lanesOf X) = squeezeByteList 48 0 X := by
  rw [show (48 : Nat) = 8 * 6 from rfl, show (0 : Nat) = 8 * 0 from rfl, squeeze_words X 6 0 (by decide)]
  unfold dig6
  rw [List.flatMap_map]
  apply TransparentOpeningSound.flatMap_congr
  intro i _
  rw [Nat.zero_add, ← le64_wordBytes]
  rfl

/-- **The node hash on words.** The first six words of `Keccak-p[1600, 12]` on the block
`nodeHash48` builds (the two children's six words each, the tree, level and index words, the domain
byte `0x1B` and the final `0x80`) are, as bytes, `BinPcsVerify.hashNode` of the tree, level and
index and the children's bytes: one `TurboSHAKE256` block of the 120 message bytes. -/
theorem perm_hashNode (l r : List (BitVec 64)) (hl : l.length = 6) (hr : r.length = 6) (t lv ix : BitVec 64) :
    dig6 (fun i => (perm 12 (l ++ r ++ [t, lv, ix, 0x1B#64, 0x8000000000000000#64] ++ List.replicate 8 0#64)).getD i 0#64) =
      hashNode t.toNat lv.toNat ix.toNat (dig6 (l.getD · 0#64)) (dig6 (r.getD · 0#64)) := by
  let U : List UInt64 := (l ++ r ++ [t, lv, ix]).map UInt64.ofBitVec
  have hU : U.length = 15 := by simp [U, hl, hr]
  have hmsg : dig6 (l.getD · 0#64) ++ dig6 (r.getD · 0#64) ++ le64 t.toNat ++ le64 lv.toNat ++ le64 ix.toNat =
      wordsBytes U := by
    rw [wordsBytes_flatMap, dig6_list l hl, dig6_list r hr]
    simp only [U, List.flatMap_map, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
    simp only [← le64_wordBytes, UInt64.toNat_ofBitVec]
  have hR : (wordsBytes U).length = 120 := by rw [Dsig.Emit.Duplex.wordsBytes_length, hU]
  have hsp : (Dsig.Emit.Duplex.Permutation.keccak).sponge = Dsig.Emit.turboShake256List := rfl
  unfold hashNode
  rw [hsp]
  rw [hmsg, turboShake_eq, hR, show 120 / 136 = 0 from rfl]
  simp only [absorbFin, hR]
  let S := xorByteKs (xorByteKs (xorBytesFrom (wordsBytes U) {} 0) 120 0x1B) 135 0x80
  rw [← dig6_lanes]
  apply dig6_congr
  intro i hi
  simp only [perm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show i < 25 by omega),
    Option.map_some, Option.getD_some]
  apply perm_lane _ S _ i (by omega)
  intro j hj
  unfold lanesOf
  simp only [S, xorByteKs, show 120 / 8 = 15 from rfl, show 135 / 8 = 16 from rfl, show 120 % 8 = 0 from rfl,
    show 135 % 8 = 7 from rfl]
  rw [getLane_xorLane _ _ _ _ (by decide) hj, getLane_xorLane _ _ _ _ (by decide) hj,
    lane_xorBytesFrom _ _ _ (by rw [hR]; decide) j hj]
  have hp := placed_wordsBytes U 0 j
  simp only [Nat.mul_zero, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero, hU] at hp
  rw [hp]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 := by omega
  all_goals simp [U, List.getD_eq_getElem?_getD, hl, hr,
    getLaneKs]

#assert_std_axioms le64_wordBytes squeeze_words wordsBytes_flatMap dig6_congr dig6_list dig6_lanes perm_hashNode

/-! ## Value ids below the counter, facts taken into the context

A straight-line lane is proved step by step: each step's triple keeps the value ids made so far
below the counter (`Ids`) and states one fact of its result, which `tri_then` takes into the Lean
context for the rest of the program (the rest only grows, `SpTri.tri_assume`). -/

section Ids

variable (E : Env)

/-- Value ids below the counter. -/
def Ids (I : List Nat) (n : Nat) : Prop := ∀ x ∈ I, x < n

/-- **A step whose fact is taken into the context.** -/
theorem tri_then {α β : Type} {I : List Nat} {m : SP α} {J : α → List Nat} {G : α → Prop} {f : α → SP β}
    {Q : β → Nat → Nat → Prop}
    (hm : Tri E (fun n _ => Ids I n) m (fun a n _ => Ids (J a) n ∧ G a)) (hf : ∀ a, SpGrows.Grows (f a))
    (hk : ∀ a, G a → Tri E (fun n _ => Ids (J a) n) (f a) Q) : Tri E (fun n _ => Ids I n) (m >>= f) Q :=
  tri_bind E hm fun a => tri_conseq E (tri_assume E (G a) (hf a) (hk a)) (fun _ _ h => ⟨h.2, h.1⟩) fun _ _ _ h => h

/-- One operation with one result. -/
theorem tri_op1 (op : SOp) (hs : simpleX op = true) (hx : xouts op = 0) (ho : op.outs = 1) (I : List Nat)
    (G : Nat → Prop) (hG : ∀ a e, Ids I a → OpSatX E a e op → G a) :
    Tri E (fun n _ => Ids I n) (SP.emit op) (fun a n _ => Ids (a :: I) n ∧ G a) :=
  tri_conseq E (tri_emit E op hs hx _) (fun _ _ h => h) fun a n e ⟨hI, hn, hsat⟩ =>
    ⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hn, ho]; omega
      · have := hI x hx; rw [hn]; omega, hG a e hI hsat⟩

theorem tri_constI (I : List Nat) (c : BitVec 64) :
    Tri E (fun n _ => Ids I n) (SP.const c) (fun a n _ => Ids (a :: I) n ∧ E.w a = c) :=
  tri_op1 E (.const c) rfl rfl rfl I _ fun _ _ _ h => h

theorem tri_xorI (I : List Nat) (x y : Nat) (hx : x ∈ I) (hy : y ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.xor x y) (fun a n _ => Ids (a :: I) n ∧ E.w a = E.w x ^^^ E.w y) :=
  tri_op1 E (.xor x y) rfl rfl rfl I _ fun _ _ hI h => h (hI x hx) (hI y hy)

theorem tri_andI (I : List Nat) (x y : Nat) (hx : x ∈ I) (hy : y ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.and x y) (fun a n _ => Ids (a :: I) n ∧ E.w a = E.w x &&& E.w y) :=
  tri_op1 E (.and x y) rfl rfl rfl I _ fun _ _ hI h => h (hI x hx) (hI y hy)

theorem tri_orI (I : List Nat) (x y : Nat) (hx : x ∈ I) (hy : y ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.or x y) (fun a n _ => Ids (a :: I) n ∧ E.w a = E.w x ||| E.w y) :=
  tri_op1 E (.or x y) rfl rfl rfl I _ fun _ _ hI h => h (hI x hx) (hI y hy)

theorem tri_addI (I : List Nat) (x y : Nat) (hx : x ∈ I) (hy : y ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.add x y) (fun a n _ => Ids (a :: I) n ∧ E.w a = E.w x + E.w y) :=
  tri_op1 E (.add x y) rfl rfl rfl I _ fun _ _ hI h => h (hI x hx) (hI y hy)

theorem tri_subI (I : List Nat) (x y : Nat) (hx : x ∈ I) (hy : y ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.sub x y) (fun a n _ => Ids (a :: I) n ∧ E.w a = E.w x - E.w y) :=
  tri_op1 E (.sub x y) rfl rfl rfl I _ fun _ _ hI h => h (hI x hx) (hI y hy)

theorem tri_notI (I : List Nat) (x : Nat) (hx : x ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.not x) (fun a n _ => Ids (a :: I) n ∧ E.w a = ~~~E.w x) :=
  tri_op1 E (.not x) rfl rfl rfl I _ fun _ _ hI h => h (hI x hx)

theorem tri_ltuI (I : List Nat) (x y : Nat) (hx : x ∈ I) (hy : y ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.ltu x y)
      (fun a n _ => Ids (a :: I) n ∧ E.w a = maskOf (decide ((E.w x).toNat < (E.w y).toNat))) :=
  tri_op1 E (.ltu x y) rfl rfl rfl I _ fun _ _ hI h => h (hI x hx) (hI y hy)

theorem tri_shiftI (I : List Nat) (x : Nat) (op : PanZk.Zkvm.WordCompile.ShiftOp) (hx : x ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.shift x op) (fun a n _ => Ids (a :: I) n ∧ E.w a = op.eval (E.w x)) :=
  tri_op1 E (.shift x op) rfl rfl rfl I _ fun _ _ hI h => h (hI x hx)

theorem tri_bit0I (I : List Nat) (x : Nat) (hx : x ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.bit0 x) (fun a n _ => Ids (a :: I) n ∧ E.w a = maskOf ((E.w x).getLsbD 0)) :=
  tri_op1 E (.bit0 x) rfl rfl rfl I _ fun _ _ hI h => h (hI x hx)

theorem tri_muxI (I : List Nat) (m t f : Nat) (hm : m ∈ I) (ht : t ∈ I) (hf : f ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.mux m t f)
      (fun a n _ => Ids (a :: I) n ∧ E.w a = if (E.w m).getLsbD 0 then E.w t else E.w f) :=
  tri_op1 E (.mux m t f) rfl rfl rfl I _ fun _ _ hI h => h (hI m hm) (hI t ht) (hI f hf)

theorem tri_eqI (I : List Nat) (x y : Nat) (hx : x ∈ I) (hy : y ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.eq x y) (fun a n _ => Ids (a :: I) n ∧ E.w a = maskOf (decide (E.w x = E.w y))) := by
  refine tri_bind E (tri_xorI E I x y hx hy) fun t => ?_
  refine tri_conseq E (tri_frame E (tri_op1 E (.isZero t) rfl rfl rfl (t :: I)
    (fun a => E.w a = maskOf (decide (E.w t = 0#64))) fun _ _ hI h => h (hI t List.mem_cons_self))
    (fun _ _ => E.w t = E.w x ^^^ E.w y) fun _ _ _ _ _ _ h => h) (fun _ _ h => h) fun a n _ ⟨⟨hI, hw⟩, ht⟩ =>
    ⟨fun z hz => ?_, by rw [hw, ht]; simp only [BitVec.xor_eq_zero_iff]⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hI _ List.mem_cons_self
  · exact hI z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))

theorem ids_cons_drop {a t : Nat} {I : List Nat} {n : Nat} (h : Ids (a :: t :: I) n) : Ids (a :: I) n := fun z hz => by
  rcases List.mem_cons.mp hz with rfl | hz
  · exact h _ List.mem_cons_self
  · exact h z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))

theorem tri_addKI (I : List Nat) (x : Nat) (k : BitVec 64) (hx : x ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.addK x k) (fun a n _ => Ids (a :: I) n ∧ E.w a = E.w x + k) := by
  refine tri_bind E (tri_constI E I k) fun c => ?_
  refine tri_conseq E (tri_frame E (tri_addI E (c :: I) x c (List.mem_cons_of_mem _ hx) List.mem_cons_self)
    (fun _ _ => E.w c = k) fun _ _ _ _ _ _ h => h) (fun _ _ h => h) fun a n _ ⟨⟨hI, hw⟩, hc⟩ =>
    ⟨ids_cons_drop hI, by rw [hw, hc]⟩

theorem tri_idx3I (I : List Nat) (b i : Nat) (hb : b ∈ I) (hi : i ∈ I) :
    Tri E (fun n _ => Ids I n) (idx3 b i) (fun a n _ => Ids (a :: I) n ∧ E.w a = E.w b + ((E.w i <<< 1) + E.w i)) := by
  unfold idx3
  refine tri_bind E (tri_shiftI E I i _ hi) fun i2 => ?_
  refine tri_bind E (tri_frame E (tri_addI E (i2 :: I) i2 i List.mem_cons_self (List.mem_cons_of_mem _ hi))
    (fun _ _ => E.w i2 = (PanZk.Zkvm.WordCompile.ShiftOp.sll 1).eval (E.w i)) fun _ _ _ _ _ _ h => h) fun i3 => ?_
  refine tri_conseq E (tri_frame E (tri_addI E (i3 :: i2 :: I) b i3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
    List.mem_cons_self) (fun _ _ => E.w i3 = E.w i2 + E.w i ∧ E.w i2 = (PanZk.Zkvm.WordCompile.ShiftOp.sll 1).eval (E.w i))
    fun _ _ _ _ _ _ h => h) (fun n e ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) fun a n _ ⟨⟨hI, hw⟩, h3, h2⟩ => ⟨fun z hz => ?_, ?_⟩
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact hI _ List.mem_cons_self
    · exact hI z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  · rw [hw, h3, h2]; rfl

/-- `readCells` gives value ids below the counter, enabled or not. -/
theorem tri_readCells_ids (en c k : Nat) :
    Tri E (fun n _ => en < n ∧ c < n) (readCells en c k) (fun ws n _ => ws.length = 2 * k ∧ ∀ x ∈ ws, x < n) := by
  unfold readCells
  simp only [bind_pure]
  let J : Nat → List Nat → Nat → Nat → Prop := fun i ws n _ => en < n ∧ c < n ∧ ws.length = 2 * i ∧ ∀ x ∈ ws, x < n
  refine tri_conseq E (tri_forIn E (List.range k) _ J ?_ []) (fun n _ h => ⟨h.1, h.2, rfl, by simp⟩)
    fun ws n e h => by rw [List.length_range] at h; exact ⟨h.2.2.1, h.2.2.2⟩
  intro i hi ws
  simp only [List.getElem_range]
  have step : ∀ m : SP Nat, Tri E (J i ws) m (fun ad n e => J i ws n e ∧ ad < n) →
      Tri E (J i ws) (m >>= fun ad => SP.consRead en ad >>= fun x => pure (ForInStep.yield (ws ++ [x.1, x.2])))
        (fun r n e => ∃ b', r = .yield b' ∧ J (i + 1) b' n e) := fun m hm => by
    refine tri_bind E hm fun ad => ?_
    refine tri_bind E (tri_consRead E _ en ad) fun xy => ?_
    obtain ⟨x, y⟩ := xy
    refine tri_ret E _ fun n e ⟨⟨⟨h1, h2, h3, h4⟩, had⟩, hy, hn, _⟩ => ?_
    dsimp only at hy hn
    subst hy hn
    refine ⟨_, rfl, by omega, by omega, by simp [h3]; omega, fun z hz => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | rfl | rfl
    · have := h4 z hz; omega
    · omega
    · omega
  refine tri_ite E _ (fun h0 => step _ ?_) fun h0 => step _ ?_
  · exact tri_ret E c fun n e h => ⟨h, h.2.1⟩
  · refine tri_conseq E (tri_addK E _ c _) (fun _ _ h => h) fun a n e ⟨⟨b, hP, hb⟩, hn, _⟩ => ?_
    subst hb hn
    obtain ⟨h1, h2, h3, h4⟩ := hP
    exact ⟨⟨by omega, by omega, h3, fun x hx => by have := h4 x hx; omega⟩, by omega⟩

/-- **`readCells` under any enable**: when the enable is set, word `m` read is word `m` of the cells
from the address. -/
theorem tri_readCellsI (I : List Nat) (en c k : Nat) (hen : en ∈ I) (hc : c ∈ I) :
    Tri E (fun n _ => Ids I n) (readCells en c k) (fun ws n _ => Ids (ws ++ I) n ∧ (ws.length = 2 * k ∧
      ((E.w en).getLsbD 0 = true → ∀ m < 2 * k, E.w (ws.getD m 0) = cellWord E.heap (E.w c) m))) := by
  have hmono : Mono fun n (_ : Nat) => Ids I n := fun _ _ _ _ h _ hI x hx => by have := hI x hx; omega
  by_cases hb : (E.w en).getLsbD 0 = true
  · exact tri_conseq E (tri_frame E (tri_readCells E en c k hb) _ hmono) (fun n e h => ⟨⟨h en hen, h c hc⟩, h⟩)
      fun ws n e ⟨⟨_, _, h3, h4, h5⟩, hI⟩ => ⟨fun x hx => (List.mem_append.mp hx).elim (h4 x) (hI x), h3, fun _ => h5⟩
  · exact tri_conseq E (tri_frame E (tri_readCells_ids E en c k) _ hmono) (fun n e h => ⟨⟨h en hen, h c hc⟩, h⟩)
      fun ws n e ⟨⟨h3, h4⟩, hI⟩ => ⟨fun x hx => (List.mem_append.mp hx).elim (h4 x) (hI x), h3, fun h => absurd h hb⟩

/-- **`arenaWordsAt` under any enable**: when the enable is set, word `j` read is word `w0 + j` of the
heap's words from cell `0`. -/
theorem tri_arenaWordsI (I : List Nat) (en w0 k : Nat) (hen : en ∈ I) :
    Tri E (fun n _ => Ids I n) (arenaWordsAt en w0 k) (fun ws n _ => Ids (ws ++ I) n ∧ (ws.length = k ∧
      ((E.w en).getLsbD 0 = true → ∀ j < k, E.w (ws.getD j 0) = heapStream E.heap 0#64 (w0 + j)))) := by
  have hmono : Mono fun n (_ : Nat) => Ids I n := fun _ _ _ _ h _ hI x hx => by have := hI x hx; omega
  by_cases hb : (E.w en).getLsbD 0 = true
  · exact tri_conseq E (tri_frame E (tri_arenaWordsAt E en w0 k hb) _ hmono) (fun n e h => ⟨h en hen, h⟩)
      fun ws n e ⟨⟨_, h3, h4, h5⟩, hI⟩ => ⟨fun x hx => (List.mem_append.mp hx).elim (h4 x) (hI x), h3, fun _ => h5⟩
  · unfold arenaWordsAt
    refine tri_bind E (tri_constI E I _) fun cb => ?_
    refine tri_bind E (tri_conseq E (tri_frame E (tri_readCells_ids E en cb ((w0 % 2 + k + 1) / 2)) _
      (fun _ _ _ _ h _ hI x hx => by have := hI x hx; omega : Mono fun n (_ : Nat) => Ids (cb :: I) n))
      (fun n e h => ⟨⟨h.1 en (List.mem_cons_of_mem _ hen), h.1 cb List.mem_cons_self⟩, h.1⟩)
      fun _ _ _ h => h) fun ws => ?_
    refine tri_ret E _ fun n e ⟨⟨hl, hws⟩, hI⟩ => ⟨fun x hx => ?_, by simp only [List.length_take, List.length_drop, hl]; omega,
      fun h => absurd h hb⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hws x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    · exact hI x (List.mem_cons_of_mem _ hx)

theorem tri_permI (I : List Nat) (ins : List Nat) (hins : ∀ x ∈ ins, x ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.perm ins) (fun os n _ => Ids (os ++ I) n ∧ (os.length = 25 ∧
      ∃ r, E.sponge (ins.map E.w ++ r) ∧ ∀ i < 25, E.w (os.getD i 0) = r.getD i 0#64)) := by
  refine tri_bind E (tri_emit E (.hashAl ins 25) rfl rfl (fun n _ => Ids I n)) fun a => ?_
  refine tri_ret E _ fun n e ⟨hI, hn, hsat⟩ => ?_
  have hn' : n = a + 25 := hn
  obtain ⟨r, hr, hw⟩ := hsat fun i hi => hI i (hins i hi)
  refine ⟨fun x hx => ?_, by simp, r, hr, fun i hi => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hj; omega
    · have := hI x hx; omega
  · rw [← hw i hi]
    simp [List.getD_eq_getElem?_getD, hi]

theorem nodeHash48_grows (tree lvl idx : Nat) (l r : List Nat) : SpGrows.Grows (nodeHash48 tree lvl idx l r) := by
  unfold nodeHash48; grows

theorem streamDigest_grows (en w0 : Nat) : SpGrows.Grows (streamDigest en w0) := SpGrows.arenaWordsAt_grows ..

/-- **`nodeHash48`**, over the real sponge: its six words, as bytes, are `hashNode` of the tree,
level and index words and the children's bytes. -/
theorem tri_nodeHashI (I : List Nat) (tree lvl idx : Nat) (l r : List Nat) (hl : l.length = 6) (hr : r.length = 6)
    (ht : tree ∈ I) (hv : lvl ∈ I) (hi : idx ∈ I) (hlI : ∀ x ∈ l, x ∈ I) (hrI : ∀ x ∈ r, x ∈ I) :
    Tri E (fun n _ => Ids I n) (nodeHash48 tree lvl idx l r) (fun os n _ => Ids (os ++ I) n ∧ (os.length = 6 ∧
      (E.sponge = PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F →
        dig6 (fun k => E.w (os.getD k 0)) = hashNode (E.w tree).toNat (E.w lvl).toNat (E.w idx).toNat
          (dig6 fun k => E.w (l.getD k 0)) (dig6 fun k => E.w (r.getD k 0))))) := by
  unfold nodeHash48
  refine tri_then E (tri_constI E I _) (fun _ => by grows) fun dom hdom => ?_
  refine tri_then E (tri_constI E _ _) (fun _ => by grows) fun last hlast => ?_
  refine tri_then E (tri_constI E _ _) (fun _ => by grows) fun z hz => ?_
  refine tri_bind E (tri_permI E _ _ fun x hx => ?_) fun os => ?_
  · simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hx
    rcases hx with ((hx | hx) | hx | hx | hx | hx | hx) | ⟨_, hx⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hlI x (List.mem_of_mem_take hx))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hrI x (List.mem_of_mem_take hx))))
    all_goals subst hx; simp [ht, hv, hi]
  refine tri_ret E _ fun n e ⟨hI, hlen, r', hsp, hw⟩ => ⟨fun x hx => ?_, by simp [hlen], fun hE => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hI x (List.mem_append_left _ (List.mem_of_mem_take hx))
    · exact hI x (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))
  rw [hE] at hsp
  have hins : (l.take 6 ++ r.take 6 ++ [tree, lvl, idx, dom, last] ++ List.replicate 8 z).map E.w =
      l.map E.w ++ r.map E.w ++ [E.w tree, E.w lvl, E.w idx, 0x1B#64, 0x8000000000000000#64] ++
        List.replicate 8 0#64 := by
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    simp [hdom, hlast, hz]
  rw [hins] at hsp
  have hpl : (l.map E.w ++ r.map E.w ++ [E.w tree, E.w lvl, E.w idx, 0x1B#64, 0x8000000000000000#64] ++
      List.replicate 8 0#64).length = 25 := by simp [hl, hr]
  have hperm := (PanZk.Zkvm.TransparentDuplex.permStep_real 12 0x1F _ _ hpl).mp ⟨r', hsp, rfl⟩
  have key := perm_hashNode (l.map E.w) (r.map E.w) (by simp [hl]) (by simp [hr]) (E.w tree) (E.w lvl) (E.w idx)
  rw [← hperm] at key
  have e1 : dig6 (fun k => E.w ((os.take 6).getD k 0)) =
      dig6 (fun i => ((List.range 25).map fun i => r'.getD i 0#64).getD i 0#64) := by
    apply dig6_congr
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, ← List.getD_eq_getElem?_getD, hw k (by omega)]
    simp [List.getD_eq_getElem?_getD, show k < 25 by omega]
  rw [e1, key]
  congr 1
  · exact dig6_congr _ _ fun k hk => TransparentOpeningField.getD_map_lt _ _ _ _ _ (by omega)
  · exact dig6_congr _ _ fun k hk => TransparentOpeningField.getD_map_lt _ _ _ _ _ (by omega)

theorem ids_append_cons {y : Nat} {ys I : List Nat} {n : Nat} (h : Ids (ys ++ y :: I) n) : Ids ((y :: ys) ++ I) n :=
  fun z hz => by
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | hz | hz
    · exact h _ (List.mem_append_right _ List.mem_cons_self)
    · exact h z (List.mem_append_left _ hz)
    · exact h z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))

/-- Two selections per element: `mux m2 (u i) (mux m1 (p i) (q i))`. -/
theorem tri_selI (m1 m2 : Nat) (p q u : Nat → Nat) : ∀ (l : List Nat) (I : List Nat), m1 ∈ I → m2 ∈ I →
    (∀ i ∈ l, p i ∈ I ∧ q i ∈ I ∧ u i ∈ I) →
    Tri E (fun n _ => Ids I n) (l.mapM fun i => SP.mux m1 (p i) (q i) >>= fun x => SP.mux m2 (u i) x)
      (fun ys n _ => Ids (ys ++ I) n ∧ (ys.length = l.length ∧ ∀ j (hj : j < l.length), E.w (ys.getD j 0) =
        if (E.w m2).getLsbD 0 then E.w (u l[j]) else if (E.w m1).getLsbD 0 then E.w (p l[j]) else E.w (q l[j])))
  | [], I, _, _, _ => tri_ret E [] fun _ _ h => ⟨h, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | i :: l, I, h1, h2, hl => by
    rw [List.mapM_cons, bind_assoc]
    obtain ⟨hp, hq, hu⟩ := hl i List.mem_cons_self
    refine tri_then E (tri_muxI E I m1 (p i) (q i) h1 hp hq) (fun _ => by grows) fun x hx => ?_
    refine tri_then E (tri_muxI E (x :: I) m2 (u i) x (List.mem_cons_of_mem _ h2) (List.mem_cons_of_mem _ hu)
      List.mem_cons_self) (fun _ => by grows) fun y hy => ?_
    refine tri_bind E (tri_selI m1 m2 p q u l (y :: x :: I) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)) fun j hj => by
        obtain ⟨a, b, c⟩ := hl j (List.mem_cons_of_mem _ hj)
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ c)⟩) fun ys => ?_
    refine tri_ret E _ fun _ _ ⟨hI, hlen, hv⟩ => ⟨fun z hz => ?_, by simp [hlen], fun j hj => ?_⟩
    · simp only [List.cons_append, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | hz | hz
      · exact hI _ (List.mem_append_right _ List.mem_cons_self)
      · exact hI z (List.mem_append_left _ hz)
      · exact hI z (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
    · cases j with
      | zero => simp only [List.getD_cons_zero, List.getElem_cons_zero]; rw [hy, hx]
      | succ j => simp only [List.getD_cons_succ, List.getElem_cons_succ]; exact hv j (by simpa using hj)

theorem tri_neqI (I xs ys : List Nat) (h : ∀ x ∈ xs ++ ys, x ∈ I) :
    Tri E (fun n _ => Ids I n) (neqWords xs ys) (fun b n _ => Ids (b :: I) n ∧
      ((E.w b).getLsbD 0 = false → ∀ p ∈ xs.zip ys, E.w p.1 = E.w p.2)) :=
  tri_conseq E (tri_frame E (tri_neqWords E xs ys) _ (fun _ _ _ _ h _ hI x hx => by have := hI x hx; omega :
    Mono fun n (_ : Nat) => Ids I n)) (fun n _ hI => ⟨fun x hx => hI x (h x hx), hI⟩)
    fun b n _ ⟨⟨hb, hv⟩, hI⟩ => ⟨fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hb
      · exact hI z hz, hv⟩

theorem tri_orAllI (I B : List Nat) (h : ∀ x ∈ B, x ∈ I) :
    Tri E (fun n _ => Ids I n) (orAll B) (fun r n _ => Ids (r :: I) n ∧
      ((E.w r).getLsbD 0 = false → ∀ x ∈ B, (E.w x).getLsbD 0 = false)) :=
  tri_conseq E (tri_frame E (TransparentOpeningField.tri_orAll_all E B) _ (fun _ _ _ _ h _ hI x hx => by
    have := hI x hx; omega : Mono fun n (_ : Nat) => Ids I n)) (fun n _ hI => ⟨fun x hx => hI x (h x hx), hI⟩)
    fun b n _ ⟨⟨hb, hv⟩, hI⟩ => ⟨fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hb
      · exact hI z hz, hv⟩

theorem tri_trapI (I : List Nat) (c : Nat) (hc : c ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.trapIf c) (fun _ n _ => Ids I n ∧ (E.w c).getLsbD 0 = false) :=
  tri_conseq E (tri_trapIf E _ c) (fun _ _ h => h) fun _ n _ ⟨hI, h⟩ => ⟨hI, h (hI c hc)⟩

theorem tri_callNextI (I : List Nat) (c k a0 a1 : Nat) (cs : List Nat) (hc : c ∈ I) (hk : k ∈ I) (h0 : a0 ∈ I)
    (h1 : a1 ∈ I) (hcs : ∀ x ∈ cs, x ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.callNext c k a0 a1 cs) (fun _ n _ => Ids I n ∧
      ((E.w c).getLsbD 0 = true → Called E (E.w k) (E.w a0) (E.w a1) (cs.map E.w))) :=
  tri_conseq E (tri_calledNext E _ (fun _ _ _ _ h _ hI x hx => by have := hI x hx; omega :
    Mono fun n (_ : Nat) => Ids I n) c k a0 a1 cs)
    (fun n _ hI => ⟨hI, hI c hc, hI k hk, hI a0 h0, hI a1 h1, fun x hx => hI x (hcs x hx)⟩) fun _ _ _ h => h

end Ids

/-! ## A climb lane -/

/-- The climb region's program: `climbSrc`'s body (`climbSrc_eq`). -/
def climbProg (rid tree : Nat) (st : QpStage) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let treeC ← SP.const (BitVec.ofNat 64 tree)
  let z ← SP.const 0#64
  let hp ← SP.arg0
  let tp ← SP.arg1
  let sp ← SP.carryIn 0
  let pQ ← SP.carryIn 1
  let pSib ← SP.carryIn 2
  let nsib ← SP.carryIn 3
  let lvl ← SP.carryIn 4
  let half ← SP.carryIn 5
  let h4 ← SP.shl hp 2
  let ha ← SP.add pQ h4
  let a ← readCells one ha 4
  let hp1 ← SP.addK hp 1#64
  let hasB ← SP.ltu hp1 tp
  let hb ← SP.addK ha 4#64
  let b ← readCells hasB hb 4
  let n := a.getD 0 z
  let n1 ← SP.xor n one
  let same ← SP.eq (b.getD 0 z) n1
  let merge ← SP.and hasB same
  let single ← SP.not merge
  let sOk ← SP.ltu sp nsib
  let nsOk ← SP.not sOk
  let badS1 ← SP.and single nsOk
  let sa ← idx3 pSib sp
  let s ← readCells single sa 3
  let odd ← SP.bit0 n
  let ad := (a.drop 1).take 6
  let bd := (b.drop 1).take 6
  let sd := s.take 6
  let l ← (List.range 6).mapM fun i => do
    let x ← SP.mux odd (sd.getD i z) (ad.getD i z)
    SP.mux merge (ad.getD i z) x
  let r ← (List.range 6).mapM fun i => do
    let x ← SP.mux odd (ad.getD i z) (sd.getD i z)
    SP.mux merge (bd.getD i z) x
  let on ← SP.shr n 1
  let upLvl ← SP.ltu on half
  let lvl1 ← SP.addK lvl 1#64
  let half2 ← SP.shr half 1
  let curLvl ← SP.mux upLvl lvl1 lvl
  let curHalf ← SP.mux upLvl half2 half
  let idx ← SP.sub on curHalf
  let out ← nodeHash48 treeC curLvl idx l r
  let t4 ← SP.shl tp 2
  let ta ← SP.add pQ t4
  let t ← readCells one ta 4
  let badT ← neqWords (t.take 7) (on :: out)
  let fin ← SP.eq on one
  let more ← SP.not fin
  let hpn ← SP.sub hp1 merge
  let spn ← SP.sub sp single
  let tp1 ← SP.addK tp 1#64
  let root ← streamDigest fin st.rootPos
  let badR ← neqWords root out
  let badN ← neqWords [spn] [nsib]
  let badF0 ← SP.or badR (if ck.sib then badN else z)
  let badF ← SP.and badF0 fin
  let bad ← orAll ([badS1, badF] ++ (if ck.climb then [badT] else []))
  SP.trapIf bad
  let rr ← SP.callNext more selfId hpn tp1 [spn, pQ, pSib, nsib, curLvl, curHalf]
  SP.mux more rr one

theorem climbSrc_eq (rid tree : Nat) (st : QpStage) (ck : QpChecks) :
    climbSrc rid tree st ck = SP.regionC rid s!"binpcs_climb{tree}" 1 6 (climbProg rid tree st ck) := rfl

/-- **What a climb lane establishes**, its head `hp = E.w 0`, its tail `tp = E.w 1`, its carried
sibling position, queue and sibling pointers, sibling count, level and half `E.w 2 .. E.w 7`: with
`n` the index of the queue item at `hp`, the item merges with the one at `hp + 1` when the queue
holds it and its index is `n xor 1`, and otherwise takes the next sibling, which exists; the queue
item at `tp` is the parent `n >>> 1` with the node hash of the pair at the current level and the
index's offset in it; when the parent is the root, its digest is the stage's root and every
sibling is consumed, and otherwise the next lane is called on the advanced head, tail, sibling
position, level and half. -/
def ClimbLane (E : Env) (rid tree rootPos : Nat) : Prop :=
  let H := E.heap
  let ha := E.w 3 + E.w 0 <<< 2
  let n := cellWord H ha 0
  let merge := decide ((E.w 0 + 1#64).toNat < (E.w 1).toNat) && decide (cellWord H (ha + 4#64) 0 = n ^^^ 1#64)
  let sa := E.w 4 + ((E.w 2 <<< 1) + E.w 2)
  let on := n >>> 1
  let up := decide (on.toNat < (E.w 7).toNat)
  let curLvl := if up then E.w 6 + 1#64 else E.w 6
  let curHalf := if up then E.w 7 >>> 1 else E.w 7
  let odd := n.getLsbD 0
  let lw : Nat → BitVec 64 := fun k =>
    if merge then cellWord H ha (1 + k) else if odd then cellWord H sa k else cellWord H ha (1 + k)
  let rw : Nat → BitVec 64 := fun k =>
    if merge then cellWord H (ha + 4#64) (1 + k) else if odd then cellWord H ha (1 + k) else cellWord H sa k
  let out := hashNode (BitVec.ofNat 64 tree).toNat curLvl.toNat (on - curHalf).toNat (dig6 lw) (dig6 rw)
  let ta := E.w 3 + E.w 1 <<< 2
  let spn := if merge then E.w 2 else E.w 2 + 1#64
  let hpn := if merge then E.w 0 + 2#64 else E.w 0 + 1#64
  (merge = false → (E.w 2).toNat < (E.w 5).toNat) ∧
  cellWord H ta 0 = on ∧ dig6 (fun k => cellWord H ta (1 + k)) = out ∧
  (on = 1#64 → dig6 (fun k => heapStream H 0#64 (rootPos + k)) = out ∧ spn = E.w 5) ∧
  (on ≠ 1#64 → Called E (BitVec.ofNat 64 rid) hpn (E.w 1 + 1#64) [spn, E.w 3, E.w 4, E.w 5, curLvl, curHalf])

theorem getD_mem_d {l : List Nat} {i : Nat} (d : Nat) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem maskOf_and (a b : Bool) : maskOf a &&& maskOf b = maskOf (a && b) := by cases a <;> cases b <;> rfl
theorem maskOf_or (a b : Bool) : maskOf a ||| maskOf b = maskOf (a || b) := by cases a <;> cases b <;> rfl
theorem maskOf_not (a : Bool) : ~~~maskOf a = maskOf (!a) := by cases a <;> rfl
theorem sub_maskOf (x : BitVec 64) (b : Bool) : x - maskOf b = if b then x + 1#64 else x := by
  cases b
  · simp [maskOf]
  · simp only [maskOf, ite_true]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_add]
    omega

theorem getD_d {l : List Nat} {m : Nat} (d : Nat) (h : m < l.length) : l.getD m d = l.getD m 0 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem dropTake_getD (a : List Nat) (k d : Nat) (hk : k < 6) (ha : 7 ≤ a.length) :
    ((a.drop 1).take 6).getD k d = a.getD (1 + k) 0 := by
  simp [List.getD_eq_getElem?_getD, hk, List.getElem?_eq_getElem (show k + 1 < a.length by omega), Nat.add_comm]

theorem take_getD (s : List Nat) (n k d : Nat) (hk : k < n) (hs : n ≤ s.length) : (s.take n).getD k d = s.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, hk, List.getElem?_eq_getElem (show k < s.length by omega)]

theorem zip_getD_mem (xs ys : List Nat) (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
    (xs.getD i 0, ys.getD i 0) ∈ xs.zip ys := by
  have h : i < (xs.zip ys).length := by simp; omega
  have := List.getElem_mem h
  rw [List.getElem_zip] at this
  simpa [List.getD_eq_getElem?_getD, hx, hy] using this

macro "gtac" : tactic => `(tactic| (grows <;> first
  | exact SpGrows.readCells_grows .. | exact SpGrows.neqWords_grows .. | exact SpGrows.orAll_grows ..
  | exact streamDigest_grows .. | exact nodeHash48_grows .. | exact TransparentOpeningField.idx3_grows ..
  | exact TransparentOpeningField.grows_callNext .. | exact SpGrows.grows_pure _))

set_option maxHeartbeats 4000000 in
/-- **A climb lane** (`climbProg`), over the real sponge, from its arguments and carried words
(value ids `0 .. 7`): `ClimbLane`. -/
theorem tri_climbProg (E : Env) (hE : E.sponge = PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F)
    (rid tree : Nat) (st : QpStage) :
    Tri E (fun n _ => Ids (List.range 8) n) (climbProg rid tree st {}) (fun _ _ _ => ClimbLane E rid tree st.rootPos) := by
  unfold climbProg
  simp only [show ({} : QpChecks).climb = true from rfl, ite_true]
  refine tri_then E (tri_constI E _ 1#64) (fun _ => by gtac) fun one h_one => ?_
  refine tri_then E (tri_constI E _ _) (fun _ => by gtac) fun selfId h_self => ?_
  refine tri_then E (tri_constI E _ _) (fun _ => by gtac) fun treeC h_tree => ?_
  refine tri_then E (tri_constI E _ 0#64) (fun _ => by gtac) fun z h_z => ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine tri_then E (tri_shiftI E _ 0 _ (by simp)) (fun _ => by gtac) fun h4 h_h4 => ?_
  refine tri_then E (tri_addI E _ (2 + 1) h4 (by simp) (by simp)) (fun _ => by gtac) fun ha h_ha => ?_
  refine tri_then E (tri_readCellsI E _ one ha 4 (by simp) (by simp)) (fun _ => by gtac) fun a ⟨h_al, h_a⟩ => ?_
  have ma : ∀ m < 8, a.getD m z ∈ a := fun m hm => getD_mem_d z (by omega)
  refine tri_then E (tri_addKI E _ 0 1#64 (by simp)) (fun _ => by gtac) fun hp1 h_hp1 => ?_
  refine tri_then E (tri_ltuI E _ hp1 1 (by simp) (by simp)) (fun _ => by gtac) fun hasB h_hasB => ?_
  refine tri_then E (tri_addKI E _ ha 4#64 (by simp)) (fun _ => by gtac) fun hb h_hb => ?_
  refine tri_then E (tri_readCellsI E _ hasB hb 4 (by simp) (by simp)) (fun _ => by gtac) fun b ⟨h_bl, h_b⟩ => ?_
  have mb : ∀ m < 8, b.getD m z ∈ b := fun m hm => getD_mem_d z (by omega)
  refine tri_then E (tri_xorI E _ (a.getD 0 z) one (by simp only [List.mem_cons, List.mem_append, ma 0 (by omega), true_or, or_true]) (by simp)) (fun _ => by gtac)
    fun n1 h_n1 => ?_
  refine tri_then E (tri_eqI E _ (b.getD 0 z) n1 (by simp only [List.mem_cons, List.mem_append, mb 0 (by omega), true_or, or_true]) (by simp)) (fun _ => by gtac)
    fun same h_same => ?_
  refine tri_then E (tri_andI E _ hasB same (by simp) (by simp)) (fun _ => by gtac) fun merge h_merge => ?_
  refine tri_then E (tri_notI E _ merge (by simp)) (fun _ => by gtac) fun single h_single => ?_
  refine tri_then E (tri_ltuI E _ (2 + 0) (2 + 3) (by simp) (by simp)) (fun _ => by gtac) fun sOk h_sOk => ?_
  refine tri_then E (tri_notI E _ sOk (by simp)) (fun _ => by gtac) fun nsOk h_nsOk => ?_
  refine tri_then E (tri_andI E _ single nsOk (by simp) (by simp)) (fun _ => by gtac) fun badS1 h_badS1 => ?_
  refine tri_then E (tri_idx3I E _ (2 + 2) (2 + 0) (by simp) (by simp)) (fun _ => by gtac) fun sa h_sa => ?_
  refine tri_then E (tri_readCellsI E _ single sa 3 (by simp) (by simp)) (fun _ => by gtac) fun s ⟨h_sl, h_s⟩ => ?_
  refine tri_then E (tri_bit0I E _ (a.getD 0 z) (by simp only [List.mem_cons, List.mem_append, ma 0 (by omega), true_or, or_true])) (fun _ => by gtac) fun odd h_odd => ?_
  have ms : ∀ i < 6, (s.take 6).getD i z ∈ s := fun i hi =>
    List.mem_of_mem_take (getD_mem_d z (by simp [h_sl]; omega))
  have mad : ∀ i < 6, ((a.drop 1).take 6).getD i z ∈ a := fun i hi =>
    List.mem_of_mem_drop (List.mem_of_mem_take (getD_mem_d z (by simp [h_al]; omega)))
  have mbd : ∀ i < 6, ((b.drop 1).take 6).getD i z ∈ b := fun i hi =>
    List.mem_of_mem_drop (List.mem_of_mem_take (getD_mem_d z (by simp [h_bl]; omega)))
  refine tri_then E (tri_selI E odd merge (fun i => (s.take 6).getD i z) (fun i => ((a.drop 1).take 6).getD i z)
    (fun i => ((a.drop 1).take 6).getD i z) (List.range 6) _ (by simp) (by simp) fun i hi =>
      ⟨by simp only [List.mem_cons, List.mem_append, true_or, or_true, ms i (List.mem_range.mp hi)], by simp only [List.mem_cons, List.mem_append, true_or, or_true, mad i (List.mem_range.mp hi)],
        by simp only [List.mem_cons, List.mem_append, true_or, or_true, mad i (List.mem_range.mp hi)]⟩) (fun _ => by gtac) fun l ⟨h_ll, h_l⟩ => ?_
  refine tri_then E (tri_selI E odd merge (fun i => ((a.drop 1).take 6).getD i z) (fun i => (s.take 6).getD i z)
    (fun i => ((b.drop 1).take 6).getD i z) (List.range 6) _ (by simp) (by simp) fun i hi =>
      ⟨by simp only [List.mem_cons, List.mem_append, true_or, or_true, mad i (List.mem_range.mp hi)], by simp only [List.mem_cons, List.mem_append, true_or, or_true, ms i (List.mem_range.mp hi)],
        by simp only [List.mem_cons, List.mem_append, true_or, or_true, mbd i (List.mem_range.mp hi)]⟩) (fun _ => by gtac) fun r ⟨h_rl, h_r⟩ => ?_
  refine tri_then E (tri_shiftI E _ (a.getD 0 z) _ (by simp only [List.mem_cons, List.mem_append, true_or, or_true, ma 0 (by omega)])) (fun _ => by gtac)
    fun on h_on => ?_
  refine tri_then E (tri_ltuI E _ on (2 + 5) (by simp) (by simp)) (fun _ => by gtac) fun upLvl h_up => ?_
  refine tri_then E (tri_addKI E _ (2 + 4) 1#64 (by simp)) (fun _ => by gtac) fun lvl1 h_lvl1 => ?_
  refine tri_then E (tri_shiftI E _ (2 + 5) _ (by simp)) (fun _ => by gtac) fun half2 h_half2 => ?_
  refine tri_then E (tri_muxI E _ upLvl lvl1 (2 + 4) (by simp) (by simp) (by simp)) (fun _ => by gtac)
    fun curLvl h_curLvl => ?_
  refine tri_then E (tri_muxI E _ upLvl half2 (2 + 5) (by simp) (by simp) (by simp)) (fun _ => by gtac)
    fun curHalf h_curHalf => ?_
  refine tri_then E (tri_subI E _ on curHalf (by simp) (by simp)) (fun _ => by gtac) fun idx h_idx => ?_
  refine tri_then E (tri_nodeHashI E _ treeC curLvl idx l r (by simpa using h_ll) (by simpa using h_rl) (by simp)
    (by simp) (by simp) (fun x hx => by simp only [List.mem_cons, List.mem_append, true_or, or_true, hx]) (fun x hx => by simp only [List.mem_cons, List.mem_append, true_or, or_true, hx]))
    (fun _ => by gtac) fun out ⟨h_outl, h_out⟩ => ?_
  refine tri_then E (tri_shiftI E _ 1 _ (by simp)) (fun _ => by gtac) fun t4 h_t4 => ?_
  refine tri_then E (tri_addI E _ (2 + 1) t4 (by simp) (by simp)) (fun _ => by gtac) fun ta h_ta => ?_
  refine tri_then E (tri_readCellsI E _ one ta 4 (by simp) (by simp)) (fun _ => by gtac) fun t ⟨h_tl, h_t⟩ => ?_
  refine tri_then E (tri_neqI E _ (t.take 7) (on :: out) fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · simp only [List.mem_cons, List.mem_append, true_or, or_true, List.mem_of_mem_take hx]
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · simp only [List.mem_cons, List.mem_append, true_or, or_true, hx]) (fun _ => by gtac) fun badT h_badT => ?_
  refine tri_then E (tri_eqI E _ on one (by simp) (by simp)) (fun _ => by gtac) fun fin h_fin => ?_
  refine tri_then E (tri_notI E _ fin (by simp)) (fun _ => by gtac) fun more h_more => ?_
  refine tri_then E (tri_subI E _ hp1 merge (by simp) (by simp)) (fun _ => by gtac) fun hpn h_hpn => ?_
  refine tri_then E (tri_subI E _ (2 + 0) single (by simp) (by simp)) (fun _ => by gtac) fun spn h_spn => ?_
  refine tri_then E (tri_addKI E _ 1 1#64 (by simp)) (fun _ => by gtac) fun tp1 h_tp1 => ?_
  refine tri_then E (tri_arenaWordsI E _ fin st.rootPos 6 (by simp)) (fun _ => by gtac) fun root ⟨h_rootl, h_root⟩ => ?_
  refine tri_then E (tri_neqI E _ root out fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · simp only [List.mem_cons, List.mem_append, true_or, or_true, hx]
      · simp only [List.mem_cons, List.mem_append, true_or, or_true, hx]) (fun _ => by gtac) fun badR h_badR => ?_
  refine tri_then E (tri_neqI E _ [spn] [2 + 3] fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp) (fun _ => by gtac) fun badN h_badN => ?_
  refine tri_then E (tri_orI E _ badR badN (by simp) (by simp)) (fun _ => by gtac) fun badF0 h_badF0 => ?_
  refine tri_then E (tri_andI E _ badF0 fin (by simp) (by simp)) (fun _ => by gtac) fun badF h_badF => ?_
  refine tri_then E (tri_orAllI E _ ([badS1, badF] ++ [badT]) fun x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl) | rfl <;> simp) (fun _ => by gtac) fun bad h_bad => ?_
  refine tri_then E (tri_trapI E _ bad (by simp)) (fun _ => by gtac) fun _ h_trap => ?_
  refine tri_then E (tri_callNextI E _ more selfId hpn tp1 [spn, 2 + 1, 2 + 2, 2 + 3, curLvl, curHalf] (by simp)
    (by simp) (by simp) (by simp) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (fun _ => by gtac) fun rr h_call => ?_
  have HL : ClimbLane E rid tree st.rootPos := by
    simp only [show (2 : Nat) + 0 = 2 from rfl, show (2 : Nat) + 1 = 3 from rfl, show (2 : Nat) + 2 = 4 from rfl,
      show (2 : Nat) + 3 = 5 from rfl, show (2 : Nat) + 4 = 6 from rfl, show (2 : Nat) + 5 = 7 from rfl] at *
    have hb1 : (E.w one).getLsbD 0 = true := by rw [h_one]; rfl
    have vha : E.w ha = E.w 3 + E.w 0 <<< 2 := by rw [h_ha, h_h4]; rfl
    have hA : ∀ m < 8, E.w (a.getD m z) = cellWord E.heap (E.w 3 + E.w 0 <<< 2) m := fun m hm => by
      rw [getD_d z (by omega), h_a hb1 m (by omega), vha]
    have hn : E.w (a.getD 0 z) = cellWord E.heap (E.w 3 + E.w 0 <<< 2) 0 := hA 0 (by omega)
    generalize hN : cellWord E.heap (E.w 3 + E.w 0 <<< 2) 0 = N at hn
    have hhasB : E.w hasB = maskOf (decide ((E.w 0 + 1#64).toNat < (E.w 1).toNat)) := by rw [h_hasB, h_hp1]
    generalize hHB : decide ((E.w 0 + 1#64).toNat < (E.w 1).toNat) = HB at hhasB
    have hB : HB = true → ∀ m < 8, E.w (b.getD m z) = cellWord E.heap (E.w 3 + E.w 0 <<< 2 + 4#64) m :=
      fun h m hm => by
        rw [getD_d z (by omega), h_b (by rw [hhasB, h]; rfl) m (by omega), h_hb, vha]
    let MB := HB && decide (cellWord E.heap (E.w 3 + E.w 0 <<< 2 + 4#64) 0 = N ^^^ 1#64)
    have hmerge : E.w merge = maskOf MB := by
      rw [h_merge, hhasB, h_same, h_n1, hn, h_one, maskOf_and]
      cases hc : HB
      · simp [MB, hc]
      · rw [hB hc 0 (by omega)]; simp [MB, hc]
    have hsingle : E.w single = maskOf (!MB) := by rw [h_single, hmerge, maskOf_not]
    have htrap := h_bad h_trap
    have bS1 := htrap badS1 (by simp)
    have bF := htrap badF (by simp)
    have bT := htrap badT (by simp)
    have hMB : MB = false → (E.w 2).toNat < (E.w 5).toNat := fun h => by
      rw [h_badS1, hsingle, h_nsOk, h_sOk, maskOf_not, maskOf_and, PanZk.Zkvm.TransparentReplay.maskOf_bit, h] at bS1
      simpa using bS1
    have hmb : (E.w merge).getLsbD 0 = MB := by rw [hmerge, PanZk.Zkvm.TransparentReplay.maskOf_bit]
    have hodd : (E.w odd).getLsbD 0 = N.getLsbD 0 := by rw [h_odd, hn, PanZk.Zkvm.TransparentReplay.maskOf_bit]
    have hS : MB = false → ∀ k < 6, E.w ((s.take 6).getD k z) = cellWord E.heap (E.w 4 + ((E.w 2 <<< 1) + E.w 2)) k :=
      fun h k hk => by
        rw [take_getD s 6 k z hk (by omega), h_s (by rw [hsingle, h]; rfl) k (by omega), h_sa]
    have hAD : ∀ k < 6, E.w (((a.drop 1).take 6).getD k z) = cellWord E.heap (E.w 3 + E.w 0 <<< 2) (1 + k) :=
      fun k hk => by rw [dropTake_getD a k z hk (by omega), ← getD_d z (by omega), hA (1 + k) (by omega)]
    have hBD : MB = true → ∀ k < 6, E.w (((b.drop 1).take 6).getD k z) =
        cellWord E.heap (E.w 3 + E.w 0 <<< 2 + 4#64) (1 + k) := fun h k hk => by
      have hHB : HB = true := by simp only [MB, Bool.and_eq_true] at h; exact h.1
      rw [dropTake_getD b k z hk (by omega), ← getD_d z (by omega), hB hHB (1 + k) (by omega)]
    have hL : ∀ k < 6, E.w (l.getD k 0) = if MB then cellWord E.heap (E.w 3 + E.w 0 <<< 2) (1 + k)
        else if N.getLsbD 0 then cellWord E.heap (E.w 4 + ((E.w 2 <<< 1) + E.w 2)) k
        else cellWord E.heap (E.w 3 + E.w 0 <<< 2) (1 + k) := fun k hk => by
      have := h_l k (by simp; omega)
      simp only [List.getElem_range] at this
      rw [this, hmb, hodd]
      cases hM : MB
      · simp only [Bool.false_eq_true, ite_false]
        rw [hS hM k hk, hAD k hk]
      · simp only [ite_true]; rw [hAD k hk]
    have hR : ∀ k < 6, E.w (r.getD k 0) = if MB then cellWord E.heap (E.w 3 + E.w 0 <<< 2 + 4#64) (1 + k)
        else if N.getLsbD 0 then cellWord E.heap (E.w 3 + E.w 0 <<< 2) (1 + k)
        else cellWord E.heap (E.w 4 + ((E.w 2 <<< 1) + E.w 2)) k := fun k hk => by
      have := h_r k (by simp; omega)
      simp only [List.getElem_range] at this
      rw [this, hmb, hodd]
      cases hM : MB
      · simp only [Bool.false_eq_true, ite_false]
        rw [hS hM k hk, hAD k hk]
      · simp only [ite_true]; rw [hBD hM k hk]
    have hon : E.w on = N >>> 1 := by rw [h_on, hn]; rfl
    have hcl : E.w curLvl = if decide ((N >>> 1).toNat < (E.w 7).toNat) then E.w 6 + 1#64 else E.w 6 := by
      rw [h_curLvl, h_up, hon, PanZk.Zkvm.TransparentReplay.maskOf_bit, h_lvl1]
    have hch : E.w curHalf = if decide ((N >>> 1).toNat < (E.w 7).toNat) then E.w 7 >>> 1 else E.w 7 := by
      rw [h_curHalf, h_up, hon, PanZk.Zkvm.TransparentReplay.maskOf_bit, h_half2]; rfl
    have hout := h_out hE
    rw [h_tree, hcl, h_idx, hon, hch, dig6_congr _ _ hL, dig6_congr _ _ hR] at hout
    have hT : ∀ m < 8, E.w (t.getD m 0) = cellWord E.heap (E.w 3 + E.w 1 <<< 2) m := fun m hm => by
      rw [h_t hb1 m (by omega), h_ta, h_t4]; rfl
    have hz := h_badT bT
    have hT0 : cellWord E.heap (E.w 3 + E.w 1 <<< 2) 0 = N >>> 1 := by
      have := hz _ (zip_getD_mem (t.take 7) (on :: out) 0 (by simp; omega) (by simp))
      rw [take_getD t 7 0 0 (by omega) (by omega), List.getD_cons_zero, hT 0 (by omega), hon] at this
      exact this
    have hT1 : ∀ k < 6, cellWord E.heap (E.w 3 + E.w 1 <<< 2) (1 + k) = E.w (out.getD k 0) := fun k hk => by
      have := hz _ (zip_getD_mem (t.take 7) (on :: out) (k + 1) (by simp; omega) (by simp; omega))
      rw [take_getD t 7 (k + 1) 0 (by omega) (by omega), List.getD_cons_succ, hT (k + 1) (by omega)] at this
      rw [Nat.add_comm]; exact this
    have hfin : E.w fin = maskOf (decide (N >>> 1 = 1#64)) := by rw [h_fin, hon, h_one]
    have hspn : E.w spn = if MB then E.w 2 else E.w 2 + 1#64 := by
      rw [h_spn, hsingle, sub_maskOf]; cases MB <;> rfl
    have hhpn : E.w hpn = if MB then E.w 0 + 2#64 else E.w 0 + 1#64 := by
      rw [h_hpn, hmerge, sub_maskOf, h_hp1]
      cases MB
      · rfl
      · simp only [ite_true]
        rw [BitVec.add_assoc]; rfl
    unfold ClimbLane
    simp only [hN, hHB]
    simp only [MB] at hMB hout hspn hhpn
    refine ⟨hMB, hT0, by rw [dig6_congr _ _ hT1]; exact hout, fun h1 => ?_, fun h1 => ?_⟩
    · have hfb : (E.w fin).getLsbD 0 = true := by
        rw [hfin, h1, PanZk.Zkvm.TransparentReplay.maskOf_bit]; rfl
      rw [h_badF, BitVec.getLsbD_and, hfb, Bool.and_true, h_badF0, BitVec.getLsbD_or, Bool.or_eq_false_iff] at bF
      have hzR := h_badR bF.1
      have hroot := h_root hfb
      refine ⟨?_, ?_⟩
      · rw [← hout]
        apply dig6_congr
        intro k hk
        rw [← hroot k hk]
        exact hzR _ (zip_getD_mem root out k (by omega) (by omega))
      · rw [← hspn]
        exact h_badN bF.2 (spn, 5) (by simp)
    · have hmb' : (E.w more).getLsbD 0 = true := by
        rw [h_more, hfin, maskOf_not, PanZk.Zkvm.TransparentReplay.maskOf_bit]; simpa using h1
      have hc := h_call hmb'
      simp only [List.map_cons, List.map_nil] at hc
      rw [h_self, hhpn, h_tp1, hspn, hcl, hch] at hc
      exact hc
  exact tri_conseq E (tri_grows E (SpGrows.grows_mux ..) (fun _ _ => True) fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ => trivial) fun _ _ _ _ => HL

#assert_std_axioms tri_then tri_op1 tri_eqI tri_addKI tri_idx3I tri_readCells_ids tri_readCellsI tri_arenaWordsI
  tri_permI tri_nodeHashI tri_selI tri_neqI tri_orAllI tri_trapI tri_callNextI climbSrc_eq sub_maskOf tri_climbProg

/-! ## Along the chain: the queue climb `qrun` -/

/-- Queue item `j`: the node index and the digest in the four cells from `pQ + 4 j`. -/
def itemAt (H : BitVec 64 → BitVec 64 × BitVec 64) (pQ : BitVec 64) (j : Nat) : Item :=
  ((cellWord H (pQ + BitVec.ofNat 64 (4 * j)) 0).toNat, dig6 fun k => cellWord H (pQ + BitVec.ofNat 64 (4 * j)) (1 + k))

/-- The queue from head `hp` to tail `tp`. -/
def climbQ (H : BitVec 64 → BitVec 64 × BitVec 64) (pQ : BitVec 64) (hp tp : Nat) : List Item :=
  (List.range (tp - hp)).map fun i => itemAt H pQ (hp + i)

/-- Sibling `j`: the digest in the three cells from `pSib + 3 j`. -/
def sibAt (H : BitVec 64 → BitVec 64 × BitVec 64) (pSib : BitVec 64) (j : Nat) : Bytes :=
  dig6 fun k => cellWord H (pSib + BitVec.ofNat 64 (3 * j)) k

/-- The siblings from position `sp` to the count `nsib`. -/
def sibsOf (H : BitVec 64 → BitVec 64 × BitVec 64) (pSib : BitVec 64) (sp nsib : Nat) : List Bytes :=
  (List.range (nsib - sp)).map fun i => sibAt H pSib (sp + i)

/-- The levels the queue's nodes still climb: the sum of their indices' logarithms. -/
def phi (Q : List Item) : Nat := (Q.map fun x => Nat.log2 x.1).sum

theorem climbQ_cons (H : BitVec 64 → BitVec 64 × BitVec 64) (pQ : BitVec 64) (hp tp : Nat) (h : hp < tp) :
    climbQ H pQ hp tp = itemAt H pQ hp :: climbQ H pQ (hp + 1) tp := by
  unfold climbQ
  rw [show tp - hp = (tp - (hp + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1; omega

theorem climbQ_snoc (H : BitVec 64 → BitVec 64 × BitVec 64) (pQ : BitVec 64) (hp tp : Nat) (h : hp ≤ tp) :
    climbQ H pQ hp (tp + 1) = climbQ H pQ hp tp ++ [itemAt H pQ tp] := by
  unfold climbQ
  rw [show tp + 1 - hp = (tp - hp) + 1 by omega, List.range_succ, List.map_append, List.map_singleton]
  congr 3; omega

theorem sibsOf_cons (H : BitVec 64 → BitVec 64 × BitVec 64) (pSib : BitVec 64) (sp nsib : Nat) (h : sp < nsib) :
    sibsOf H pSib sp nsib = sibAt H pSib sp :: sibsOf H pSib (sp + 1) nsib := by
  unfold sibsOf
  rw [show nsib - sp = (nsib - (sp + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1; omega

theorem sibsOf_nil (H : BitVec 64 → BitVec 64 × BitVec 64) (pSib : BitVec 64) (sp nsib : Nat) (h : nsib ≤ sp) :
    sibsOf H pSib sp nsib = [] := by
  simp [sibsOf, show nsib - sp = 0 by omega]

theorem phi_cons (x : Item) (Q : List Item) : phi (x :: Q) = Nat.log2 x.1 + phi Q := by
  simp [phi]

theorem phi_append (Q R : List Item) : phi (Q ++ R) = phi Q + phi R := by
  simp [phi, List.sum_append]

theorem log2_half (n : Nat) (h : 2 ≤ n) : Nat.log2 (n / 2) + 1 = Nat.log2 n := by
  rw [Nat.log2_def n]; simp [h]

theorem shl2_ofNat (x : BitVec 64) : x <<< 2 = BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

theorem idx3_ofNat (x : BitVec 64) : (x <<< 1) + x = BitVec.ofNat 64 (3 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]
  omega

theorem ofNat4_succ (j : Nat) : BitVec.ofNat 64 (4 * j) + 4#64 = BitVec.ofNat 64 (4 * (j + 1)) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]

/-- **What the chain gives a status-`0` lane** on head `a0`, tail `a1` and carried words `cs`: when the
queue from head to tail is nonempty, its node indices are at least `2` and at least the half, its
tail with its levels fits below `2 ^ 64`, and the level with the half below `2 ^ 63`, the queue climb
from the lane's level and half on the queue and the siblings from its position ends at the stage's
root with every sibling consumed. -/
def ClimbG (H : BitVec 64 → BitVec 64 × BitVec 64) (tree rootPos : Nat) (a0 a1 : BitVec 64)
    (cs : List (BitVec 64)) : Prop :=
  a0.toNat < a1.toNat →
  (∀ x ∈ climbQ H (cs.getD 1 0#64) a0.toNat a1.toNat, 2 ≤ x.1 ∧ (cs.getD 5 0#64).toNat ≤ x.1) →
  a1.toNat + phi (climbQ H (cs.getD 1 0#64) a0.toNat a1.toNat) < 2 ^ 64 →
  (cs.getD 4 0#64).toNat + (cs.getD 5 0#64).toNat < 2 ^ 63 →
  ∃ f, qrun tree f (cs.getD 4 0#64).toNat (cs.getD 5 0#64).toNat (climbQ H (cs.getD 1 0#64) a0.toNat a1.toNat)
    (sibsOf H (cs.getD 2 0#64) (cs.getD 0 0#64).toNat (cs.getD 3 0#64).toNat) =
      some (dig6 fun k => heapStream H 0#64 (rootPos + k), [])

theorem climb_close {tree lvl half cl ch : Nat} {Q rest : List Item} {S S' : List Bytes} {x : Item} {R : Bytes}
    (hstep : qstep tree lvl half Q S = some (rest, x, S', cl, ch)) (hfin : x.1 = 1 → x.2 = R ∧ S' = [])
    (hnext : x.1 ≠ 1 → ∃ f, qrun tree f cl ch (rest ++ [x]) S' = some (R, [])) :
    ∃ f, qrun tree f lvl half Q S = some (R, []) := by
  by_cases h1 : x.1 = 1
  · obtain ⟨h2, h3⟩ := hfin h1
    exact ⟨1, by simp [qrun, hstep, h1, h2, h3]⟩
  · obtain ⟨f, hf⟩ := hnext h1
    exact ⟨f + 1, by simp [qrun, hstep, h1, hf]⟩

theorem toNat_add_small (x : BitVec 64) (k : Nat) (h : x.toNat + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem climbQ_split (H : BitVec 64 → BitVec 64 × BitVec 64) (pQ : BitVec 64) (a b c : Nat) (hab : a ≤ b)
    (hbc : b ≤ c) : climbQ H pQ a c = climbQ H pQ a b ++ climbQ H pQ b c := by
  unfold climbQ
  rw [show c - a = (b - a) + (c - b) by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1; omega

theorem qstep_merge (tree lvl half n : Nat) (d e : Bytes) (r : List Item) (S : List Bytes) :
    qstep tree lvl half ((n, d) :: (n ^^^ 1, e) :: r) S =
      some (r, (n / 2, hashNode tree (if n / 2 < half then lvl + 1 else lvl)
        (n / 2 - if n / 2 < half then half / 2 else half) d e), S,
        if n / 2 < half then lvl + 1 else lvl, if n / 2 < half then half / 2 else half) := by
  simp only [qstep, beq_self_eq_true, ite_true]
  split <;> simp_all

theorem qstep_single (tree lvl half n : Nat) (d : Bytes) (r : List Item) (S : List Bytes)
    (hr : ∀ m e r', r = (m, e) :: r' → m ≠ n ^^^ 1) :
    qstep tree lvl half ((n, d) :: r) S =
      (climbOne tree (if n / 2 < half then lvl + 1 else lvl) (if n / 2 < half then half / 2 else half) n d S).map
        fun (x, s) => (r, x, s, if n / 2 < half then lvl + 1 else lvl, if n / 2 < half then half / 2 else half) := by
  cases r with
  | nil => simp only [qstep]; split <;> simp_all
  | cons y r' =>
    obtain ⟨m, e⟩ := y
    have hm : (m == n ^^^ 1) = false := by simpa using hr m e r' rfl
    simp only [qstep, hm, Bool.false_eq_true, ite_false]
    split <;> simp_all

theorem getLsbD0 (N : BitVec 64) : N.getLsbD 0 = decide (N.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]

set_option maxHeartbeats 4000000 in
/-- **One lane of the chain.** A lane's `ClimbLane`, and `ClimbG` of every lane it calls, give its
own `ClimbG`. -/
theorem climb_step (E : Env) (rid tree rootPos : Nat) (htree : tree < 2 ^ 64) (hL : ClimbLane E rid tree rootPos)
    (hIH : ∀ a0 a1 cs, Called E (BitVec.ofNat 64 rid) a0 a1 cs → ClimbG E.heap tree rootPos a0 a1 cs) :
    ClimbG E.heap tree rootPos (E.w 0) (E.w 1) [E.w 2, E.w 3, E.w 4, E.w 5, E.w 6, E.w 7] := by
  unfold ClimbG
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  intro hlt hQ hphi hlv
  unfold ClimbLane at hL
  dsimp only at hL
  generalize hNdef : cellWord E.heap (E.w 3 + E.w 0 <<< 2) 0 = N at hL
  obtain ⟨hS1, hT0, hT1, hroot, hnext⟩ := hL
  rw [climbQ_cons _ _ _ _ hlt] at hQ hphi ⊢
  have hitem : itemAt E.heap (E.w 3) (E.w 0).toNat =
      (N.toNat, dig6 fun k => cellWord E.heap (E.w 3 + E.w 0 <<< 2) (1 + k)) := by
    simp only [itemAt, ← shl2_ofNat, hNdef]
  rw [hitem] at hQ hphi ⊢
  have hn := hQ _ List.mem_cons_self
  simp only at hn
  rw [phi_cons] at hphi
  simp only at hphi
  have hlogn : 1 ≤ Nat.log2 N.toNat := by have := log2_half N.toNat hn.1; omega
  have htp : (E.w 1).toNat + 1 < 2 ^ 64 := by omega
  have hon : (N >>> 1).toNat = N.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hhalf2 : (E.w 7 >>> 1).toNat = (E.w 7).toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlvl1 : (E.w 6 + 1#64).toNat = (E.w 6).toNat + 1 := toNat_add_small _ 1 (by omega)
  let cl := if N.toNat / 2 < (E.w 7).toNat then (E.w 6).toNat + 1 else (E.w 6).toNat
  let ch := if N.toNat / 2 < (E.w 7).toNat then (E.w 7).toNat / 2 else (E.w 7).toNat
  have hcl : (if decide ((N >>> 1).toNat < (E.w 7).toNat) = true then E.w 6 + 1#64 else E.w 6).toNat = cl := by
    simp only [hon, cl, decide_eq_true_eq]; split <;> simp [hlvl1]
  have hchv : (if decide ((N >>> 1).toNat < (E.w 7).toNat) = true then E.w 7 >>> 1 else E.w 7).toNat = ch := by
    simp only [hon, ch, decide_eq_true_eq]; split <;> simp [hhalf2]
  have hch_le : ch ≤ N.toNat / 2 := by
    simp only [ch]; split
    · exact Nat.div_le_div_right hn.2
    · omega
  have hidx : (N >>> 1 - if decide ((N >>> 1).toNat < (E.w 7).toNat) = true then E.w 7 >>> 1 else E.w 7).toNat =
      N.toNat / 2 - ch := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hchv, hon]; exact hch_le), hchv, hon]
  have htreeN : (BitVec.ofNat 64 tree).toNat = tree := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htree]
  simp only [htreeN, hcl, hidx] at hT1 hroot
  generalize hMB : (decide ((E.w 0 + 1#64).toNat < (E.w 1).toNat) &&
      decide (cellWord E.heap (E.w 3 + E.w 0 <<< 2 + 4#64) 0 = N ^^^ 1#64)) = MB at hS1 hT1 hroot hnext
  have hhp1 : (E.w 0 + 1#64).toNat = (E.w 0).toNat + 1 := toNat_add_small _ 1 (by omega)
  have htp1 : (E.w 1 + 1#64).toNat = (E.w 1).toNat + 1 := toNat_add_small _ 1 htp
  have hhb : E.w 3 + E.w 0 <<< 2 + 4#64 = E.w 3 + BitVec.ofNat 64 (4 * ((E.w 0).toNat + 1)) := by
    rw [shl2_ofNat, BitVec.add_assoc, ofNat4_succ]
  have hta : E.w 3 + E.w 1 <<< 2 = E.w 3 + BitVec.ofNat 64 (4 * (E.w 1).toNat) := by rw [shl2_ofNat]
  have hsa : E.w 4 + (E.w 2 <<< 1 + E.w 2) = E.w 4 + BitVec.ofNat 64 (3 * (E.w 2).toNat) := by rw [idx3_ofNat]
  have hitemT : itemAt E.heap (E.w 3) (E.w 1).toNat =
      (N.toNat / 2, dig6 fun k => cellWord E.heap (E.w 3 + E.w 1 <<< 2) (1 + k)) := by
    simp only [itemAt, ← hta, hT0, hon]
  have hchh : ch ≤ (E.w 7).toNat := by simp only [ch]; split <;> omega
  have hclose : ∀ (hpnB spB : BitVec 64), (E.w 0).toNat + 1 ≤ hpnB.toNat → hpnB.toNat ≤ (E.w 1).toNat →
      N.toNat / 2 ≠ 1 →
      Called E (BitVec.ofNat 64 rid) hpnB (E.w 1 + 1#64) [spB, E.w 3, E.w 4, E.w 5,
        if decide ((N >>> 1).toNat < (E.w 7).toNat) = true then E.w 6 + 1#64 else E.w 6,
        if decide ((N >>> 1).toNat < (E.w 7).toNat) = true then E.w 7 >>> 1 else E.w 7] →
      ∃ f, qrun tree f cl ch (climbQ E.heap (E.w 3) hpnB.toNat (E.w 1).toNat ++
        [(N.toNat / 2, dig6 fun k => cellWord E.heap (E.w 3 + E.w 1 <<< 2) (1 + k))])
        (sibsOf E.heap (E.w 4) spB.toNat (E.w 5).toNat) = some (dig6 fun k => heapStream E.heap 0#64 (rootPos + k), []) := by
    intro hpnB spB h1 h2 h3 hc
    have G := hIH _ _ _ hc
    unfold ClimbG at G
    simp only [List.getD_cons_succ, List.getD_cons_zero] at G
    rw [htp1, climbQ_snoc _ _ _ _ h2, hitemT, hcl, hchv] at G
    have hsplit := climbQ_split E.heap (E.w 3) ((E.w 0).toNat + 1) hpnB.toNat (E.w 1).toNat h1 h2
    have hlh := log2_half N.toNat hn.1
    refine G (by omega) (fun x hx => ?_) ?_ ?_
    · rcases List.mem_append.mp hx with hx | hx
      · have := hQ x (List.mem_cons_of_mem _ (by rw [hsplit]; exact List.mem_append_right _ hx))
        exact ⟨this.1, by omega⟩
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨by omega, hch_le⟩
    · rw [phi_append, phi_cons, show phi [] = 0 from rfl]
      rw [hsplit, phi_append] at hphi
      simp only
      omega
    · simp only [cl, ch]; split <;> omega
  have hS0 : (E.w 2).toNat = (E.w 5).toNat → sibsOf E.heap (E.w 4) (E.w 2).toNat (E.w 5).toNat = [] :=
    fun h => sibsOf_nil _ _ _ _ (by omega)
  have hon1 : N.toNat / 2 = 1 → N >>> 1 = 1#64 := fun h => BitVec.eq_of_toNat_eq (by rw [hon, h]; rfl)
  have hon1' : N.toNat / 2 ≠ 1 → N >>> 1 ≠ 1#64 := fun h e => h (by rw [← hon, e]; rfl)
  -- a lone node: the next sibling
  have hsingle : MB = false → (∀ m e r', climbQ E.heap (E.w 3) ((E.w 0).toNat + 1) (E.w 1).toNat = (m, e) :: r' →
      m ≠ N.toNat ^^^ 1) → ∃ f, qrun tree f (E.w 6).toNat (E.w 7).toNat
        ((N.toNat, dig6 fun k => cellWord E.heap (E.w 3 + E.w 0 <<< 2) (1 + k)) ::
          climbQ E.heap (E.w 3) ((E.w 0).toNat + 1) (E.w 1).toNat)
        (sibsOf E.heap (E.w 4) (E.w 2).toNat (E.w 5).toNat) = some (dig6 fun k => heapStream E.heap 0#64 (rootPos + k), []) := by
    intro hF hr
    subst hF
    have hsp := hS1 rfl
    simp only [Bool.false_eq_true, ite_false] at hT1 hroot hnext
    let D := dig6 fun k => cellWord E.heap (E.w 3 + E.w 0 <<< 2) (1 + k)
    let sb := sibAt E.heap (E.w 4) (E.w 2).toNat
    let OUT := if N.toNat % 2 == 0 then hashNode tree cl (N.toNat / 2 - ch) D sb
      else hashNode tree cl (N.toNat / 2 - ch) sb D
    have hsel : hashNode tree cl (N.toNat / 2 - ch)
        (dig6 fun k => if N.getLsbD 0 = true then cellWord E.heap (E.w 4 + (E.w 2 <<< 1 + E.w 2)) k
          else cellWord E.heap (E.w 3 + E.w 0 <<< 2) (1 + k))
        (dig6 fun k => if N.getLsbD 0 = true then cellWord E.heap (E.w 3 + E.w 0 <<< 2) (1 + k)
          else cellWord E.heap (E.w 4 + (E.w 2 <<< 1 + E.w 2)) k) = OUT := by
      simp only [OUT, D, sb, sibAt, ← hsa, getLsbD0]
      by_cases hodd : N.toNat % 2 = 1
      · simp [hodd]
      · have h0 : N.toNat % 2 = 0 := by omega
        simp [hodd, h0]
    rw [hsel] at hT1 hroot
    have hsp1 : (E.w 2 + 1#64).toNat = (E.w 2).toNat + 1 := toNat_add_small _ 1 (by omega)
    rw [sibsOf_cons _ _ _ _ hsp]
    refine climb_close (rest := climbQ E.heap (E.w 3) ((E.w 0).toNat + 1) (E.w 1).toNat)
      (x := (N.toNat / 2, OUT)) (S' := sibsOf E.heap (E.w 4) ((E.w 2).toNat + 1) (E.w 5).toNat) (cl := cl) (ch := ch)
      ?_ (fun h1 => ?_) fun h1 => ?_
    · rw [qstep_single _ _ _ _ _ _ _ hr]
      simp [climbOne, OUT, cl, ch, D, sb]
    · obtain ⟨h2, h3⟩ := hroot (hon1 h1)
      refine ⟨h2.symm, sibsOf_nil _ _ _ _ ?_⟩
      have := congrArg BitVec.toNat h3
      rw [hsp1] at this; omega
    · have := hclose (E.w 0 + 1#64) (E.w 2 + 1#64) (by omega) (by omega) h1 (hnext (hon1' h1))
      rw [hhp1, hsp1, hT1] at this
      exact this
  by_cases hB : (E.w 0).toNat + 1 < (E.w 1).toNat
  · have hc2 := climbQ_cons E.heap (E.w 3) _ _ hB
    have hit1 : itemAt E.heap (E.w 3) ((E.w 0).toNat + 1) =
        ((cellWord E.heap (E.w 3 + BitVec.ofNat 64 (4 * ((E.w 0).toNat + 1))) 0).toNat,
          dig6 fun k => cellWord E.heap (E.w 3 + BitVec.ofNat 64 (4 * ((E.w 0).toNat + 1))) (1 + k)) := rfl
    by_cases hm : (cellWord E.heap (E.w 3 + BitVec.ofNat 64 (4 * ((E.w 0).toNat + 1))) 0).toNat = N.toNat ^^^ 1
    · have hMBt : MB = true := by
        rw [← hMB, hhp1, hhb]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hB, BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_xor, hm]; rfl)⟩
      subst hMBt
      simp only [ite_true] at hT1 hroot hnext
      rw [hhb] at hT1 hroot
      rw [hc2, hit1, hm]
      have hhp2 : (E.w 0 + 2#64).toNat = (E.w 0).toNat + 2 := toNat_add_small _ 2 (by omega)
      refine climb_close (qstep_merge tree (E.w 6).toNat (E.w 7).toNat N.toNat _ _ _ _) (fun h1 => ?_) fun h1 => ?_
      · obtain ⟨h2, h3⟩ := hroot (hon1 h1)
        exact ⟨h2.symm, hS0 (congrArg BitVec.toNat h3)⟩
      · have := hclose (E.w 0 + 2#64) (E.w 2) (by omega) (by omega) h1 (hnext (hon1' h1))
        rw [hhp2, hT1] at this
        exact this
    · refine hsingle ?_ fun m e r' h => ?_
      · rw [← hMB, hhp1, hhb]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact Or.inr fun h => hm (by rw [h, BitVec.toNat_xor]; rfl)
      · rw [hc2, hit1] at h
        simp only [List.cons.injEq, Prod.mk.injEq] at h
        rw [← h.1.1]; exact hm
  · refine hsingle ?_ fun m e r' h => ?_
    · rw [← hMB, hhp1]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact Or.inl hB
    · simp [climbQ, show (E.w 1).toNat - ((E.w 0).toNat + 1) = 0 by omega] at h

attribute [local irreducible] SP.regionC in
/-- **The climb chain.** In a book whose sources with the id `rid` are the climb region of stage
`tree`, every status-`0` record of it meets `ClimbG`: along its calls of the next lane
(`SpTri.region_ind`), each lane's run gives `ClimbLane` (`tri_climbProg`) and so `ClimbG` from the
lane it calls (`climb_step`). -/
theorem climb_chain (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (rid tree : Nat) (st : QpStage)
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 rid → src = climbSrc rid tree st {})
    (htree : tree < 2 ^ 64) :
    ∀ r : SRec, BookSem b heap (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) r → r.region = BitVec.ofNat 64 rid →
      r.status = 0#64 → ClimbG heap tree st.rootPos r.arg0 r.arg1 r.carry := by
  refine region_ind b heap _ rid s!"binpcs_climb{tree}" 1 6 (climbProg rid tree st {})
    (fun src hs hid => (hsrc src hs hid).trans (climbSrc_eq _ _ _ _)) _ ?_
  intro r _ _ hcl E hE1 hE2 _ _ hIH htri
  let Hin : Prop := ∀ i < 2 + 6, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64
  obtain ⟨_, _, _, ⟨hlane, hin⟩, -⟩ := htri (fun n _ => Ids (List.range 8) n ∧ Hin)
    (fun _ _ _ => ClimbLane E rid tree st.rootPos ∧ Hin)
    (tri_frame E (tri_climbProg E hE2 rid tree st) (fun _ _ => Hin) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨fun x hx => List.mem_range.mp hx, hin⟩
  have hc := climb_step E rid tree st.rootPos htree hlane fun a0 a1 cs ⟨f, rep, hmem, hst0⟩ => by
    have := hIH _ _ _ _ _ _ hmem rfl hst0
    rw [hE1]; exact this
  rw [hE1] at hc
  have hcarry : [E.w 2, E.w 3, E.w 4, E.w 5, E.w 6, E.w 7] = r.carry := by
    apply List.ext_getElem (by simp [hcl])
    intro i h1 h2
    have hi : i < 6 := by simpa using h1
    have := hin (2 + i) (by omega)
    rw [getD_append_ge _ _ _ _ (by simp), show 2 + i - [r.arg0, r.arg1].length = i by simp,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
    rw [← this]
    obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    all_goals rfl
  rw [hin 0 (by omega), hin 1 (by omega), hcarry] at hc
  exact hc

open Dsig.Spine.BinPcsVerify (increasing rootFromOpening) in
theorem increasing_lt : ∀ (a : Nat) (l : List Nat), increasing (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, _, h => absurd h List.not_mem_nil
  | a, b :: l, h, x, hx => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (increasing_lt b l h.2 x hx)

open Dsig.Spine.BinPcsVerify (increasing) in
theorem increasing_length (B : Nat) : ∀ (l : List Nat) (lo : Nat), lo ≤ B → increasing l = true →
    (∀ x ∈ l, lo ≤ x ∧ x < B) → l.length + lo ≤ B
  | [], lo, hlo, _, _ => by simpa using hlo
  | a :: l, lo, _, hinc, hb => by
    have ha := hb a List.mem_cons_self
    have hl : increasing l = true := by
      cases l with
      | nil => simp [increasing]
      | cons b l => simp only [increasing, Bool.and_eq_true] at hinc; exact hinc.2
    have := increasing_length B l (a + 1) (by omega) hl fun x hx =>
      ⟨increasing_lt a l hinc x hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩
    simp only [List.length_cons]; omega

theorem climbQ_length (H : BitVec 64 → BitVec 64 × BitVec 64) (pQ : BitVec 64) (a b : Nat) :
    (climbQ H pQ a b).length = b - a := by simp [climbQ]

theorem phi_leaves (h : Nat) : ∀ (leaves : List Item), (∀ x ∈ leaves, x.1 < 2 ^ h) →
    phi (leaves.map fun (i, d) => (2 ^ h + i, d)) = leaves.length * h
  | [], _ => by simp [phi]
  | x :: l, hl => by
    rw [List.map_cons, phi_cons, phi_leaves h l fun y hy => hl y (List.mem_cons_of_mem _ hy), List.length_cons,
      Nat.succ_mul]
    have hx := hl x List.mem_cons_self
    have : Nat.log2 (2 ^ h + x.1) = h :=
      (Nat.log2_eq_iff (by have := Nat.two_pow_pos h; omega)).mpr ⟨by omega, by rw [Nat.pow_succ]; omega⟩
    simp only [this]; omega

open Dsig.Spine.BinPcsVerify (increasing rootFromOpening) in
/-- **A stage's climb chain reaches its root.** A status-`0` lane of the climb chain on head `0`,
tail `K`, sibling position `0`, level `1` and half `2 ^ (h - 1)` (`ClimbG`), whose queue holds the
leaves `(2 ^ h + q, d)` of nonempty, increasing positions `q < 2 ^ h` for a tree of height `h` in
`1 .. 56`, makes `rootFromOpening` of the leaves and the siblings the stage's root
(`qrun_iff_rootFromOpening`). -/
theorem climb_root (heap : BitVec 64 → BitVec 64 × BitVec 64) (tree h rootPos K : Nat) (pQ pSib nsib : BitVec 64)
    (leaves : List Item)
    (hG : ClimbG heap tree rootPos 0#64 (BitVec.ofNat 64 K) [0#64, pQ, pSib, nsib, 1#64, BitVec.ofNat 64 (2 ^ (h - 1))])
    (h0 : 0 < h) (h56 : h ≤ 56) (hQ : climbQ heap pQ 0 K = leaves.map fun (i, d) => (2 ^ h + i, d))
    (hne : leaves ≠ []) (hinc : increasing (leaves.map (·.1)) = true) (hlt : ∀ x ∈ leaves, x.1 < 2 ^ h) :
    rootFromOpening tree h leaves (sibsOf heap pSib 0 nsib.toNat) =
      some (dig6 fun k => heapStream heap 0#64 (rootPos + k)) := by
  have hKl : K = leaves.length := by
    have := congrArg List.length hQ
    rw [climbQ_length, List.length_map] at this; omega
  have hlen := increasing_length (2 ^ h) (leaves.map (·.1)) 0 (Nat.zero_le _) hinc fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨Nat.zero_le _, hlt y hy⟩
  rw [List.length_map] at hlen
  have hh : 2 ^ h ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) h56
  have hh1 : 2 ^ (h - 1) ≤ 2 ^ 55 := Nat.pow_le_pow_right (by decide) (by omega : h - 1 ≤ 55)
  have hK64 : K < 2 ^ 64 := by omega
  unfold ClimbG at hG
  simp only [List.getD_cons_succ, List.getD_cons_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK64,
    Nat.mod_eq_of_lt (show 2 ^ (h - 1) < 2 ^ 64 by omega)] at hG
  rw [hQ] at hG
  have hphi := phi_leaves h leaves hlt
  have hlpos : 0 < leaves.length := List.length_pos_iff.mpr hne
  obtain ⟨f, hf⟩ := hG (by simp; omega)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have h2 : 2 ≤ 2 ^ h := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) h0; simpa using this
      have h3 : 2 ^ (h - 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
      simp only; omega)
    (by
      rw [hphi, ← hKl]
      have : K * h ≤ 2 ^ 56 * 56 := Nat.mul_le_mul (by omega) h56
      omega)
    (by simp; omega)
  simp only [show (0 : Nat) % 2 ^ 64 = 0 from rfl, show (1 : Nat) % 2 ^ 64 = 1 from rfl] at hf
  exact (qrun_iff_rootFromOpening tree h h0 (by omega) leaves _ _ hne hinc hlt).mp ⟨f, hf⟩

/-! ## The stages' climb chains, from the derivation -/

theorem flatMap_two_odd {α β : Type} (f g : α → β) : ∀ (l : List α) (i : Nat) (hi : i < l.length),
    (l.flatMap fun a => [f a, g a])[2 * i + 1]? = some (g l[i])
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: l, 0, _ => rfl
  | a :: l, i + 1, hi => by
    rw [List.flatMap_cons, show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega,
      List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel]
    exact flatMap_two_odd f g l i (by simpa using hi)

open PanZk.Zkvm.TransparentOpening (openingBook openingPlan) in
/-- The opening's source after the entry, transcript chain, query list and stage `s`'s leaf chain is
stage `s`'s climb chain. -/
theorem openingBook_climb (r : Dsig.ConcreteSecurity.BinPcsPlan.Row) (desc : List Nat) (o s : Nat)
    (hs : s < r.folds.length) :
    (openingBook r desc o).srcs[4 + 2 * s]? =
      some (climbSrc (o + 4 + 2 * s) s ((qpStages r (openingPlan r)).getD s default) {}) := by
  unfold openingBook
  show (List.set _ 0 _)[_]? = _
  rw [List.getElem?_set_ne (by omega)]
  unfold SemVmQueryPhase.vpBook
  simp only [show (openingPlan r).encoding = .merged from rfl]
  have hl : s < (qpStages r (openingPlan r)).zipIdx.length := by
    rw [List.length_zipIdx, TransparentOpeningEntry.qpStages_length]; exact hs
  rw [List.append_assoc, List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by
    rw [TransparentOpeningEntry.flatMap_two_length]; simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil, show 4 + 2 * s - (0 + 1 + 1 + 1) = 2 * s + 1 by omega]
  rw [flatMap_two_odd _ _ _ s hl]
  simp [List.getElem_zipIdx, List.getD_eq_getElem?_getD, show s < (qpStages r (openingPlan r)).length by
    rw [TransparentOpeningEntry.qpStages_length]; exact hs]

open PanZk.Zkvm.TransparentOpening (openingBook openingPlan bindProg bindPairs stateWord rootWord claimWord) in
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions) in
open PanZk.Zkvm.TransparentOpeningQuery (StageCall hv opening_stages) in
/-- **Every stage's climb chain, from the derivation.** For the book the emitter writes, in an
accepted run over the real sponge, the opening's entry makes every stage's calls (`StageCall`, with
`Ks` the counts the leaf chains return, `Ks 0` the count at `kCell`), and the first lane of stage
`s`'s climb chain, on head `0`, tail `Ks s`, sibling position `0`, the header's queue pointer,
sibling pointer and sibling count, level `1` and half `2 ^ (h - 1)`, meets `ClimbG`
(`climb_chain`). Hypotheses as `TransparentOpeningEntry.opening_chain`'s. -/
theorem opening_climbs (steps : List Step) (calls : List (Nat × Bool)) (op : Opening)
    (r : Dsig.ConcreteSecurity.BinPcsPlan.Row) (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    ∃ Ks : Nat → BitVec 64, Ks 0 = (heap (BitVec.ofNat 64 (openingPlan r).arena.kCell)).1 ∧
      ∀ s < r.folds.length, StageCall heap
        (fun k a0 a1 cs => ∃ f ret fuel, BookSem (book steps calls op) heap
          (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) ⟨k, a0, a1, f, ret, fuel, 0#64, cs⟩)
        (fun k a0 a1 cs ret => ∃ f fuel, BookSem (book steps calls op) heap
          (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) ⟨k, a0, a1, f, ret, fuel, 0#64, cs⟩)
        (openingPlan r).arena (qpStages r (openingPlan r)) (4 + nRegions steps)
        (heap (BitVec.ofNat 64 (qpHdr (openingPlan r).arena + 4 * r.folds.length))).2 Ks s ∧
      ClimbG heap s ((qpStages r (openingPlan r)).getD s default).rootPos 0#64 (Ks s)
        [0#64, hv heap (openingPlan r).arena s 5, hv heap (openingPlan r).arena s 3, hv heap (openingPlan r).arena s 2,
          1#64, BitVec.ofNat 64 (2 ^ (((qpStages r (openingPlan r)).getD s default).h - 1))] := by
  obtain ⟨-, -, -, -, -, -, -, -, hoc, hsize, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc hsize
  obtain ⟨-, -, -, hids⟩ := TransparentOpeningEntry.openingChecked_facts _ _ _ _ hoc
  have hb := TransparentOpeningEntry.book_opening_at steps calls op (by rw [hop]; exact hids) (by rw [hop]; exact hsize)
  obtain ⟨Ks, hK0, hst⟩ := opening_stages steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel hstatus
  refine ⟨Ks, hK0, fun s hs => ⟨hst s hs, ?_⟩⟩
  obtain ⟨-, -, f, ret, fuel, hrec⟩ := hst s hs
  have e := openingBook_climb r desc (4 + nRegions steps) s hs
  rw [List.getElem?_eq_some_iff] at e
  obtain ⟨hlt, e⟩ := e
  have hsrc : ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId =
      BitVec.ofNat 64 (4 + nRegions steps + 4 + 2 * s) →
      src = climbSrc (4 + nRegions steps + 4 + 2 * s) s ((qpStages r (openingPlan r)).getD s default) {} :=
    fun src hs' hid => by
      have := hb (4 + 2 * s) (by rw [hop]; exact hlt) src hs'
        (by rw [show 4 + nRegions steps + (4 + 2 * s) = 4 + nRegions steps + 4 + 2 * s by omega]; exact hid)
      rw [this]
      simp only [hop]
      rw [e]
  have hs64 : s < 2 ^ 64 := by simp only at hsize; omega
  exact climb_chain _ heap _ s _ hsrc hs64 _ hrec rfl rfl

/-- The siblings the climb reads are the opening's siblings as `arenaProof` reads them
(`TransparentOpeningSound.stageOpening`): digest `i` at the word `2 (pSib + 3 i)`. -/
theorem sibsOf_eq (heap : BitVec 64 → BitVec 64 × BitVec 64) (pSib nsib : BitVec 64) :
    sibsOf heap pSib 0 nsib.toNat = (List.range nsib.toNat).map fun i =>
      TransparentOpeningSound.digestW (heapStream heap 0#64) (2 * (pSib.toNat + 3 * i)) := by
  unfold sibsOf
  simp only [Nat.sub_zero, Nat.zero_add]
  apply List.map_congr_left
  intro i _
  unfold sibAt TransparentOpeningSound.digestW dig6
  apply TransparentOpeningSound.flatMap_congr
  intro k _
  rw [← SemVmTranscript.cellWord_ofNat, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

open PanZk.Zkvm.TransparentOpening (openingBook openingPlan bindProg bindPairs stateWord rootWord claimWord) in
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions) in
open PanZk.Zkvm.TransparentOpeningQuery (StageCall hv) in
open Dsig.Spine.BinPcsVerify (increasing rootFromOpening) in
/-- **Every stage's opening reaches its root, given its queue.** For the book the emitter writes, in
an accepted run over the real sponge, with `Ks` the counts the leaf chains return (`StageCall`):
for every stage `s` (height `h`, root at `rootPos`), whenever the `Ks s` items of its queue are
leaves `(2 ^ h + q, d)` of nonempty, increasing positions `q < 2 ^ h`, `rootFromOpening` of the
leaves and the stage's siblings as `arenaProof` reads them is the root digest at `rootPos`
(`opening_climbs`, `climb_root`, `sibsOf_eq`). The queue's contents are what the stage's leaf
chain checks. Hypotheses as `TransparentOpeningEntry.opening_chain`'s. -/
theorem opening_roots (steps : List Step) (calls : List (Nat × Bool)) (op : Opening)
    (r : Dsig.ConcreteSecurity.BinPcsPlan.Row) (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    ∃ Ks : Nat → BitVec 64, Ks 0 = (heap (BitVec.ofNat 64 (openingPlan r).arena.kCell)).1 ∧
      ∀ s < r.folds.length, StageCall heap
        (fun k a0 a1 cs => ∃ f ret fuel, BookSem (book steps calls op) heap
          (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) ⟨k, a0, a1, f, ret, fuel, 0#64, cs⟩)
        (fun k a0 a1 cs ret => ∃ f fuel, BookSem (book steps calls op) heap
          (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) ⟨k, a0, a1, f, ret, fuel, 0#64, cs⟩)
        (openingPlan r).arena (qpStages r (openingPlan r)) (4 + nRegions steps)
        (heap (BitVec.ofNat 64 (qpHdr (openingPlan r).arena + 4 * r.folds.length))).2 Ks s ∧
      ∀ leaves : List Item,
        climbQ heap (hv heap (openingPlan r).arena s 5) 0 (Ks s).toNat =
          leaves.map (fun (i, d) => (2 ^ ((qpStages r (openingPlan r)).getD s default).h + i, d)) →
        leaves ≠ [] → increasing (leaves.map (·.1)) = true →
        (∀ x ∈ leaves, x.1 < 2 ^ ((qpStages r (openingPlan r)).getD s default).h) →
        rootFromOpening s ((qpStages r (openingPlan r)).getD s default).h leaves
          ((List.range (hv heap (openingPlan r).arena s 2).toNat).map fun i =>
            TransparentOpeningSound.digestW (heapStream heap 0#64) (2 * ((hv heap (openingPlan r).arena s 3).toNat + 3 * i))) =
          some (TransparentOpeningSound.digestW (heapStream heap 0#64) ((qpStages r (openingPlan r)).getD s default).rootPos) := by
  obtain ⟨-, -, -, hh, -⟩ := TransparentOpeningQuery.queryChecked_facts _ _
    (TransparentOpeningQuery.opening_queryChecked steps calls op r desc rootPos claimOff hop hchk)
  obtain ⟨Ks, hK0, hst⟩ := opening_climbs steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel hstatus
  refine ⟨Ks, hK0, fun s hs => ⟨(hst s hs).1, fun leaves hq hne hinc hlt => ?_⟩⟩
  have hmem : (qpStages r (openingPlan r)).getD s default ∈ qpStages r (openingPlan r) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      rw [TransparentOpeningEntry.qpStages_length]; exact hs)]
    exact List.getElem_mem _
  obtain ⟨h1, h56⟩ := hh _ hmem
  have hG := (hst s hs).2
  rw [(by simp : Ks s = BitVec.ofNat 64 (Ks s).toNat)] at hG
  rw [← sibsOf_eq]
  exact climb_root heap s _ _ (Ks s).toNat _ _ _ leaves hG (by omega) h56 hq hne hinc hlt

#assert_std_axioms flatMap_two_odd openingBook_climb opening_climbs sibsOf_eq opening_roots

#assert_std_axioms increasing_lt increasing_length climbQ_length phi_leaves climb_root climb_chain climb_close toNat_add_small climbQ_split qstep_merge qstep_single getLsbD0 climb_step climbQ_cons climbQ_snoc sibsOf_cons sibsOf_nil phi_cons phi_append log2_half shl2_ofNat
  idx3_ofNat ofNat4_succ

end PanZk.Zkvm.TransparentOpeningClimb
