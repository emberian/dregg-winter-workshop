-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryFrameSound
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramWords
import PanZk.Zkvm.ProofFission.Lane

/-!
# Whole-book soundness of the shared directory, edit, and credential door books

Proves end-to-end `BookSem` soundness for all four emitted books in
`SolanaSquaredDirectoryLeg.lean` (`directory_seal`, `directory_edit`,
`credential_scoped`, `credential_trade`), closing the bridge between the
executable SemVM regions and the abstract frame / tag-tree / receiver theorems
in `SolanaSquaredDirectoryFrameSound.lean` and establishing `Frame.AskedIn`,
`EntersTag`, and `Answers` directly from `BookSem`:

* `rows_bwp`: `Mosaic.rows c w` enforces every `SlabAndRow.Sat` and
  `SlabMul64Row.Sat` constraint of `c` on the wire trace `fun i => V (w i).id`.
* `resultM_bwp`: `resultM` emits `post` and the exact 17-word `Closing.boundProg`
  output spine `[0, 0, 0] ++ tx ++ [nonce, slot] ++ key ++ inst`.
* `entryM_bwp` and `book_run`: every accepted run of `book k` from `entryId k`
  binds the immutable configuration, opens the pre-frame (`Frame.AskedIn`),
  updates the target component (`directory` or `doors`), preserves the sibling
  components, emits the exact 17-word bound-lane spine, and for `k ≠ .seal`
  proves a non-zero receiver pin (`editPin` or `gatePin`), `0 < base`, and
  `Answers` for a real `BookSem (book k)` transparent child verifier call.
* `book_opens_frame`, `book_scoped_enters_tag`, `book_nonseal_answers`: direct
  top-level conclusions establishing `Frame.AskedIn`, `EntersTag`, and `Answers`
  from `BookSem`.
* `book_receiver_proof`: composes `book_nonseal_answers` with `receiver_proof`
  to extract a real `TransparentMachine.IsProof` of the pinned receiver
  descriptor (or a name collision).
* `scopedBook_credential_step`: composes `book_run (k := .scoped)` directly
  with `credential_step` into a `CredentialLedger.Step` preserving `Tracks`.
* `#tooth` skip-proof / zero-pin refusal theorem for `.edit`, `.scoped`, `.trade`.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryFrame

open Dsig.Compiler.SlabCircuit
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.Closing (meets_of_bwp regionC_id)
open PanZk.Zkvm.ObliviousDirectoryAccount
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentMachine (IsMachine has_of machineBook ids describes nameOf readBy Child IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## Helpers: array lookup bounds, shift, `Mosaic.rows`, `Mosaic.constantKey`, `resultM` -/

private theorem arrayGetD_lt {l : List Wire} {z : Wire} {n : Nat}
    (hl : ∀ u ∈ l, u.id < n) (hz : z.id < n) (i : Nat) :
    (l.toArray[i]?.getD z).id < n := by
  have hq : l.toArray[i]? = l[i]? := by simp
  rw [hq]
  cases h : l[i]? with
  | none => exact hz
  | some u => exact hl u (List.mem_of_getElem? h)

private theorem dw_array_lt {f : Nat → Wire} {n : Nat} (hf : ∀ i, (f i).id < n) (i : Nat) :
    (⟨f i, f (i + 1), f (i + 2), f (i + 3)⟩ : DW).Lt n :=
  ⟨hf i, hf (i + 1), hf (i + 2), hf (i + 3)⟩

private theorem dw_rep_lt {z : Wire} {n : Nat} (hz : z.id < n) : (⟨z, z, z, z⟩ : DW).Lt n :=
  ⟨hz, hz, hz, hz⟩

private theorem dwAt_lt {k n : Nat} (hk : k + 3 < n) : (dwAt k).Lt n :=
  ⟨by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega⟩

private theorem wp_shiftW {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a : Wire} (op : WordCompile.ShiftOp) (ha : a.id < n) :
    SemWP V g gVal n es (emitW .u64 (.shift a.id op)) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = op.eval (V a.id)) := ⟨by
  intro hlen _ _ hAg _
  let es' := es.push (op.eval (es.v a.id))
  change Agree V es' at hAg
  have hext : es.Extends es' := ⟨[_], rfl⟩
  have hva : es.v a.id = V a.id := ((Agree.of_extends hext hAg) a.id (by rw [hlen]; exact ha)).symm
  have hv : V n = op.eval (es.v a.id) := by
    have h := hAg n (by simp [es', ESt.push, ESt.pushAll, hlen])
    have hget : es'.v n = op.eval (es.v a.id) := by
      simp [es', ESt.push, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD, hlen]
    exact h.trans hget
  rw [hva] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

private theorem neZeroD_cont_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {x z : DW} (hx : x.Lt n) (hz : z.Lt n) {α : Type} {cont : SemM α} {P : α → Nat → ESt → Prop}
    (hcont : ∀ m es', n ≤ m → x.v V ≠ z.v V → SemBWP mem sponge C V g true m es' cont P) :
    SemBWP mem sponge C V g true n es (do requireW (← ~w (← eqD x z)); cont) P := by
  refine SemBWP.step (eqD_bwp hx hz) ?_
  intro eq n₁ _ _ ⟨l₁, heq, hveq⟩
  refine (SemBWP.of_semWP (wp_notW heq)).step ?_
  intro ne n₂ _ _ ⟨l₂, hne, _, hvne⟩
  refine (SemBWP.of_semWP (wp_requireW hne)).step ?_
  intro _ m es' _ ⟨l₃, _, hok⟩
  refine hcont m es' (by omega) (fun h => ?_)
  have h1 := hok rfl
  rw [hvne, BitVec.getLsbD_not] at h1
  simp only [show (0 : Nat) < 64 by decide, decide_true, Bool.true_and, hveq, h,
    Bool.not_true] at h1
  cases h1

private theorem linear_loop_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} (w : Nat → Wire) :
    ∀ (terms : List (Nat × SlabShiftOp)) {n : Nat} {es : ESt} {a : Wire},
      a.id < n → (∀ i, (w i).id < n) →
      SemBWP mem sponge C V g true n es
        (forIn terms a fun t acc => do
          let v ← if t.2 == .id then pure (w t.1) else
            emitW .u64 (.shift (w t.1).id (WordCompile.slabShiftToWord t.2))
          pure (ForInStep.yield (← xorW acc v)))
        (fun r m _ => n ≤ m ∧ r.id < m ∧
          V r.id = terms.foldl (fun acc t => acc ^^^ t.2.eval (V (w t.1).id)) (V a.id))
  | [], n, es, a, ha, _ => by
    simp only [List.forIn_nil, List.foldl_nil]
    exact .pure fun _ _ _ => ⟨Nat.le_refl n, ha, rfl⟩
  | (i, op) :: ts, n, es, a, ha, hw => by
    rw [List.forIn_cons]
    simp only [List.foldl_cons]
    by_cases hid : (op == .id) = true
    · have hop : op = .id := beq_iff_eq.mp hid
      simp only [hid, ↓reduceIte, bind_assoc, pure_bind]
      refine (SemBWP.of_semWP (wp_xorW ha (hw i))).step ?_
      intro a' n₁ _ _ ⟨l₁, ha', _, hva'⟩
      refine (linear_loop_bwp w ts ha' (fun j => Nat.lt_of_lt_of_le (hw j) (Nat.le_of_lt l₁))).weaken ?_
      intro r m _ _ ⟨l₂, hr, hvr⟩
      rw [hva'] at hvr
      exact ⟨by omega, hr, by simpa [hop, SlabShiftOp.eval] using hvr⟩
    · simp only [hid, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      refine (SemBWP.of_semWP (wp_shiftW (WordCompile.slabShiftToWord op) (hw i))).step ?_
      intro v n₁ _ _ ⟨l₁, hv, _, hvv⟩
      refine (SemBWP.of_semWP (wp_xorW (Nat.lt_of_lt_of_le ha (Nat.le_of_lt l₁)) hv)).step ?_
      intro a' n₂ _ _ ⟨l₂, ha', _, hva'⟩
      refine (linear_loop_bwp w ts ha' (fun j => Nat.lt_of_lt_of_le (hw j) (by omega))).weaken ?_
      intro r m _ _ ⟨l₃, hr, hvr⟩
      rw [hva', hvv, WordCompile.slabShiftToWord_eval] at hvr
      exact ⟨by omega, hr, hvr⟩

theorem linear_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (w : Nat → Wire) (l : SlabLin) (hw : ∀ i, (w i).id < n) :
    SemBWP mem sponge C V g true n es (Mosaic.linear w l) (fun r m _ =>
      n ≤ m ∧ r.id < m ∧ V r.id = l.eval (fun i => V (w i).id)) := by
  unfold Mosaic.linear SlabLin.eval
  refine (SemBWP.of_semWP (wp_constW l.constWord)).step ?_
  intro a n₁ _ _ ⟨l₁, ha, _, hva⟩
  refine (linear_loop_bwp w l.terms ha (fun j => Nat.lt_of_lt_of_le (hw j) (Nat.le_of_lt l₁))).step ?_
  intro r m _ _ ⟨l₂, hr, hvr⟩
  rw [hva] at hvr
  exact .pure fun _ _ _ => ⟨by omega, hr, hvr⟩

private theorem rows_and_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} (w : Nat → Wire) :
    ∀ (rs : List SlabAndRow) {n : Nat} {es : ESt}, (∀ i, (w i).id < n) →
      SemBWP mem sponge C V g true n es
        (forIn rs () fun r _ => do
          requireEqW (← andW (← Mosaic.linear w r.a) (← Mosaic.linear w r.b)) (← Mosaic.linear w r.c)
          pure (ForInStep.yield ()))
        (fun _ m _ => n ≤ m ∧ ∀ r ∈ rs, r.Sat (fun i => V (w i).id))
  | [], n, es, _ => by
    simp only [List.forIn_nil]
    exact .pure fun _ _ _ => ⟨Nat.le_refl n, fun _ h => absurd h List.not_mem_nil⟩
  | r :: rs, n, es, hw => by
    simp only [List.forIn_cons, bind_assoc, pure_bind]
    refine SemBWP.step (linear_bwp w r.a hw) ?_
    intro wa n₁ _ _ ⟨l₁, hwa, hva⟩
    refine SemBWP.step (linear_bwp w r.b (fun j => Nat.lt_of_lt_of_le (hw j) l₁)) ?_
    intro wb n₂ _ _ ⟨l₂, hwb, hvb⟩
    refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le hwa l₂) hwb)).step ?_
    intro wab n₃ _ _ ⟨l₃, hwab, _, hvab⟩
    refine SemBWP.step (linear_bwp w r.c (fun j => Nat.lt_of_lt_of_le (hw j) (by omega))) ?_
    intro wc n₄ _ _ ⟨l₄, hwc, hvc⟩
    refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le hwab l₄) hwc)).step ?_
    intro _ n₅ _ _ ⟨l₅, _, heq⟩
    refine (rows_and_bwp w rs (fun j => Nat.lt_of_lt_of_le (hw j) (by omega))).weaken ?_
    intro _ m _ _ ⟨l₆, hrest⟩
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · unfold SlabAndRow.Sat
      have h1 : V wab.id = V wc.id := heq rfl
      rw [hvab, hva, hvb, hvc] at h1
      rw [h1]
      exact BitVec.xor_self
    · exact hrest x hx

private theorem rows_mul_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} (w : Nat → Wire) :
    ∀ (ms : List SlabMul64Row) {n : Nat} {es : ESt}, (∀ i, (w i).id < n) →
      SemBWP mem sponge C V g true n es
        (forIn ms () fun r _ => do
          let p ← ProofFission.Book.mulW (← Mosaic.linear w r.lhs) (← Mosaic.linear w r.rhs)
          requireEqW p.1 (← Mosaic.linear w r.lo)
          requireEqW p.2 (← Mosaic.linear w r.hi)
          pure (ForInStep.yield ()))
        (fun _ m _ => n ≤ m ∧ ∀ r ∈ ms, r.Sat (fun i => V (w i).id))
  | [], n, es, _ => by
    simp only [List.forIn_nil]
    exact .pure fun _ _ _ => ⟨Nat.le_refl n, fun _ h => absurd h List.not_mem_nil⟩
  | r :: ms, n, es, hw => by
    simp only [List.forIn_cons, bind_assoc, pure_bind]
    refine SemBWP.step (linear_bwp w r.lhs hw) ?_
    intro wl n₁ _ _ ⟨l₁, hwl, hvl⟩
    refine SemBWP.step (linear_bwp w r.rhs (fun j => Nat.lt_of_lt_of_le (hw j) l₁)) ?_
    intro wr n₂ _ _ ⟨l₂, hwr, hvr⟩
    refine (SemBWP.of_semWP (ProofFission.Book.wp_mulW (Nat.lt_of_lt_of_le hwl l₂) hwr)).step ?_
    intro p n₃ _ _ ⟨l₃, ⟨hp1, hp2⟩, hv1, hv2⟩
    refine SemBWP.step (linear_bwp w r.lo (fun j => Nat.lt_of_lt_of_le (hw j) (by omega))) ?_
    intro wlo n₄ _ _ ⟨l₄, hwlo, hvlo⟩
    refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le hp1 l₄) hwlo)).step ?_
    intro _ n₅ _ _ ⟨l₅, _, heq1⟩
    refine SemBWP.step (linear_bwp w r.hi (fun j => Nat.lt_of_lt_of_le (hw j) (by omega))) ?_
    intro whi n₆ _ _ ⟨l₆, hwhi, hvhi⟩
    refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le hp2 (by omega)) hwhi)).step ?_
    intro _ n₇ _ _ ⟨l₇, _, heq2⟩
    refine (rows_mul_bwp w ms (fun j => Nat.lt_of_lt_of_le (hw j) (by omega))).weaken ?_
    intro _ m _ _ ⟨l₈, hrest⟩
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · unfold SlabMul64Row.Sat
      have h1 : ProofFission.Book.low (x.lhs.eval fun i => V (w i).id) (x.rhs.eval fun i => V (w i).id) =
          x.lo.eval fun i => V (w i).id := by
        have := heq1 rfl; rwa [hv1, hvl, hvr, hvlo] at this
      have h2 : ProofFission.Book.high (x.lhs.eval fun i => V (w i).id) (x.rhs.eval fun i => V (w i).id) =
          x.hi.eval fun i => V (w i).id := by
        have := heq2 rfl; rwa [hv2, hvl, hvr, hvhi] at this
      have hprod : (x.lhs.eval fun i => V (w i).id).toNat * (x.rhs.eval fun i => V (w i).id).toNat < 2 ^ 64 * 2 ^ 64 :=
        Nat.mul_lt_mul'' (BitVec.isLt _) (BitVec.isLt _)
      have hdiv : (x.lhs.eval fun i => V (w i).id).toNat * (x.rhs.eval fun i => V (w i).id).toNat / 2 ^ 64 < 2 ^ 64 :=
        (Nat.div_lt_iff_lt_mul (by decide)).2 hprod
      have hc : (x.lo.eval fun i => V (w i).id).toNat =
          (x.lhs.eval fun i => V (w i).id).toNat * (x.rhs.eval fun i => V (w i).id).toNat % 2 ^ 64 := by
        rw [← h1, ProofFission.Book.low, BitVec.toNat_ofNat]
      have hd : (x.hi.eval fun i => V (w i).id).toNat =
          (x.lhs.eval fun i => V (w i).id).toNat * (x.rhs.eval fun i => V (w i).id).toNat / 2 ^ 64 := by
        rw [← h2, ProofFission.Book.high, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv]
      rw [hc, hd, Nat.add_comm]
      exact (Nat.div_add_mod _ _).symm
    · exact hrest x hx

/-- **`Mosaic.rows` checks every AND and 64-bit MUL row of any `SlabCircuit`.** -/
theorem rows_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (c : SlabCircuit) (w : Nat → Wire) (hw : ∀ i, (w i).id < n) :
    SemBWP mem sponge C V g true n es (Mosaic.rows c w) (fun _ m _ =>
      n ≤ m ∧ (∀ r ∈ c.allAndRows, r.Sat (fun i => V (w i).id)) ∧
        (∀ r ∈ c.mulRows, r.Sat (fun i => V (w i).id))) := by
  unfold Mosaic.rows
  refine SemBWP.step (rows_and_bwp w c.allAndRows hw) ?_
  intro _ n₁ _ _ ⟨l₁, hand⟩
  refine (rows_mul_bwp w c.mulRows (fun j => Nat.lt_of_lt_of_le (hw j) l₁)).weaken ?_
  intro _ m _ _ ⟨l₂, hmul⟩
  exact ⟨by omega, hand, hmul⟩

/-- The pinned Mosaic verifying-key digest of a call-free `SlabCircuit`. -/
def circuitVk (c : SlabCircuit) : Dg :=
  let bytes := Dsig.Compiler.MosaicVk.circuitMosaicVk ⟨c, []⟩
  let atByte := fun i => PanZk.Zkvm.MosaicVkRegistry.packWord64LE ((bytes.drop i).take 8)
  ⟨atByte 0, atByte 8, atByte 16, atByte 24⟩

private theorem constD4_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} (f : Nat → Word) :
    SemBWP mem sponge C V g true n es
      (do return (⟨← constW (f 0), ← constW (f 8), ← constW (f 16), ← constW (f 24)⟩ : DW))
      (fun o m _ => n ≤ m ∧ o.Lt m ∧ o.v V = ⟨f 0, f 8, f 16, f 24⟩) := by
  refine (SemBWP.of_semWP (wp_constW (f 0))).step ?_
  intro w0 n₁ _ _ ⟨l₁, hw0, _, hv0⟩
  refine (SemBWP.of_semWP (wp_constW (f 8))).step ?_
  intro w1 n₂ _ _ ⟨l₂, hw1, _, hv1⟩
  refine (SemBWP.of_semWP (wp_constW (f 16))).step ?_
  intro w2 n₃ _ _ ⟨l₃, hw2, _, hv2⟩
  refine (SemBWP.of_semWP (wp_constW (f 24))).step ?_
  intro w3 n₄ _ _ ⟨l₄, hw3, _, hv3⟩
  refine .pure fun _ _ _ => ⟨by omega,
    ⟨Nat.lt_of_lt_of_le hw0 (by omega), Nat.lt_of_lt_of_le hw1 (by omega),
     Nat.lt_of_lt_of_le hw2 (by omega), hw3⟩, Dg.ext hv0 hv1 hv2 hv3⟩

theorem constantKey_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} (c : SlabCircuit) :
    SemBWP mem sponge C V g true n es (Mosaic.constantKey c) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.v V = circuitVk c) :=
  constD4_bwp (fun i => PanZk.Zkvm.MosaicVkRegistry.packWord64LE
    (((Dsig.Compiler.MosaicVk.circuitMosaicVk ⟨c, []⟩).drop i).take 8))

private theorem spineWord_cons {mem : Heap} {p x t : Word} (hp : mem p = (x, t)) :
    spineWord mem p 0 = x ∧ ∀ i, spineWord mem p (i + 1) = spineWord mem t i := by
  refine ⟨by simp [spineWord, spinePtr, hp], fun i => ?_⟩
  have hptr : ∀ j, spinePtr mem p (j + 1) = spinePtr mem t j := by
    intro j
    induction j with
    | zero => simp [spinePtr, hp]
    | succ j ih =>
      show (mem (spinePtr mem p (j + 1))).2 = (mem (spinePtr mem t j)).2
      rw [ih]
  simp only [spineWord, hptr]

private theorem consRev_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} :
    ∀ (xs : List Wire) (acc : List Word) {n : Nat} {es : ESt} {tail : Wire},
      tail.id < n → (∀ x ∈ xs, x.id < n) →
      (List.range acc.length).map (spineWord mem (V tail.id)) = acc →
      SemBWP mem sponge C V g true n es
        (forIn xs tail fun x t => do
          let c ← consAllocW x t
          pure (ForInStep.yield c.fromConsPtr))
        (fun r m _ => n ≤ m ∧ r.id < m ∧
          (List.range (xs.length + acc.length)).map (spineWord mem (V r.id)) =
            (xs.reverse.map fun x => V x.id) ++ acc)
  | [], acc, n, es, tail, ht, _, hacc => by
    simp only [List.forIn_nil, List.length_nil, Nat.zero_add, List.reverse_nil, List.map_nil, List.nil_append]
    exact .pure fun _ _ _ => ⟨Nat.le_refl n, ht, hacc⟩
  | x :: xs, acc, n, es, tail, ht, hxs, hacc => by
    simp only [List.forIn_cons, bind_assoc, pure_bind]
    refine SemBWP.step (bwp_consAllocW (hxs x List.mem_cons_self) ht) ?_
    intro c n₁ _ _ ⟨l₁, hc, hvc, _⟩
    have hv1 : mem (V c.fromConsPtr.id) = (V x.id, V tail.id) := hvc rfl
    obtain ⟨h0, hs⟩ := spineWord_cons hv1
    have hacc' : (List.range (V x.id :: acc).length).map (spineWord mem (V c.fromConsPtr.id)) = V x.id :: acc := by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, h0]
      congr 1
      simpa only [Function.comp_def, hs] using hacc
    refine (consRev_bwp xs (V x.id :: acc) (tail := c.fromConsPtr) hc
      (fun y hy => Nat.lt_of_lt_of_le (hxs y (List.mem_cons_of_mem _ hy)) (Nat.le_of_lt l₁)) hacc').weaken ?_
    intro r m _ _ ⟨l₂, hr, hmap⟩
    refine ⟨by omega, hr, ?_⟩
    rw [List.length_cons, List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append]
    rw [show xs.length + 1 + acc.length = xs.length + (V x.id :: acc).length by simp; omega]
    exact hmap

/-- **`resultM` emits `post` and the exact 17-word `Closing.boundProg` output spine**:
`[0, 0, 0] ++ tx ++ [nonce, slot] ++ key ++ inst`. -/
theorem resultM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {post tx key inst : DW} {nonce slot zero : Wire}
    (hp : post.Lt n) (htx : tx.Lt n) (hk : key.Lt n) (hi : inst.Lt n)
    (hn : nonce.id < n) (hs : slot.id < n) (hz : zero.id < n) (hz0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (resultM post tx key inst nonce slot zero)
      (fun r m _ => n ≤ m ∧ r.id < m ∧
        recAt mem (mem (V r.id)).1 = post.v V ∧
        (List.range 17).map (spineWord mem (mem (V r.id)).2) =
          [0#64, 0#64, 0#64] ++ (tx.v V).words ++ [V nonce.id, V slot.id] ++ (key.v V).words ++ (inst.v V).words) := by
  unfold resultM
  refine SemBWP.step (allocD_bwp hp) ?_
  intro root n₁ _ _ ⟨l₁, hroot, hval⟩
  let xs : List Wire := [zero, zero, zero] ++ tx.wires ++ [nonce, slot] ++ key.wires ++ inst.wires
  have hxs_lt : ∀ x ∈ xs.reverse, x.id < n₁ := by
    intro x hx
    rw [List.mem_reverse] at hx
    simp only [xs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨_, _, _, _⟩ := htx
    obtain ⟨_, _, _, _⟩ := hk
    obtain ⟨_, _, _, _⟩ := hi
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine SemBWP.step (consRev_bwp xs.reverse [] (tail := zero) (Nat.lt_of_lt_of_le hz l₁) hxs_lt rfl) ?_
  intro tail n₂ _ _ ⟨l₂, htail, hmap⟩
  have hroot' : root.fromHashPtr.id < n₂ := Nat.lt_of_lt_of_le hroot l₂
  refine SemBWP.step (bwp_consAllocW hroot' htail) ?_
  intro r m _ _ ⟨l₃, hr, hvr, _⟩
  have hpair : mem (V r.fromConsPtr.id) = (V root.fromHashPtr.id, V tail.id) := hvr rfl
  refine .pure fun _ _ _ => ⟨by omega, hr, ?_, ?_⟩
  · rw [hpair]; exact hval rfl
  · rw [hpair]
    have hlen : xs.reverse.length + ([] : List Word).length = 17 := by simp [xs, DW.wires]
    rw [hlen, List.reverse_reverse, List.append_nil] at hmap
    rw [hmap]
    simp only [xs, DW.wires, Dg.words, DW.v, List.cons_append, List.nil_append, List.map_cons, List.map_nil, hz0]

/-! ## Whole-book run specification -/

/-- **What an accepted run of `SolanaSquaredDirectoryLeg.book k` establishes.** -/
def DirectoryRun (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (k : Kind) (pre config : Dg) (ret : Word) : Prop :=
  ∃ (tx key inst authority editPin gatePin studioPin : Dg) (nonce slot : Word) (preFrame postFrame : Frame),
    config = chain H [authority, editPin, gatePin, studioPin] ∧
    ChainIn H Q Dg.zero [authority, editPin, gatePin, studioPin] ∧
    preFrame.config = config ∧ postFrame.config = config ∧
    postFrame.studio = preFrame.studio ∧
    pre = preFrame.commit H ∧ preFrame.AskedIn H Q ∧ postFrame.AskedIn H Q ∧
    recAt mem (mem ret).1 = postFrame.commit H ∧
    (List.range 17).map (spineWord mem (mem ret).2) =
      [0#64, 0#64, 0#64] ++ tx.words ++ [nonce, slot] ++ key.words ++ inst.words ∧
    match k with
    | .seal =>
      ∃ (w : Nat → Word) (metaDg : Dg),
        (∀ r ∈ Seal.circuit.allAndRows, r.Sat w) ∧
        (∀ r ∈ Seal.circuit.mulRows, r.Sat w) ∧
        slot = w 1 ∧
        let a : Dg := ⟨w 1006, w 1007, w 1008, w 1009⟩
        let b : Dg := ⟨w 1331, w 1332, w 1333, w 1334⟩
        Q a metaDg ∧ preFrame.directory = H a metaDg ∧
        Q b metaDg ∧ postFrame.directory = H b metaDg ∧
        postFrame.doors = preFrame.doors
    | .edit =>
      ∃ (w : Nat → Word) (meta0 meta1 fact : Dg) (base : Word),
        (∀ r ∈ Edit.circuit.allAndRows, r.Sat w) ∧
        (∀ r ∈ Edit.circuit.mulRows, r.Sat w) ∧
        slot = w 2 ∧
        let a : Dg := ⟨w Edit.prior, w (Edit.prior + 1), w (Edit.prior + 2), w (Edit.prior + 3)⟩
        let b : Dg := ⟨w Edit.next, w (Edit.next + 1), w (Edit.next + 2), w (Edit.next + 3)⟩
        Q a meta0 ∧ preFrame.directory = H a meta0 ∧
        Q b meta1 ∧ postFrame.directory = H b meta1 ∧
        postFrame.doors = preFrame.doors ∧
        fact = chain H [circuitVk Edit.circuit, a, b, meta0, meta1,
          ⟨w 0, w 1, w 2, w 3⟩, ⟨w 4, w 5, w 6, w 7⟩, ⟨w 8, w 9, w 10, w 11⟩,
          ⟨w 12, w 13, w 14, w 15⟩, ⟨w 16, w 17, w 18, w 19⟩] ∧
        editPin ≠ Dg.zero ∧ 0 < base.toNat ∧
        Answers CallOk mem base editPin config
          (chainFrom H pre [inst, tx, key, ⟨nonce, slot, Kind.edit.code, 0#64⟩])
          (H (postFrame.commit H) fact)
    | .scoped =>
      ∃ (w : Nat → Word) (standing history old fresh fact : Dg) (base : Word),
        w 47 = 0#64 ∧ slot.toNat ≤ (w 41).toNat ∧
        let scope : Dg := ⟨w 19, w 20, w 21, w 22⟩
        let tag : Dg := ⟨w 23, w 24, w 25, w 26⟩
        EntersTag H Q scope tag old fresh ∧
        fact = chain H (circuitVk (PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2) ::
          standing :: (List.range 13).map (fun j => ⟨w (4 * j), w (4 * j + 1), w (4 * j + 2), w (4 * j + 3)⟩)) ∧
        Q history old ∧ Q standing (H history old) ∧ preFrame.doors = H standing (H history old) ∧
        Q history fact ∧ Q (H history fact) fresh ∧ Q standing (H (H history fact) fresh) ∧
        postFrame.doors = H standing (H (H history fact) fresh) ∧
        postFrame.directory = preFrame.directory ∧
        gatePin ≠ Dg.zero ∧ 0 < base.toNat ∧
        Answers CallOk mem base gatePin config
          (chainFrom H pre [inst, tx, key, ⟨nonce, slot, Kind.scoped.code, 0#64⟩])
          (H (postFrame.commit H) fact)
    | .trade =>
      ∃ (w : Nat → Word) (standing history old fact : Dg) (base : Word),
        w 47 = 0#64 ∧ slot.toNat ≤ (w 41).toNat ∧
        (⟨w 19, w 20, w 21, w 22⟩ : Dg) = Dg.zero ∧
        (⟨w 23, w 24, w 25, w 26⟩ : Dg) = Dg.zero ∧
        (⟨w 43, w 44, w 45, w 46⟩ : Dg) ≠ Dg.zero ∧
        fact = chain H (circuitVk (PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2) ::
          standing :: (List.range 13).map (fun j => ⟨w (4 * j), w (4 * j + 1), w (4 * j + 2), w (4 * j + 3)⟩)) ∧
        Q history old ∧ Q standing (H history old) ∧ preFrame.doors = H standing (H history old) ∧
        Q history fact ∧ Q (H history fact) old ∧ Q standing (H (H history fact) old) ∧
        postFrame.doors = H standing (H (H history fact) old) ∧
        postFrame.directory = preFrame.directory ∧
        gatePin ≠ Dg.zero ∧ 0 < base.toNat ∧
        Answers CallOk mem base gatePin config
          (chainFrom H pre [inst, tx, key, ⟨nonce, slot, Kind.trade.code, 0#64⟩])
          (H (postFrame.commit H) fact)

/-! ## WP proofs for each `Kind` of `entryM` (parameterized over opaque circuits) -/

private theorem requireNonsealChild_cont_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (code : Word)
    {pre post fact inst tx key shape config z : DW} {nonce slot base zero : Wire}
    (hpre : pre.Lt n) (hpost : post.Lt n) (hfact : fact.Lt n)
    (hinst : inst.Lt n) (htx : tx.Lt n) (hkey : key.Lt n) (hshape : shape.Lt n)
    (hcfg : config.Lt n) (hz : z.Lt n) (hnonce : nonce.id < n) (hslot : slot.id < n)
    (hbase : base.id < n) (hzero : zero.id < n)
    (hzv : z.v V = Dg.zero) (hzeroV : V zero.id = 0#64)
    {α : Type} {cont : SemM α} {P : α → Nat → ESt → Prop}
    (hcont : ∀ m es', n ≤ m → shape.v V ≠ Dg.zero → 0 < (V base.id).toNat →
      Answers C mem (V base.id) (shape.v V) (config.v V)
        (chainFrom H (pre.v V) [inst.v V, tx.v V, key.v V, ⟨V nonce.id, V slot.id, code, 0#64⟩])
        (H (post.v V) (fact.v V)) →
      SemBWP mem sponge C V g true m es' cont P) :
    SemBWP mem sponge C V g true n es
      (do
        let codeW ← constW code
        let bound ← chainM pre [inst, tx, key, ⟨nonce, slot, codeW, zero⟩]
        requireW (← ~w (← eqD shape z))
        requireLtW zero base
        requireChildM base shape config bound (← hashD post fact)
        cont) P := by
  refine (SemBWP.of_semWP (wp_constW code)).step ?_
  intro codeW n₁ _ _ ⟨l₁, hcodeW, _, hvcodeW⟩
  have hle1 : n ≤ n₁ := Nat.le_of_lt l₁
  refine SemBWP.step (chainM_bwp hs [inst, tx, key, ⟨nonce, slot, codeW, zero⟩]
    (hpre.mono hle1) (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hinst.mono hle1
      · exact htx.mono hle1
      · exact hkey.mono hle1
      · exact ⟨Nat.lt_of_lt_of_le hnonce hle1, Nat.lt_of_lt_of_le hslot hle1, hcodeW,
          Nat.lt_of_lt_of_le hzero hle1⟩)) ?_
  intro bound n₂ _ _ ⟨l₂, hbound, hvb⟩
  obtain ⟨hvbound, _⟩ := hvb rfl
  have hle2 : n ≤ n₂ := Nat.le_trans hle1 l₂
  refine neZeroD_cont_bwp (hshape.mono hle2) (hz.mono hle2) fun n₃ _ l₃ hneShape => ?_
  have hle3 : n ≤ n₃ := Nat.le_trans hle2 l₃
  refine (SemBWP.of_semWP (wp_requireLtW (Nat.lt_of_lt_of_le hzero hle3) (Nat.lt_of_lt_of_le hbase hle3))).step ?_
  intro _ n₄ _ _ ⟨l₄, _, hltBase⟩
  have hle4 : n ≤ n₄ := Nat.le_trans hle3 (Nat.le_of_lt l₄)
  refine SemBWP.step (hashD_bwp hs (hpost.mono hle4) (hfact.mono hle4)) ?_
  intro pf n₅ _ _ ⟨l₅, hpf, hvpf⟩
  obtain ⟨hpfEq, _⟩ := hvpf rfl
  have hle5 : n ≤ n₅ := Nat.le_trans hle4 l₅
  have hle25 : n₂ ≤ n₅ := Nat.le_trans l₃ (Nat.le_trans (Nat.le_of_lt l₄) l₅)
  refine SemBWP.step (requireChildM_bwp (Nat.lt_of_lt_of_le hbase hle5) (hshape.mono hle5) (hcfg.mono hle5)
    (hbound.mono hle25) hpf) ?_
  intro _ m es' _ ⟨l₆, hans⟩
  rw [hzv] at hneShape
  have hbasePos : 0 < (V base.id).toNat := by
    have := hltBase rfl
    rw [hzeroV] at this
    exact this
  have hboundEq : bound.v V = chainFrom H (pre.v V) [inst.v V, tx.v V, key.v V, ⟨V nonce.id, V slot.id, code, 0#64⟩] := by
    simpa [List.map_cons, List.map_nil, DW.v, hvcodeW, hzeroV] using hvbound
  rw [hboundEq, hpfEq] at hans
  exact hcont m es' (Nat.le_trans hle5 l₆) hneShape hbasePos hans

private theorem sealBody_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (c : SlabCircuit) (pA pB : Nat) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es
      (do
        let zero ← constW 0#64
        let z : DW := ⟨zero, zero, zero, zero⟩
        let header := (← cellsM zero 26).toArray
        let x := fun i => header[i]?.getD zero
        let block := fun i => (⟨x (4 * i), x (4 * i + 1), x (4 * i + 2), x (4 * i + 3)⟩ : DW)
        let tx := block 0
        let key := block 1
        let nonce := x 8
        let slot := x 9
        let config ← chainM z [block 3, block 4, block 5, block 6]
        sameD config (dwAt 6)
        let pre ← commitM (block 7) (block 8) (block 9) config
        sameD pre (dwAt 2)
        let data ← constW 26#64
        let values := (← cellsM data ((c.numWords + 1) / 2)).toArray
        let w := fun i => values[i]?.getD zero
        let dg := fun i => (⟨w i, w (i + 1), w (i + 2), w (i + 3)⟩ : DW)
        Mosaic.rows c w
        requireEqW slot (w 1)
        let a := dg pA
        let b := dg pB
        sameD (block 7) (← hashD a (block 10))
        let directory ← hashD b (block 10)
        let post ← commitM directory (block 8) (block 9) config
        resultM post tx key (block 12) nonce slot zero)
      (fun r m _ => n ≤ m ∧ r.id < m ∧
        ∃ (tx key inst authority editPin gatePin studioPin : Dg) (nonce slot : Word)
          (preF postF : Frame) (w : Nat → Word) (metaDg : Dg),
          (dwAt 6).v V = chain H [authority, editPin, gatePin, studioPin] ∧
          ChainIn H Q Dg.zero [authority, editPin, gatePin, studioPin] ∧
          preF.config = (dwAt 6).v V ∧ postF.config = (dwAt 6).v V ∧
          postF.studio = preF.studio ∧ postF.doors = preF.doors ∧
          (dwAt 2).v V = preF.commit H ∧ preF.AskedIn H Q ∧ postF.AskedIn H Q ∧
          recAt mem (mem (V r.id)).1 = postF.commit H ∧
          (List.range 17).map (spineWord mem (mem (V r.id)).2) =
            [0#64, 0#64, 0#64] ++ tx.words ++ [nonce, slot] ++ key.words ++ inst.words ∧
          (∀ row ∈ c.allAndRows, row.Sat w) ∧ (∀ row ∈ c.mulRows, row.Sat w) ∧
          slot = w 1 ∧
          Q ⟨w pA, w (pA + 1), w (pA + 2), w (pA + 3)⟩ metaDg ∧
          preF.directory = H ⟨w pA, w (pA + 1), w (pA + 2), w (pA + 3)⟩ metaDg ∧
          Q ⟨w pB, w (pB + 1), w (pB + 2), w (pB + 3)⟩ metaDg ∧
          postF.directory = H ⟨w pB, w (pB + 1), w (pB + 2), w (pB + 3)⟩ metaDg) := by
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro zero n₁ _ _ ⟨l₁, hzero, _, hvzero⟩
  have hzv : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := Dg.ext hvzero hvzero hvzero hvzero
  refine SemBWP.step (cellsM_bwp 26 hzero) ?_
  intro hdr n₂ _ _ ⟨l₂, _, hhdr⟩
  let x : Nat → Wire := fun i => hdr.toArray[i]?.getD zero
  let blk : Nat → DW := fun i => ⟨x (4 * i), x (4 * i + 1), x (4 * i + 2), x (4 * i + 3)⟩
  have hxlt : ∀ i, (x i).id < n₂ := arrayGetD_lt hhdr (Nat.lt_of_lt_of_le hzero l₂)
  have hblt : ∀ i, (blk i).Lt n₂ := fun i => ⟨hxlt (4 * i), hxlt (4 * i + 1), hxlt (4 * i + 2), hxlt (4 * i + 3)⟩
  refine SemBWP.step (chainM_bwp hs _ (dw_rep_lt (Nat.lt_of_lt_of_le hzero l₂)) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> exact hblt _)) ?_
  intro config n₃ _ _ ⟨l₃, hcfg, hvcfg⟩
  obtain ⟨hcfgEq, hcfgAsk⟩ := hvcfg rfl
  rw [hzv] at hcfgEq hcfgAsk
  refine SemBWP.step (sameD_bwp hcfg (dwAt_lt (by omega))) ?_
  intro _ n₄ _ _ ⟨l₄, hcfgSame⟩
  have hcfgDw : config.v V = (dwAt 6).v V := hcfgSame rfl
  refine SemBWP.step (commitM_bwp hs ((hblt 7).mono (by omega)) ((hblt 8).mono (by omega))
    ((hblt 9).mono (by omega)) (hcfg.mono l₄)) ?_
  intro pre n₅ _ _ ⟨l₅, hpre, hvpre, hpreAsk⟩
  refine SemBWP.step (sameD_bwp hpre (dwAt_lt (by omega))) ?_
  intro _ n₆ _ _ ⟨l₆, hpreSame⟩
  have hpreDw : pre.v V = (dwAt 2).v V := hpreSame rfl
  refine (SemBWP.of_semWP (wp_constW 26#64)).step ?_
  intro data n₇ _ _ ⟨l₇, hdata, _, _⟩
  refine SemBWP.step (cellsM_bwp ((c.numWords + 1) / 2) hdata) ?_
  intro vals n₈ _ _ ⟨l₈, _, hvals⟩
  let wf : Nat → Wire := fun i => vals.toArray[i]?.getD zero
  have hwlt : ∀ i, (wf i).id < n₈ := arrayGetD_lt hvals (Nat.lt_of_lt_of_le hzero (by omega))
  refine SemBWP.step (rows_bwp c wf hwlt) ?_
  intro _ n₉ _ _ ⟨l₉, hand, hmul⟩
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hxlt 9) (by omega))
    (Nat.lt_of_lt_of_le (hwlt 1) l₉))).step ?_
  intro _ n₁₀ _ _ ⟨l₁₀, _, hslotEq⟩
  refine SemBWP.step (hashD_bwp hs ((dw_array_lt hwlt pA).mono (by omega)) ((hblt 10).mono (by omega))) ?_
  intro hd0 n₁₁ _ _ ⟨l₁₁, hhd0, hvhd0⟩
  obtain ⟨hd0Eq, hd0Q⟩ := hvhd0 rfl
  refine SemBWP.step (sameD_bwp ((hblt 7).mono (by omega)) hhd0) ?_
  intro _ n₁₂ _ _ ⟨l₁₂, hdirSame⟩
  refine SemBWP.step (hashD_bwp hs ((dw_array_lt hwlt pB).mono (by omega)) ((hblt 10).mono (by omega))) ?_
  intro dir1 n₁₃ _ _ ⟨l₁₃, hdir1, hvdir1⟩
  obtain ⟨dir1Eq, dir1Q⟩ := hvdir1 rfl
  refine SemBWP.step (commitM_bwp hs hdir1 ((hblt 8).mono (by omega)) ((hblt 9).mono (by omega))
    (hcfg.mono (by omega))) ?_
  intro post n₁₄ _ _ ⟨l₁₄, hpost, hvpost, hpostAsk⟩
  refine (resultM_bwp hpost ((hblt 0).mono (by omega)) ((hblt 1).mono (by omega))
    ((hblt 12).mono (by omega)) (Nat.lt_of_lt_of_le (hxlt 8) (by omega))
    (Nat.lt_of_lt_of_le (hxlt 9) (by omega)) (Nat.lt_of_lt_of_le hzero (by omega)) hvzero).weaken ?_
  intro r m _ _ ⟨l₁₅, hr, hretPost, hretOuts⟩
  refine ⟨by omega, hr, (blk 0).v V, (blk 1).v V, (blk 12).v V,
    (blk 3).v V, (blk 4).v V, (blk 5).v V, (blk 6).v V, V (x 8).id, V (x 9).id,
    ⟨(blk 7).v V, (blk 8).v V, (blk 9).v V, (dwAt 6).v V⟩,
    ⟨dir1.v V, (blk 8).v V, (blk 9).v V, (dwAt 6).v V⟩,
    fun i => V (wf i).id, (blk 10).v V,
    hcfgDw.symm.trans hcfgEq, hcfgAsk, rfl, rfl, rfl, rfl,
    hpreDw.symm.trans (by rw [← hcfgDw]; exact hvpre),
    by rw [← hcfgDw]; exact hpreAsk,
    by rw [← hcfgDw]; exact hpostAsk,
    hretPost.trans (by rw [← hcfgDw]; exact hvpost), hretOuts,
    hand, hmul, hslotEq rfl, hd0Q, (hdirSame rfl).trans hd0Eq, dir1Q, dir1Eq⟩

private theorem entryM_seal_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es (entryM .seal) (fun r m _ =>
      n ≤ m ∧ r.id < m ∧ DirectoryRun H Q C mem .seal ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  refine (sealBody_bwp hs Seal.circuit 1006 1331 hn).weaken ?_
  intro r m _ _ ⟨le, hr, tx, key, inst, auth, editPin, gatePin, studioPin, nonce, slot,
    preF, postF, w, metaDg, hcfg, hcfgA, hpc, hpoc, hst, hdrs, hpre, hpreA, hpostA,
    hretP, hretO, hand, hmul, hslot, hq0, hdir0, hq1, hdir1⟩
  exact ⟨le, hr, tx, key, inst, auth, editPin, gatePin, studioPin, nonce, slot, preF, postF,
    hcfg, hcfgA, hpc, hpoc, hst, hpre, hpreA, hpostA, hretP, hretO,
    w, metaDg, hand, hmul, hslot, hq0, hdir0, hq1, hdir1, hdrs⟩

private theorem editBody_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (c : SlabCircuit) (pA pB : Nat) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es
      (do
        let zero ← constW 0#64
        let z : DW := ⟨zero, zero, zero, zero⟩
        let header := (← cellsM zero 26).toArray
        let x := fun i => header[i]?.getD zero
        let block := fun i => (⟨x (4 * i), x (4 * i + 1), x (4 * i + 2), x (4 * i + 3)⟩ : DW)
        let tx := block 0
        let key := block 1
        let nonce := x 8
        let slot := x 9
        let config ← chainM z [block 3, block 4, block 5, block 6]
        sameD config (dwAt 6)
        let pre ← commitM (block 7) (block 8) (block 9) config
        sameD pre (dwAt 2)
        let data ← constW 26#64
        let values := (← cellsM data ((c.numWords + 1) / 2)).toArray
        let w := fun i => values[i]?.getD zero
        let dg := fun i => (⟨w i, w (i + 1), w (i + 2), w (i + 3)⟩ : DW)
        Mosaic.rows c w
        requireEqW slot (w 2)
        let a := dg pA
        let b := dg pB
        sameD (block 7) (← hashD a (block 10))
        let directory ← hashD b (block 11)
        let fact ← chainM z [← Mosaic.constantKey c, a, b, block 10, block 11,
          dg 0, dg 4, dg 8, dg 12, dg 16]
        let post ← commitM directory (block 8) (block 9) config
        let code ← constW Kind.edit.code
        let bound ← chainM pre [block 12, tx, key, ⟨nonce, slot, code, zero⟩]
        requireW (← ~w (← eqD (block 4) z))
        requireLtW zero (x 10)
        requireChildM (x 10) (block 4) config bound (← hashD post fact)
        resultM post tx key (block 12) nonce slot zero)
      (fun r m _ => n ≤ m ∧ r.id < m ∧
        ∃ (tx key inst authority editPin gatePin studioPin : Dg) (nonce slot : Word)
          (preF postF : Frame) (w : Nat → Word) (meta0 meta1 fact : Dg) (base : Word),
          (dwAt 6).v V = chain H [authority, editPin, gatePin, studioPin] ∧
          ChainIn H Q Dg.zero [authority, editPin, gatePin, studioPin] ∧
          preF.config = (dwAt 6).v V ∧ postF.config = (dwAt 6).v V ∧
          postF.studio = preF.studio ∧ postF.doors = preF.doors ∧
          (dwAt 2).v V = preF.commit H ∧ preF.AskedIn H Q ∧ postF.AskedIn H Q ∧
          recAt mem (mem (V r.id)).1 = postF.commit H ∧
          (List.range 17).map (spineWord mem (mem (V r.id)).2) =
            [0#64, 0#64, 0#64] ++ tx.words ++ [nonce, slot] ++ key.words ++ inst.words ∧
          (∀ row ∈ c.allAndRows, row.Sat w) ∧ (∀ row ∈ c.mulRows, row.Sat w) ∧
          slot = w 2 ∧
          let a : Dg := ⟨w pA, w (pA + 1), w (pA + 2), w (pA + 3)⟩
          let b : Dg := ⟨w pB, w (pB + 1), w (pB + 2), w (pB + 3)⟩
          Q a meta0 ∧ preF.directory = H a meta0 ∧
          Q b meta1 ∧ postF.directory = H b meta1 ∧
          fact = chain H [circuitVk c, a, b, meta0, meta1,
            ⟨w 0, w 1, w 2, w 3⟩, ⟨w 4, w 5, w 6, w 7⟩, ⟨w 8, w 9, w 10, w 11⟩,
            ⟨w 12, w 13, w 14, w 15⟩, ⟨w 16, w 17, w 18, w 19⟩] ∧
          editPin ≠ Dg.zero ∧ 0 < base.toNat ∧
          Answers C mem base editPin ((dwAt 6).v V)
            (chainFrom H ((dwAt 2).v V) [inst, tx, key, ⟨nonce, slot, Kind.edit.code, 0#64⟩])
            (H (postF.commit H) fact)) := by
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro zero n₁ _ _ ⟨l₁, hzero, _, hvzero⟩
  have hzv : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := Dg.ext hvzero hvzero hvzero hvzero
  refine SemBWP.step (cellsM_bwp 26 hzero) ?_
  intro hdr n₂ _ _ ⟨l₂, _, hhdr⟩
  let x : Nat → Wire := fun i => hdr.toArray[i]?.getD zero
  let blk : Nat → DW := fun i => ⟨x (4 * i), x (4 * i + 1), x (4 * i + 2), x (4 * i + 3)⟩
  have hxlt : ∀ i, (x i).id < n₂ := arrayGetD_lt hhdr (Nat.lt_of_lt_of_le hzero l₂)
  have hblt : ∀ i, (blk i).Lt n₂ := fun i => ⟨hxlt (4 * i), hxlt (4 * i + 1), hxlt (4 * i + 2), hxlt (4 * i + 3)⟩
  refine SemBWP.step (chainM_bwp hs _ (dw_rep_lt (Nat.lt_of_lt_of_le hzero l₂)) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> exact hblt _)) ?_
  intro config n₃ _ _ ⟨l₃, hcfg, hvcfg⟩
  obtain ⟨hcfgEq, hcfgAsk⟩ := hvcfg rfl
  rw [hzv] at hcfgEq hcfgAsk
  refine SemBWP.step (sameD_bwp hcfg (dwAt_lt (by omega))) ?_
  intro _ n₄ _ _ ⟨l₄, hcfgSame⟩
  have hcfgDw : config.v V = (dwAt 6).v V := hcfgSame rfl
  refine SemBWP.step (commitM_bwp hs ((hblt 7).mono (by omega)) ((hblt 8).mono (by omega))
    ((hblt 9).mono (by omega)) (hcfg.mono l₄)) ?_
  intro pre n₅ _ _ ⟨l₅, hpre, hvpre, hpreAsk⟩
  refine SemBWP.step (sameD_bwp hpre (dwAt_lt (by omega))) ?_
  intro _ n₆ _ _ ⟨l₆, hpreSame⟩
  have hpreDw : pre.v V = (dwAt 2).v V := hpreSame rfl
  refine (SemBWP.of_semWP (wp_constW 26#64)).step ?_
  intro data n₇ _ _ ⟨l₇, hdata, _, _⟩
  refine SemBWP.step (cellsM_bwp ((c.numWords + 1) / 2) hdata) ?_
  intro vals n₈ _ _ ⟨l₈, _, hvals⟩
  let wf : Nat → Wire := fun i => vals.toArray[i]?.getD zero
  have hwlt : ∀ i, (wf i).id < n₈ := arrayGetD_lt hvals (Nat.lt_of_lt_of_le hzero (by omega))
  refine SemBWP.step (rows_bwp c wf hwlt) ?_
  intro _ n₉ _ _ ⟨l₉, hand, hmul⟩
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hxlt 9) (by omega))
    (Nat.lt_of_lt_of_le (hwlt 2) l₉))).step ?_
  intro _ n₁₀ _ _ ⟨l₁₀, _, hslotEq⟩
  refine SemBWP.step (hashD_bwp hs ((dw_array_lt hwlt pA).mono (by omega)) ((hblt 10).mono (by omega))) ?_
  intro hd0 n₁₁ _ _ ⟨l₁₁, hhd0, hvhd0⟩
  obtain ⟨hd0Eq, hd0Q⟩ := hvhd0 rfl
  refine SemBWP.step (sameD_bwp ((hblt 7).mono (by omega)) hhd0) ?_
  intro _ n₁₂ _ _ ⟨l₁₂, hdirSame⟩
  refine SemBWP.step (hashD_bwp hs ((dw_array_lt hwlt pB).mono (by omega)) ((hblt 11).mono (by omega))) ?_
  intro dir1 n₁₃ _ _ ⟨l₁₃, hdir1, hvdir1⟩
  obtain ⟨dir1Eq, dir1Q⟩ := hvdir1 rfl
  refine SemBWP.step (constantKey_bwp c) ?_
  intro ckey n₁₄ _ _ ⟨l₁₄, hckey, hvckey⟩
  have hle814 : n₈ ≤ n₁₄ := by omega
  have hle214 : n₂ ≤ n₁₄ := by omega
  refine SemBWP.step (chainM_bwp hs _ (dw_rep_lt (Nat.lt_of_lt_of_le hzero (by omega))) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hckey
    · exact (dw_array_lt hwlt pA).mono hle814
    · exact (dw_array_lt hwlt pB).mono hle814
    · exact (hblt 10).mono hle214
    · exact (hblt 11).mono hle214
    · exact (dw_array_lt hwlt 0).mono hle814
    · exact (dw_array_lt hwlt 4).mono hle814
    · exact (dw_array_lt hwlt 8).mono hle814
    · exact (dw_array_lt hwlt 12).mono hle814
    · exact (dw_array_lt hwlt 16).mono hle814)) ?_
  intro fact n₁₅ _ _ ⟨l₁₅, hfact, hvfact⟩
  obtain ⟨hfactEq, _⟩ := hvfact rfl
  rw [hzv] at hfactEq
  refine SemBWP.step (commitM_bwp hs (hdir1.mono (by omega)) ((hblt 8).mono (by omega))
    ((hblt 9).mono (by omega)) (hcfg.mono (by omega))) ?_
  intro post n₁₆ _ _ ⟨l₁₆, hpost, hvpost, hpostAsk⟩
  refine requireNonsealChild_cont_bwp hs Kind.edit.code (hpre.mono (by omega)) hpost
    (hfact.mono l₁₆) ((hblt 12).mono (by omega)) ((hblt 0).mono (by omega))
    ((hblt 1).mono (by omega)) ((hblt 4).mono (by omega)) (hcfg.mono (by omega))
    (dw_rep_lt (Nat.lt_of_lt_of_le hzero (by omega)))
    (Nat.lt_of_lt_of_le (hxlt 8) (by omega)) (Nat.lt_of_lt_of_le (hxlt 9) (by omega))
    (Nat.lt_of_lt_of_le (hxlt 10) (by omega)) (Nat.lt_of_lt_of_le hzero (by omega)) hzv hvzero
    fun n₁₇ _ l₁₇ hpinNe hbasePos hans => ?_
  refine (resultM_bwp (hpost.mono l₁₇) ((hblt 0).mono (by omega)) ((hblt 1).mono (by omega))
    ((hblt 12).mono (by omega)) (Nat.lt_of_lt_of_le (hxlt 8) (by omega))
    (Nat.lt_of_lt_of_le (hxlt 9) (by omega)) (Nat.lt_of_lt_of_le hzero (by omega)) hvzero).weaken ?_
  intro r m _ _ ⟨l₁₈, hr, hretPost, hretOuts⟩
  have hpostCommit : post.v V = ({ directory := dir1.v V, studio := (blk 8).v V, doors := (blk 9).v V, config := (dwAt 6).v V } : Frame).commit H := by
    rw [← hcfgDw]; exact hvpost
  rw [hcfgDw, hpreDw, hpostCommit] at hans
  have hfact' : fact.v V = chain H [circuitVk c, ⟨V (wf pA).id, V (wf (pA + 1)).id, V (wf (pA + 2)).id, V (wf (pA + 3)).id⟩,
      ⟨V (wf pB).id, V (wf (pB + 1)).id, V (wf (pB + 2)).id, V (wf (pB + 3)).id⟩, (blk 10).v V, (blk 11).v V,
      ⟨V (wf 0).id, V (wf 1).id, V (wf 2).id, V (wf 3).id⟩, ⟨V (wf 4).id, V (wf 5).id, V (wf 6).id, V (wf 7).id⟩,
      ⟨V (wf 8).id, V (wf 9).id, V (wf 10).id, V (wf 11).id⟩, ⟨V (wf 12).id, V (wf 13).id, V (wf 14).id, V (wf 15).id⟩,
      ⟨V (wf 16).id, V (wf 17).id, V (wf 18).id, V (wf 19).id⟩] := by
    rw [← hvckey]
    simpa only [chain, List.map_cons, List.map_nil, DW.v, blk, wf, x] using hfactEq
  refine ⟨by omega, hr, (blk 0).v V, (blk 1).v V, (blk 12).v V,
    (blk 3).v V, (blk 4).v V, (blk 5).v V, (blk 6).v V, V (x 8).id, V (x 9).id,
    ⟨(blk 7).v V, (blk 8).v V, (blk 9).v V, (dwAt 6).v V⟩,
    ⟨dir1.v V, (blk 8).v V, (blk 9).v V, (dwAt 6).v V⟩,
    fun i => V (wf i).id, (blk 10).v V, (blk 11).v V, fact.v V, V (x 10).id,
    hcfgDw.symm.trans hcfgEq, hcfgAsk, rfl, rfl, rfl, rfl,
    hpreDw.symm.trans (by rw [← hcfgDw]; exact hvpre),
    by rw [← hcfgDw]; exact hpreAsk,
    by rw [← hcfgDw]; exact hpostAsk,
    hretPost.trans hpostCommit, hretOuts,
    hand, hmul, hslotEq rfl, hd0Q, (hdirSame rfl).trans hd0Eq, dir1Q, dir1Eq,
    hfact', hpinNe, hbasePos, hans⟩

private theorem entryM_edit_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es (entryM .edit) (fun r m _ =>
      n ≤ m ∧ r.id < m ∧ DirectoryRun H Q C mem .edit ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold entryM
  refine (editBody_bwp hs Edit.circuit Edit.prior Edit.next hn).weaken ?_
  intro r m _ _ ⟨le, hr, tx, key, inst, auth, editPin, gatePin, studioPin, nonce, slot,
    preF, postF, w, meta0, meta1, fact, base, hcfg, hcfgA, hpc, hpoc, hst, hdrs, hpre, hpreA,
    hpostA, hretP, hretO, hand, hmul, hslot, hq0, hdir0, hq1, hdir1, hfact, hne, hpos, hans⟩
  exact ⟨le, hr, tx, key, inst, auth, editPin, gatePin, studioPin, nonce, slot, preF, postF,
    hcfg, hcfgA, hpc, hpoc, hst, hpre, hpreA, hpostA, hretP, hretO,
    w, meta0, meta1, fact, base, hand, hmul, hslot, hq0, hdir0, hq1, hdir1, hdrs, hfact, hne, hpos, hans⟩

private theorem scopedBody_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (vc : SlabCircuit) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es
      (do
        let zero ← constW 0#64
        let z : DW := ⟨zero, zero, zero, zero⟩
        let header := (← cellsM zero 26).toArray
        let x := fun i => header[i]?.getD zero
        let block := fun i => (⟨x (4 * i), x (4 * i + 1), x (4 * i + 2), x (4 * i + 3)⟩ : DW)
        let tx := block 0
        let key := block 1
        let nonce := x 8
        let slot := x 9
        let config ← chainM z [block 3, block 4, block 5, block 6]
        sameD config (dwAt 6)
        let pre ← commitM (block 7) (block 8) (block 9) config
        sameD pre (dwAt 2)
        let data ← constW 26#64
        let values := (← cellsM data (28 + 512)).toArray
        let w := fun i => values[i]?.getD zero
        let dg := fun i => (⟨w i, w (i + 1), w (i + 2), w (i + 3)⟩ : DW)
        requireEqW (w 47) zero
        requireLeW slot (w 41)
        let scope := dg 19
        let tag := dg 23
        let old := dg 52
        let fresh ← insertM scope tag old z (fun i => dg (56 + 4 * i))
        let vk ← Mosaic.constantKey vc
        let fact ← chainM z (vk :: block 10 :: (List.range 13).map (fun j => dg (4 * j)))
        sameD (block 9) (← hashD (block 10) (← hashD (block 11) old))
        let history ← hashD (block 11) fact
        let doors ← hashD (block 10) (← hashD history fresh)
        let post ← commitM (block 7) (block 8) doors config
        let code ← constW Kind.scoped.code
        let bound ← chainM pre [block 12, tx, key, ⟨nonce, slot, code, zero⟩]
        requireW (← ~w (← eqD (block 5) z))
        requireLtW zero (x 10)
        requireChildM (x 10) (block 5) config bound (← hashD post fact)
        resultM post tx key (block 12) nonce slot zero)
      (fun r m _ => n ≤ m ∧ r.id < m ∧
        ∃ (tx key inst authority editPin gatePin studioPin : Dg) (nonce slot : Word)
          (preF postF : Frame) (w : Nat → Word) (standing history old fresh fact : Dg) (base : Word),
          (dwAt 6).v V = chain H [authority, editPin, gatePin, studioPin] ∧
          ChainIn H Q Dg.zero [authority, editPin, gatePin, studioPin] ∧
          preF.config = (dwAt 6).v V ∧ postF.config = (dwAt 6).v V ∧
          postF.studio = preF.studio ∧ postF.directory = preF.directory ∧
          (dwAt 2).v V = preF.commit H ∧ preF.AskedIn H Q ∧ postF.AskedIn H Q ∧
          recAt mem (mem (V r.id)).1 = postF.commit H ∧
          (List.range 17).map (spineWord mem (mem (V r.id)).2) =
            [0#64, 0#64, 0#64] ++ tx.words ++ [nonce, slot] ++ key.words ++ inst.words ∧
          w 47 = 0#64 ∧ slot.toNat ≤ (w 41).toNat ∧
          EntersTag H Q ⟨w 19, w 20, w 21, w 22⟩ ⟨w 23, w 24, w 25, w 26⟩ old fresh ∧
          fact = chain H (circuitVk vc :: standing ::
            (List.range 13).map (fun j => ⟨w (4 * j), w (4 * j + 1), w (4 * j + 2), w (4 * j + 3)⟩)) ∧
          Q history old ∧ Q standing (H history old) ∧ preF.doors = H standing (H history old) ∧
          Q history fact ∧ Q (H history fact) fresh ∧ Q standing (H (H history fact) fresh) ∧
          postF.doors = H standing (H (H history fact) fresh) ∧
          gatePin ≠ Dg.zero ∧ 0 < base.toNat ∧
          Answers C mem base gatePin ((dwAt 6).v V)
            (chainFrom H ((dwAt 2).v V) [inst, tx, key, ⟨nonce, slot, Kind.scoped.code, 0#64⟩])
            (H (postF.commit H) fact)) := by
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro zero n₁ _ _ ⟨l₁, hzero, _, hvzero⟩
  have hzv : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := Dg.ext hvzero hvzero hvzero hvzero
  refine SemBWP.step (cellsM_bwp 26 hzero) ?_
  intro hdr n₂ _ _ ⟨l₂, _, hhdr⟩
  let x : Nat → Wire := fun i => hdr.toArray[i]?.getD zero
  let blk : Nat → DW := fun i => ⟨x (4 * i), x (4 * i + 1), x (4 * i + 2), x (4 * i + 3)⟩
  have hxlt : ∀ i, (x i).id < n₂ := arrayGetD_lt hhdr (Nat.lt_of_lt_of_le hzero l₂)
  have hblt : ∀ i, (blk i).Lt n₂ := fun i => ⟨hxlt (4 * i), hxlt (4 * i + 1), hxlt (4 * i + 2), hxlt (4 * i + 3)⟩
  refine SemBWP.step (chainM_bwp hs _ (dw_rep_lt (Nat.lt_of_lt_of_le hzero l₂)) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> exact hblt _)) ?_
  intro config n₃ _ _ ⟨l₃, hcfg, hvcfg⟩
  obtain ⟨hcfgEq, hcfgAsk⟩ := hvcfg rfl
  rw [hzv] at hcfgEq hcfgAsk
  refine SemBWP.step (sameD_bwp hcfg (dwAt_lt (by omega))) ?_
  intro _ n₄ _ _ ⟨l₄, hcfgSame⟩
  have hcfgDw : config.v V = (dwAt 6).v V := hcfgSame rfl
  refine SemBWP.step (commitM_bwp hs ((hblt 7).mono (by omega)) ((hblt 8).mono (by omega))
    ((hblt 9).mono (by omega)) (hcfg.mono l₄)) ?_
  intro pre n₅ _ _ ⟨l₅, hpre, hvpre, hpreAsk⟩
  refine SemBWP.step (sameD_bwp hpre (dwAt_lt (by omega))) ?_
  intro _ n₆ _ _ ⟨l₆, hpreSame⟩
  have hpreDw : pre.v V = (dwAt 2).v V := hpreSame rfl
  refine (SemBWP.of_semWP (wp_constW 26#64)).step ?_
  intro data n₇ _ _ ⟨l₇, hdata, _, _⟩
  refine SemBWP.step (cellsM_bwp (28 + 512) hdata) ?_
  intro vals n₈ _ _ ⟨l₈, _, hvals⟩
  let wf : Nat → Wire := fun i => vals.toArray[i]?.getD zero
  have hwlt : ∀ i, (wf i).id < n₈ := arrayGetD_lt hvals (Nat.lt_of_lt_of_le hzero (by omega))
  refine (SemBWP.of_semWP (wp_requireEqW (hwlt 47) (Nat.lt_of_lt_of_le hzero (by omega)))).step ?_
  intro _ n₉ _ _ ⟨l₉, _, hpad⟩
  refine (SemBWP.of_semWP (wp_requireLeW (Nat.lt_of_lt_of_le (hxlt 9) (by omega))
    (Nat.lt_of_lt_of_le (hwlt 41) (Nat.le_of_lt l₉)))).step ?_
  intro _ n₁₀ _ _ ⟨l₁₀, _, hexp⟩
  have hle810 : n₈ ≤ n₁₀ := by omega
  refine SemBWP.step (insertM_bwp hs ((dw_array_lt hwlt 19).mono hle810)
    ((dw_array_lt hwlt 23).mono hle810) ((dw_array_lt hwlt 52).mono hle810)
    (dw_rep_lt (Nat.lt_of_lt_of_le hzero (by omega))) hzv
    (fun i _ => (dw_array_lt hwlt (56 + 4 * i)).mono hle810)) ?_
  intro fresh n₁₁ _ _ ⟨l₁₁, hfresh, hent⟩
  refine SemBWP.step (constantKey_bwp vc) ?_
  intro vk n₁₂ _ _ ⟨l₁₂, hvk, hvvk⟩
  have hle812 : n₈ ≤ n₁₂ := by omega
  have hle212 : n₂ ≤ n₁₂ := by omega
  refine SemBWP.step (chainM_bwp hs _ (dw_rep_lt (Nat.lt_of_lt_of_le hzero (by omega))) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hvk
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (hblt 10).mono hle212
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact (dw_array_lt hwlt (4 * j)).mono hle812)) ?_
  intro fact n₁₃ _ _ ⟨l₁₃, hfact, hvfact⟩
  obtain ⟨hfactEq, _⟩ := hvfact rfl
  rw [hzv] at hfactEq
  refine SemBWP.step (hashD_bwp hs ((hblt 11).mono (by omega)) ((dw_array_lt hwlt 52).mono (by omega))) ?_
  intro ho n₁₄ _ _ ⟨l₁₄, hho, hvho⟩
  obtain ⟨hoEq, hoQ⟩ := hvho rfl
  refine SemBWP.step (hashD_bwp hs ((hblt 10).mono (by omega)) hho) ?_
  intro d0 n₁₅ _ _ ⟨l₁₅, hd0, hvd0⟩
  obtain ⟨d0Eq, d0Q⟩ := hvd0 rfl
  refine SemBWP.step (sameD_bwp ((hblt 9).mono (by omega)) hd0) ?_
  intro _ n₁₆ _ _ ⟨l₁₆, hdoorsSame⟩
  refine SemBWP.step (hashD_bwp hs ((hblt 11).mono (by omega)) (hfact.mono (by omega))) ?_
  intro hist1 n₁₇ _ _ ⟨l₁₇, hhist1, hvhist1⟩
  obtain ⟨hist1Eq, hist1Q⟩ := hvhist1 rfl
  refine SemBWP.step (hashD_bwp hs hhist1 (hfresh.mono (by omega))) ?_
  intro hf1 n₁₈ _ _ ⟨l₁₈, hhf1, hvhf1⟩
  obtain ⟨hf1Eq, hf1Q⟩ := hvhf1 rfl
  refine SemBWP.step (hashD_bwp hs ((hblt 10).mono (by omega)) hhf1) ?_
  intro doors1 n₁₉ _ _ ⟨l₁₉, hdoors1, hvdoors1⟩
  obtain ⟨doors1Eq, doors1Q⟩ := hvdoors1 rfl
  refine SemBWP.step (commitM_bwp hs ((hblt 7).mono (by omega)) ((hblt 8).mono (by omega))
    hdoors1 (hcfg.mono (by omega))) ?_
  intro post n₂₀ _ _ ⟨l₂₀, hpost, hvpost, hpostAsk⟩
  refine requireNonsealChild_cont_bwp hs Kind.scoped.code (hpre.mono (by omega)) hpost
    (hfact.mono (by omega)) ((hblt 12).mono (by omega)) ((hblt 0).mono (by omega))
    ((hblt 1).mono (by omega)) ((hblt 5).mono (by omega)) (hcfg.mono (by omega))
    (dw_rep_lt (Nat.lt_of_lt_of_le hzero (by omega)))
    (Nat.lt_of_lt_of_le (hxlt 8) (by omega)) (Nat.lt_of_lt_of_le (hxlt 9) (by omega))
    (Nat.lt_of_lt_of_le (hxlt 10) (by omega)) (Nat.lt_of_lt_of_le hzero (by omega)) hzv hvzero
    fun n₂₁ _ l₂₁ hpinNe hbasePos hans => ?_
  refine (resultM_bwp (hpost.mono l₂₁) ((hblt 0).mono (by omega)) ((hblt 1).mono (by omega))
    ((hblt 12).mono (by omega)) (Nat.lt_of_lt_of_le (hxlt 8) (by omega))
    (Nat.lt_of_lt_of_le (hxlt 9) (by omega)) (Nat.lt_of_lt_of_le hzero (by omega)) hvzero).weaken ?_
  intro r m _ _ ⟨l₂₂, hr, hretPost, hretOuts⟩
  have hpostCommit : post.v V = ({ directory := (blk 7).v V, studio := (blk 8).v V, doors := doors1.v V, config := (dwAt 6).v V } : Frame).commit H := by
    rw [← hcfgDw]; exact hvpost
  rw [hcfgDw, hpreDw, hpostCommit] at hans
  rw [hoEq] at d0Eq d0Q
  rw [hist1Eq] at hf1Eq hf1Q
  rw [hf1Eq] at doors1Eq doors1Q
  have hfact' : fact.v V = chain H (circuitVk vc :: (blk 10).v V ::
      (List.range 13).map (fun j => ⟨V (wf (4 * j)).id, V (wf (4 * j + 1)).id,
        V (wf (4 * j + 2)).id, V (wf (4 * j + 3)).id⟩)) := by
    rw [← hvvk]
    simpa only [chain, List.map_cons, List.map_map, Function.comp_def, DW.v, blk, wf, x] using hfactEq
  refine ⟨by omega, hr, (blk 0).v V, (blk 1).v V, (blk 12).v V,
    (blk 3).v V, (blk 4).v V, (blk 5).v V, (blk 6).v V, V (x 8).id, V (x 9).id,
    ⟨(blk 7).v V, (blk 8).v V, (blk 9).v V, (dwAt 6).v V⟩,
    ⟨(blk 7).v V, (blk 8).v V, doors1.v V, (dwAt 6).v V⟩,
    fun i => V (wf i).id, (blk 10).v V, (blk 11).v V,
    ⟨V (wf 52).id, V (wf 53).id, V (wf 54).id, V (wf 55).id⟩, fresh.v V, fact.v V, V (x 10).id,
    hcfgDw.symm.trans hcfgEq, hcfgAsk, rfl, rfl, rfl, rfl,
    hpreDw.symm.trans (by rw [← hcfgDw]; exact hvpre),
    by rw [← hcfgDw]; exact hpreAsk,
    by rw [← hcfgDw]; exact hpostAsk,
    hretPost.trans hpostCommit, hretOuts,
    (hpad rfl).trans hvzero, hexp rfl, hent, hfact',
    hoQ, d0Q, (hdoorsSame rfl).trans d0Eq, hist1Q, hf1Q, doors1Q, doors1Eq,
    hpinNe, hbasePos, hans⟩

private theorem entryM_scoped_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es (entryM .scoped) (fun r m _ =>
      n ≤ m ∧ r.id < m ∧ DirectoryRun H Q C mem .scoped ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold entryM
  refine (scopedBody_bwp hs (PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2) hn).weaken ?_
  intro r m _ _ ⟨le, hr, tx, key, inst, auth, editPin, gatePin, studioPin, nonce, slot,
    preF, postF, w, standing, history, old, fresh, fact, base, hcfg, hcfgA, hpc, hpoc,
    hst, hdir, hpre, hpreA, hpostA, hretP, hretO, hpad, hexp, hent, hfact, hoQ, d0Q, hd0,
    h1Q, hf1Q, hd1Q, hd1, hne, hpos, hans⟩
  exact ⟨le, hr, tx, key, inst, auth, editPin, gatePin, studioPin, nonce, slot, preF, postF,
    hcfg, hcfgA, hpc, hpoc, hst, hpre, hpreA, hpostA, hretP, hretO,
    w, standing, history, old, fresh, fact, base, hpad, hexp, hent, hfact, hoQ, d0Q, hd0,
    h1Q, hf1Q, hd1Q, hd1, hdir, hne, hpos, hans⟩

set_option maxHeartbeats 800000 in
private theorem tradeBody_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (vc : SlabCircuit) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es
      (do
        let zero ← constW 0#64
        let z : DW := ⟨zero, zero, zero, zero⟩
        let header := (← cellsM zero 26).toArray
        let x := fun i => header[i]?.getD zero
        let block := fun i => (⟨x (4 * i), x (4 * i + 1), x (4 * i + 2), x (4 * i + 3)⟩ : DW)
        let tx := block 0
        let key := block 1
        let nonce := x 8
        let slot := x 9
        let config ← chainM z [block 3, block 4, block 5, block 6]
        sameD config (dwAt 6)
        let pre ← commitM (block 7) (block 8) (block 9) config
        sameD pre (dwAt 2)
        let data ← constW 26#64
        let values := (← cellsM data 28).toArray
        let w := fun i => values[i]?.getD zero
        let dg := fun i => (⟨w i, w (i + 1), w (i + 2), w (i + 3)⟩ : DW)
        requireEqW (w 47) zero
        requireLeW slot (w 41)
        let scope := dg 19
        let tag := dg 23
        let old := dg 52
        sameD scope z
        sameD tag z
        requireW (← ~w (← eqD (dg 43) z))
        let vk ← Mosaic.constantKey vc
        let fact ← chainM z (vk :: block 10 :: (List.range 13).map (fun j => dg (4 * j)))
        sameD (block 9) (← hashD (block 10) (← hashD (block 11) old))
        let history ← hashD (block 11) fact
        let doors ← hashD (block 10) (← hashD history old)
        let post ← commitM (block 7) (block 8) doors config
        let code ← constW Kind.trade.code
        let bound ← chainM pre [block 12, tx, key, ⟨nonce, slot, code, zero⟩]
        requireW (← ~w (← eqD (block 5) z))
        requireLtW zero (x 10)
        requireChildM (x 10) (block 5) config bound (← hashD post fact)
        resultM post tx key (block 12) nonce slot zero)
      (fun r m _ => n ≤ m ∧ r.id < m ∧
        ∃ (tx key inst authority editPin gatePin studioPin : Dg) (nonce slot : Word)
          (preF postF : Frame) (w : Nat → Word) (standing history old fact : Dg) (base : Word),
          (dwAt 6).v V = chain H [authority, editPin, gatePin, studioPin] ∧
          ChainIn H Q Dg.zero [authority, editPin, gatePin, studioPin] ∧
          preF.config = (dwAt 6).v V ∧ postF.config = (dwAt 6).v V ∧
          postF.studio = preF.studio ∧ postF.directory = preF.directory ∧
          (dwAt 2).v V = preF.commit H ∧ preF.AskedIn H Q ∧ postF.AskedIn H Q ∧
          recAt mem (mem (V r.id)).1 = postF.commit H ∧
          (List.range 17).map (spineWord mem (mem (V r.id)).2) =
            [0#64, 0#64, 0#64] ++ tx.words ++ [nonce, slot] ++ key.words ++ inst.words ∧
          w 47 = 0#64 ∧ slot.toNat ≤ (w 41).toNat ∧
          (⟨w 19, w 20, w 21, w 22⟩ : Dg) = Dg.zero ∧
          (⟨w 23, w 24, w 25, w 26⟩ : Dg) = Dg.zero ∧
          (⟨w 43, w 44, w 45, w 46⟩ : Dg) ≠ Dg.zero ∧
          fact = chain H (circuitVk vc :: standing ::
            (List.range 13).map (fun j => ⟨w (4 * j), w (4 * j + 1), w (4 * j + 2), w (4 * j + 3)⟩)) ∧
          Q history old ∧ Q standing (H history old) ∧ preF.doors = H standing (H history old) ∧
          Q history fact ∧ Q (H history fact) old ∧ Q standing (H (H history fact) old) ∧
          postF.doors = H standing (H (H history fact) old) ∧
          gatePin ≠ Dg.zero ∧ 0 < base.toNat ∧
          Answers C mem base gatePin ((dwAt 6).v V)
            (chainFrom H ((dwAt 2).v V) [inst, tx, key, ⟨nonce, slot, Kind.trade.code, 0#64⟩])
            (H (postF.commit H) fact)) := by
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro zero n₁ _ _ ⟨l₁, hzero, _, hvzero⟩
  have hzv : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := Dg.ext hvzero hvzero hvzero hvzero
  refine SemBWP.step (cellsM_bwp 26 hzero) ?_
  intro hdr n₂ _ _ ⟨l₂, _, hhdr⟩
  let x : Nat → Wire := fun i => hdr.toArray[i]?.getD zero
  let blk : Nat → DW := fun i => ⟨x (4 * i), x (4 * i + 1), x (4 * i + 2), x (4 * i + 3)⟩
  have hxlt : ∀ i, (x i).id < n₂ := arrayGetD_lt hhdr (Nat.lt_of_lt_of_le hzero l₂)
  have hblt : ∀ i, (blk i).Lt n₂ := fun i => ⟨hxlt (4 * i), hxlt (4 * i + 1), hxlt (4 * i + 2), hxlt (4 * i + 3)⟩
  refine SemBWP.step (chainM_bwp hs _ (dw_rep_lt (Nat.lt_of_lt_of_le hzero l₂)) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> exact hblt _)) ?_
  intro config n₃ _ _ ⟨l₃, hcfg, hvcfg⟩
  obtain ⟨hcfgEq, hcfgAsk⟩ := hvcfg rfl
  rw [hzv] at hcfgEq hcfgAsk
  refine SemBWP.step (sameD_bwp hcfg (dwAt_lt (by omega))) ?_
  intro _ n₄ _ _ ⟨l₄, hcfgSame⟩
  have hcfgDw : config.v V = (dwAt 6).v V := hcfgSame rfl
  refine SemBWP.step (commitM_bwp hs ((hblt 7).mono (by omega)) ((hblt 8).mono (by omega))
    ((hblt 9).mono (by omega)) (hcfg.mono l₄)) ?_
  intro pre n₅ _ _ ⟨l₅, hpre, hvpre, hpreAsk⟩
  refine SemBWP.step (sameD_bwp hpre (dwAt_lt (by omega))) ?_
  intro _ n₆ _ _ ⟨l₆, hpreSame⟩
  have hpreDw : pre.v V = (dwAt 2).v V := hpreSame rfl
  refine (SemBWP.of_semWP (wp_constW 26#64)).step ?_
  intro data n₇ _ _ ⟨l₇, hdata, _, _⟩
  refine SemBWP.step (cellsM_bwp 28 hdata) ?_
  intro vals n₈ _ _ ⟨l₈, _, hvals⟩
  let wf : Nat → Wire := fun i => vals.toArray[i]?.getD zero
  have hwlt : ∀ i, (wf i).id < n₈ := arrayGetD_lt hvals (Nat.lt_of_lt_of_le hzero (by omega))
  refine (SemBWP.of_semWP (wp_requireEqW (hwlt 47) (Nat.lt_of_lt_of_le hzero (by omega)))).step ?_
  intro _ n₉ _ _ ⟨l₉, _, hpad⟩
  refine (SemBWP.of_semWP (wp_requireLeW (Nat.lt_of_lt_of_le (hxlt 9) (by omega))
    (Nat.lt_of_lt_of_le (hwlt 41) (Nat.le_of_lt l₉)))).step ?_
  intro _ n₁₀ _ _ ⟨l₁₀, _, hexp⟩
  refine SemBWP.step (sameD_bwp ((dw_array_lt hwlt 19).mono (by omega))
    (dw_rep_lt (Nat.lt_of_lt_of_le hzero (by omega)))) ?_
  intro _ n₁₁a _ _ ⟨l₁₁a, hscopeZ⟩
  refine SemBWP.step (sameD_bwp ((dw_array_lt hwlt 23).mono (by omega))
    (dw_rep_lt (Nat.lt_of_lt_of_le hzero (by omega)))) ?_
  intro _ n₁₁b _ _ ⟨l₁₁b, htagZ⟩
  refine neZeroD_cont_bwp ((dw_array_lt hwlt 43).mono (by omega))
    (dw_rep_lt (Nat.lt_of_lt_of_le hzero (by omega))) fun n₁₁ _ l₁₁ hportNe => ?_
  refine SemBWP.step (constantKey_bwp vc) ?_
  intro vk n₁₂ _ _ ⟨l₁₂, hvk, hvvk⟩
  have hle812 : n₈ ≤ n₁₂ := by omega
  have hle212 : n₂ ≤ n₁₂ := by omega
  refine SemBWP.step (chainM_bwp hs _ (dw_rep_lt (Nat.lt_of_lt_of_le hzero (by omega))) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hvk
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (hblt 10).mono hle212
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact (dw_array_lt hwlt (4 * j)).mono hle812)) ?_
  intro fact n₁₃ _ _ ⟨l₁₃, hfact, hvfact⟩
  obtain ⟨hfactEq, _⟩ := hvfact rfl
  rw [hzv] at hfactEq
  refine SemBWP.step (hashD_bwp hs ((hblt 11).mono (by omega)) ((dw_array_lt hwlt 52).mono (by omega))) ?_
  intro ho n₁₄ _ _ ⟨l₁₄, hho, hvho⟩
  obtain ⟨hoEq, hoQ⟩ := hvho rfl
  refine SemBWP.step (hashD_bwp hs ((hblt 10).mono (by omega)) hho) ?_
  intro d0 n₁₅ _ _ ⟨l₁₅, hd0, hvd0⟩
  obtain ⟨d0Eq, d0Q⟩ := hvd0 rfl
  refine SemBWP.step (sameD_bwp ((hblt 9).mono (by omega)) hd0) ?_
  intro _ n₁₆ _ _ ⟨l₁₆, hdoorsSame⟩
  refine SemBWP.step (hashD_bwp hs ((hblt 11).mono (by omega)) (hfact.mono (by omega))) ?_
  intro hist1 n₁₇ _ _ ⟨l₁₇, hhist1, hvhist1⟩
  obtain ⟨hist1Eq, hist1Q⟩ := hvhist1 rfl
  refine SemBWP.step (hashD_bwp hs hhist1 ((dw_array_lt hwlt 52).mono (by omega))) ?_
  intro hf1 n₁₈ _ _ ⟨l₁₈, hhf1, hvhf1⟩
  obtain ⟨hf1Eq, hf1Q⟩ := hvhf1 rfl
  refine SemBWP.step (hashD_bwp hs ((hblt 10).mono (by omega)) hhf1) ?_
  intro doors1 n₁₉ _ _ ⟨l₁₉, hdoors1, hvdoors1⟩
  obtain ⟨doors1Eq, doors1Q⟩ := hvdoors1 rfl
  refine SemBWP.step (commitM_bwp hs ((hblt 7).mono (by omega)) ((hblt 8).mono (by omega))
    hdoors1 (hcfg.mono (by omega))) ?_
  intro post n₂₀ _ _ ⟨l₂₀, hpost, hvpost, hpostAsk⟩
  refine requireNonsealChild_cont_bwp hs Kind.trade.code (hpre.mono (by omega)) hpost
    (hfact.mono (by omega)) ((hblt 12).mono (by omega)) ((hblt 0).mono (by omega))
    ((hblt 1).mono (by omega)) ((hblt 5).mono (by omega)) (hcfg.mono (by omega))
    (dw_rep_lt (Nat.lt_of_lt_of_le hzero (by omega)))
    (Nat.lt_of_lt_of_le (hxlt 8) (by omega)) (Nat.lt_of_lt_of_le (hxlt 9) (by omega))
    (Nat.lt_of_lt_of_le (hxlt 10) (by omega)) (Nat.lt_of_lt_of_le hzero (by omega)) hzv hvzero
    fun n₂₁ _ l₂₁ hpinNe hbasePos hans => ?_
  refine (resultM_bwp (hpost.mono l₂₁) ((hblt 0).mono (by omega)) ((hblt 1).mono (by omega))
    ((hblt 12).mono (by omega)) (Nat.lt_of_lt_of_le (hxlt 8) (by omega))
    (Nat.lt_of_lt_of_le (hxlt 9) (by omega)) (Nat.lt_of_lt_of_le hzero (by omega)) hvzero).weaken ?_
  intro r m _ _ ⟨l₂₂, hr, hretPost, hretOuts⟩
  have hpostCommit : post.v V = ({ directory := (blk 7).v V, studio := (blk 8).v V, doors := doors1.v V, config := (dwAt 6).v V } : Frame).commit H := by
    rw [← hcfgDw]; exact hvpost
  rw [hcfgDw, hpreDw, hpostCommit] at hans
  rw [hoEq] at d0Eq d0Q
  rw [hist1Eq] at hf1Eq hf1Q
  rw [hf1Eq] at doors1Eq doors1Q
  rw [hzv] at hportNe
  have hfact' : fact.v V = chain H (circuitVk vc :: (blk 10).v V ::
      (List.range 13).map (fun j => ⟨V (wf (4 * j)).id, V (wf (4 * j + 1)).id,
        V (wf (4 * j + 2)).id, V (wf (4 * j + 3)).id⟩)) := by
    rw [← hvvk]
    simpa only [chain, List.map_cons, List.map_map, Function.comp_def, DW.v, blk, wf, x] using hfactEq
  refine ⟨by omega, hr, (blk 0).v V, (blk 1).v V, (blk 12).v V,
    (blk 3).v V, (blk 4).v V, (blk 5).v V, (blk 6).v V, V (x 8).id, V (x 9).id,
    ⟨(blk 7).v V, (blk 8).v V, (blk 9).v V, (dwAt 6).v V⟩,
    ⟨(blk 7).v V, (blk 8).v V, doors1.v V, (dwAt 6).v V⟩,
    fun i => V (wf i).id, (blk 10).v V, (blk 11).v V,
    ⟨V (wf 52).id, V (wf 53).id, V (wf 54).id, V (wf 55).id⟩, fact.v V, V (x 10).id,
    hcfgDw.symm.trans hcfgEq, hcfgAsk, rfl, rfl, rfl, rfl,
    hpreDw.symm.trans (by rw [← hcfgDw]; exact hvpre),
    by rw [← hcfgDw]; exact hpreAsk,
    by rw [← hcfgDw]; exact hpostAsk,
    hretPost.trans hpostCommit, hretOuts,
    (hpad rfl).trans hvzero, hexp rfl, (hscopeZ rfl).trans hzv, (htagZ rfl).trans hzv, hportNe,
    hfact', hoQ, d0Q, (hdoorsSame rfl).trans d0Eq, hist1Q, hf1Q, doors1Q, doors1Eq,
    hpinNe, hbasePos, hans⟩

private theorem entryM_trade_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es (entryM .trade) (fun r m _ =>
      n ≤ m ∧ r.id < m ∧ DirectoryRun H Q C mem .trade ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold entryM
  refine (tradeBody_bwp hs (PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2) hn).weaken ?_
  intro r m _ _ ⟨le, hr, tx, key, inst, auth, editPin, gatePin, studioPin, nonce, slot,
    preF, postF, w, standing, history, old, fact, base, hcfg, hcfgA, hpc, hpoc,
    hst, hdir, hpre, hpreA, hpostA, hretP, hretO, hpad, hexp, hscZ, htgZ, hptNe,
    hfact, hoQ, d0Q, hd0, h1Q, hf1Q, hd1Q, hd1, hne, hpos, hans⟩
  exact ⟨le, hr, tx, key, inst, auth, editPin, gatePin, studioPin, nonce, slot, preF, postF,
    hcfg, hcfgA, hpc, hpoc, hst, hpre, hpreA, hpostA, hretP, hretO,
    w, standing, history, old, fact, base, hpad, hexp, hscZ, htgZ, hptNe,
    hfact, hoQ, d0Q, hd0, h1Q, hf1Q, hd1Q, hd1, hdir, hne, hpos, hans⟩

/-- **Unified entry-region WP theorem** for all four directory/door books. -/
theorem entryM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (k : Kind) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es (entryM k) (fun r m _ =>
      n ≤ m ∧ r.id < m ∧ DirectoryRun H Q C mem k ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) :=
  match k with
  | .seal => entryM_seal_bwp hs hn
  | .edit => entryM_edit_bwp hs hn
  | .scoped => entryM_scoped_bwp hs hn
  | .trade => entryM_trade_bwp hs hn

/-! ## Book-level theorems (directly establishing `Frame.AskedIn`, `EntersTag`, `Answers`) -/

theorem book_nonseal_ids {k : Kind} (hk : k ≠ .seal) : (book k).srcs.map (·.regionId) = List.range 10 := by
  match k with
  | .seal => exact absurd rfl hk
  | .edit | .scoped | .trade =>
    change (machineBook.srcs ++ [SemM.regionC 9 _ 1 8 _]).map (·.regionId) = List.range 10
    rw [List.map_append, ids]
    simp only [List.map_cons, List.map_nil, regionC_id]
    rfl

/-- Every non-seal directory/door book embeds the exact `TransparentMachine` verifier. -/
theorem book_is_machine {k : Kind} (hk : k ≠ .seal) : IsMachine (book k) := by
  match k with
  | .seal => exact absurd rfl hk
  | .edit | .scoped | .trade =>
    have key := has_of (book _) 10 (by decide) (book_nonseal_ids hk)
    exact ⟨key 0 _ rfl, key 1 _ rfl, key 2 _ rfl, key 3 _ rfl, key 4 _ rfl, key 5 _ rfl, key 6 _ rfl, key 7 _ rfl, key 8 _ rfl⟩

private theorem book_nonseal_entrySrc {k : Kind} (hk : k ≠ .seal) {src : SemSrc}
    (hsrc : src ∈ (book k).srcs) (hid : BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (entryId k)) :
    src = SemM.regionC (entryId k) k.name 1 8 (entryM k) := by
  have hids := book_nonseal_ids hk
  have hsmall : ∀ s ∈ (book k).srcs, s.regionId < 2 ^ 64 := fun s hm => by
    have := List.mem_map_of_mem (f := (·.regionId)) hm
    rw [hids, List.mem_range] at this
    exact Nat.lt_trans this (by decide)
  have hEntry : entryId k = 9 := match k, hk with
    | .seal, h => absurd rfl h
    | .edit, _ => rfl
    | .scoped, _ => rfl
    | .trade, _ => rfl
  have hz : src.regionId = 9 := by
    have e := congrArg BitVec.toNat hid
    rw [hEntry] at e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hsmall src hsrc),
      Nat.mod_eq_of_lt (by decide)] at e
  have hget : (book k).srcs[9]? = some (SemM.regionC (entryId k) k.name 1 8 (entryM k)) := match k, hk with
    | .seal, h => absurd rfl h
    | .edit, _ => rfl
    | .scoped, _ => rfl
    | .trade, _ => rfl
  exact has_of (book k) 10 (by decide) hids 9 _ hget src hsrc (by rw [hz])

/-- **Whole-book soundness for all four directory/door books**: any accepted
`BookSem (book k) mem sponge r` from `entryId k` with status `0` produces a
`DirectoryRun` whose child calls derive in `BookSem (book k) mem sponge`. -/
theorem book_run {sponge : SpongeRel} (hs : IsComp H Q sponge) (k : Kind)
    (mem : Heap) (r : SRec) (hder : BookSem (book k) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 (entryId k)) (hst : r.status = 0#64) :
    DirectoryRun H Q (fun c => BookSem (book k) mem sponge c) mem k (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  cases hder with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid0, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hsrcEq : src = SemM.regionC (entryId k) k.name 1 8 (entryM k) := by
      by_cases hk : k = .seal
      · subst hk
        change src ∈ [SemM.regionC 0 "directory_seal" 1 8 (entryM .seal)] at hsrc
        exact List.mem_singleton.mp hsrc
      · exact book_nonseal_entrySrc hk hsrc (hid0.trans hreg)
    subst hsrcEq
    have hlog : ∀ qr ∈ (evalSrc (SemM.regionC (entryId k) k.name 1 8 (entryM k)) r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge (fun c => BookSem (book k) mem sponge c) qr := by
      intro qr hqr
      exact ⟨hlogOk qr hqr, fun c hc => hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩)⟩
    have res := meets_of_bwp (sponge := sponge) (K := fun c => BookSem (book k) mem sponge c) (mem := mem)
      (P := fun _ _ cs ret => DirectoryRun H Q (fun c => BookSem (book k) mem sponge c) mem k (dgAt cs 0) (dgAt cs 4) ret)
      (entryId k) k.name 1 8 (entryM k)
      (fun _ _ cs _ V es₁ _ _ hvc => by
        have hpre : (dwAt 2).v V = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
        have hcfg : (dwAt 6).v V = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
        exact (entryM_bwp hs k (Nat.le_refl 11)).weaken fun _ _ _ _ ⟨_, _, hrun⟩ => by rwa [hpre, hcfg] at hrun)
      r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hstatus.trans hst) hlog
    rwa [hret] at res

/-- **Direct establishment of `Frame.AskedIn`**: any accepted `BookSem (book k)`
opens both pre- and post-frames in `Q` with immutable `config` and `studio`. -/
theorem book_opens_frame {sponge : SpongeRel} (hs : IsComp H Q sponge) (k : Kind)
    (mem : Heap) (r : SRec) (hder : BookSem (book k) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 (entryId k)) (hst : r.status = 0#64) :
    ∃ preF postF : Frame,
      preF.AskedIn H Q ∧ postF.AskedIn H Q ∧
      dgAt r.carry 0 = preF.commit H ∧
      recAt mem (mem r.ret).1 = postF.commit H ∧
      preF.config = dgAt r.carry 4 ∧ postF.config = dgAt r.carry 4 ∧
      postF.studio = preF.studio := by
  obtain ⟨_, _, _, _, _, _, _, _, _, preF, postF, _, _, hpc, hpoc, hstEq, hpreEq, hpreA, hpostA, hretP, _, _⟩ :=
    book_run hs k mem r hder hreg hst
  exact ⟨preF, postF, hpreA, hpostA, hpreEq, hretP, hpc, hpoc, hstEq⟩

/-- **Direct establishment of `EntersTag`**: any accepted `BookSem (book .scoped)`
consumes an empty leaf at `H(scope, tag)` via a 256-level dual Merkle climb. -/
theorem book_scoped_enters_tag {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (mem : Heap) (r : SRec) (hder : BookSem (book .scoped) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 (entryId .scoped)) (hst : r.status = 0#64) :
    ∃ scope tag old fresh : Dg, EntersTag H Q scope tag old fresh := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    w, _, _, old, fresh, _, _, _, _, hent, _⟩ := book_run hs .scoped mem r hder hreg hst
  exact ⟨⟨w 19, w 20, w 21, w 22⟩, ⟨w 23, w 24, w 25, w 26⟩, old, fresh, hent⟩

/-- **Direct establishment of `Answers`**: any accepted `BookSem (book k)` for
`k ≠ .seal` invokes a real transparent child verifier pinned by a non-zero key. -/
theorem book_nonseal_answers {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (k : Kind) (hk : k ≠ .seal) (mem : Heap) (r : SRec)
    (hder : BookSem (book k) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 (entryId k)) (hst : r.status = 0#64) :
    ∃ (base : Word) (pin preReq postReq : Dg),
      pin ≠ Dg.zero ∧ 0 < base.toNat ∧
      Answers (fun c => BookSem (book k) mem sponge c) mem base pin (dgAt r.carry 4) preReq postReq := by
  obtain ⟨_, _, _, _, editPin, gatePin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pay⟩ :=
    book_run hs k mem r hder hreg hst
  match k with
  | .seal => exact absurd rfl hk
  | .edit =>
    obtain ⟨_, _, _, _, base, _, _, _, _, _, _, _, _, _, hne, hpos, hans⟩ := pay
    exact ⟨base, editPin, _, _, hne, hpos, hans⟩
  | .scoped =>
    obtain ⟨_, _, _, _, _, _, base, _, _, _, _, _, _, _, _, _, _, _, _, hne, hpos, hans⟩ := pay
    exact ⟨base, gatePin, _, _, hne, hpos, hans⟩
  | .trade =>
    obtain ⟨_, _, _, _, _, base, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne, hpos, hans⟩ := pay
    exact ⟨base, gatePin, _, _, hne, hpos, hans⟩

/-- **Direct composition of `BookSem (book .scoped)` with `credential_step`**:
an accepted `credential_scoped` run advances `CredentialLedger.Step` under the
receiver's verified admission and `uniformBlindVcCircuit 5 5 2` satisfaction,
preserving `Tracks` and permanently consuming `(scope, tag)`. -/
theorem scopedBook_credential_step {sponge : SpongeRel} (hs : IsComp H Q sponge) (nb : ¬ Book.Broken H Q)
    (mem : Heap) (r : SRec) (hder : BookSem (book .scoped) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 (entryId .scoped)) (hst : r.status = 0#64)
    (pol : CredentialGate.CredentialPolicy)
    (depth : pol.dCred = 5) (reg : pol.dReg = 5) (hops : pol.hops = 2)
    (dated : Nat → CredentialLedger.Scope) (standing : List CredentialLedger.Scope)
    (d : CredentialLedger.Doors) {f : Nat → Dg} (asked : TreeIn H Q 256 f)
    (tracked : Tracks H f d.book)
    (credLeaves regLeaves : PanZk.Pool.PoolSpend.Pool) (live : credLeaves ∈ d.trees)
    (hcred : ∀ j leaf, credLeaves j = some leaf → leaf.length = 4)
    (hregL : ∀ j leaf, regLeaves j = some leaf → leaf.length = 4)
    (era : CredentialGate.Era) (epoch : era.issuerEpoch = BitVec.ofNat 64 d.era)
    (credRoot : era.credRoot = PanZk.Pool.Pool5Spend.pool5Root pol.dCred credLeaves)
    (regRoot : era.regRoot = PanZk.Pool.Pool5Spend.pool5Root pol.dReg regLeaves)
    (hmatch : ∀ (slot : Word) (scope tag old : Dg),
      old = treeRoot H 256 f →
      ∃ s : CredentialGate.Statement,
        (scope.words = dated d.era ∨ scope.words ∈ standing) ∧
        s.scopeTag = tag.words ∧
        CredentialGate.Admits pol era scope.words slot s ∧
        ∃ wit, (PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2).Sat s.words wit) :
    ∃ (scope tag old fresh : Dg),
      old = treeRoot H 256 f →
      ∃ d' f', CredentialLedger.Step pol dated standing d (.act scope.words tag.words) d' ∧
        fresh = treeRoot H 256 f' ∧ TreeIn H Q 256 f' ∧ Tracks H f' d'.book := by
  obtain ⟨_, _, _, _, _, _, _, _, slot, _, _, _, _, _, _, _, _, _, _, _, _,
    w, _, _, old, fresh, _, _, _, _, hent, _⟩ := book_run hs .scoped mem r hder hreg hst
  refine ⟨⟨w 19, w 20, w 21, w 22⟩, ⟨w 23, w 24, w 25, w 26⟩, old, fresh, fun hold => ?_⟩
  obtain ⟨s, today, sameTag, adm, sat⟩ := hmatch slot ⟨w 19, w 20, w 21, w 22⟩ ⟨w 23, w 24, w 25, w 26⟩ old hold
  rw [hold] at hent
  exact credential_step nb asked hent pol depth reg hops dated standing d tracked today
    credLeaves regLeaves live hcred hregL era epoch credRoot regRoot slot s sameTag adm sat

/-- Any valid `Path H Q l i x y` with `i < 2 ^ l.length` extends any higher path from `y` to `r`. -/
theorem extendsPath_of_path {H : Comp} {Q : Asked} :
    ∀ (l : List Dg) (i : Nat) (x y : Dg), i < 2 ^ l.length → Path H Q l i x y → ExtendsPath H Q l i x y
  | [], i, x, y, hi, hp => by
    have hi0 : i = 0 := by simp at hi; omega
    rw [hi0, Path] at hp
    intro tail top root htail
    simpa [hi0, hp.2] using htail
  | s :: ls, i, x, y, hi, hp => by
    rw [List.length_cons, Nat.pow_succ] at hi
    rw [Path] at hp
    by_cases hbit : i % 2 = 1
    · simp only [hbit, ↓reduceIte] at hp
      have ih := extendsPath_of_path ls (i / 2) (H s x) y (by omega) hp.2
      intro tail top root htail
      have step := ih tail top root htail
      simp only [List.cons_append, List.length_cons, Nat.pow_succ, Nat.mul_right_comm (2 ^ ls.length) 2 top]
      rw [Path, show (i + 2 ^ ls.length * top * 2) % 2 = 1 by omega,
        show (i + 2 ^ ls.length * top * 2) / 2 = i / 2 + 2 ^ ls.length * top by omega]
      simp only [↓reduceIte]
      exact ⟨hp.1, step⟩
    · simp only [hbit, ↓reduceIte] at hp
      have ih := extendsPath_of_path ls (i / 2) (H x s) y (by omega) hp.2
      intro tail top root htail
      have step := ih tail top root htail
      simp only [List.cons_append, List.length_cons, Nat.pow_succ, Nat.mul_right_comm (2 ^ ls.length) 2 top]
      rw [Path, show (i + 2 ^ ls.length * top * 2) / 2 = i / 2 + 2 ^ ls.length * top by omega]
      simp only [show ¬((i + 2 ^ ls.length * top * 2) % 2 = 1) by omega, ↓reduceIte]
      exact ⟨hp.1, step⟩

/-- **Direct establishment of `ExtendsPath`**: both full 256-level spent-tag Merkle
climbs (`Dg.zero -> old` and `H scope tag -> fresh`) opened by an accepted
`BookSem (book .scoped)` run satisfy `ExtendsPath`. -/
theorem book_scoped_extends_path {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (mem : Heap) (r : SRec) (hder : BookSem (book .scoped) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 (entryId .scoped)) (hst : r.status = 0#64) :
    ∃ (scope tag old fresh : Dg) (l : List Dg),
      l.length = 256 ∧
      ExtendsPath H Q l (H scope tag).nat Dg.zero old ∧
      ExtendsPath H Q l (H scope tag).nat (H scope tag) fresh := by
  obtain ⟨scope, tag, old, fresh, _, l, hlen, hp0, hp1⟩ := book_scoped_enters_tag hs mem r hder hreg hst
  have hlt : (H scope tag).nat < 2 ^ l.length := by rw [hlen]; exact Dg.nat_lt _
  exact ⟨scope, tag, old, fresh, l, hlen,
    extendsPath_of_path l (H scope tag).nat Dg.zero old hlt hp0,
    extendsPath_of_path l (H scope tag).nat (H scope tag) fresh hlt hp1⟩

/-- The finite oracle log of the `n` self-compressions that build `emptyRoot H n x`. -/
def emptySpineAsked (H : Comp) (n : Nat) (x : Dg) : Asked :=
  fun a b => ∃ k < n, a = emptyRoot H k x ∧ b = emptyRoot H k x

/-- **Direct establishment of `emptyAsked`**: any asked-set containing the `n`
self-compressions along `emptyRoot H · x` satisfies `emptyAsked H Q n x`. -/
theorem emptyAsked_of_spine {H : Comp} {Q : Asked} :
    ∀ (n : Nat) (x : Dg), (∀ k < n, Q (emptyRoot H k x) (emptyRoot H k x)) → emptyAsked H Q n x
  | 0, _, _ => trivial
  | n + 1, x, h =>
    ⟨h 0 (Nat.zero_lt_succ n), emptyAsked_of_spine n (H x x) fun k hk => h (k + 1) (Nat.succ_lt_succ hk)⟩

/-- **Concrete genesis establishment of `emptyAsked`** at depth 256 for the finite
empty-tree spine log `emptySpineAsked H 256 Dg.zero`. -/
theorem emptyAsked_genesis (H : Comp) :
    emptyAsked H (emptySpineAsked H 256 Dg.zero) 256 Dg.zero :=
  emptyAsked_of_spine 256 Dg.zero fun k hk => ⟨k, hk, rfl, rfl⟩

/-- **Concrete genesis establishment of `TagHistory`** from the finite empty-tree
spine log `emptySpineAsked H 256 Dg.zero`. -/
theorem tagHistory_genesis (H : Comp) :
    TagHistory H (emptySpineAsked H 256 Dg.zero) [] (emptyRoot H 256 Dg.zero) :=
  TagHistory.empty (emptyAsked_genesis H)

/-- **Direct establishment of `TagHistory` (step)**: an accepted `BookSem (book .scoped)`
run opens the exact pre- and post-doors commitments `H standing (H history old)` and
`H standing (H (H history fact) fresh)` with `EntersTag H Q scope tag old fresh`,
extending any `TagHistory H Q past old` by `(scope, tag)`. -/
theorem book_scoped_extends_tagHistory {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (mem : Heap) (r : SRec) (hder : BookSem (book .scoped) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 (entryId .scoped)) (hst : r.status = 0#64)
    {past : List (Dg × Dg)} {rPrev : Dg} (earlier : TagHistory H Q past rPrev) :
    ∃ (preF postF : Frame) (standing history fact scope tag old fresh : Dg),
      dgAt r.carry 0 = preF.commit H ∧ recAt mem (mem r.ret).1 = postF.commit H ∧
      preF.doors = H standing (H history old) ∧
      postF.doors = H standing (H (H history fact) fresh) ∧
      EntersTag H Q scope tag old fresh ∧
      (old = rPrev → TagHistory H Q ((scope, tag) :: past) fresh) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, preF, postF, _, _, _, _, _, hpreEq, _, _, hretP, _,
    w, standing, history, old, fresh, fact, _, _, _, hent, _, _, _, hd0, _, _, _, hd1, _, _, _, _⟩ :=
    book_run hs .scoped mem r hder hreg hst
  exact ⟨preF, postF, standing, history, fact, ⟨w 19, w 20, w 21, w 22⟩, ⟨w 23, w 24, w 25, w 26⟩,
    old, fresh, hpreEq, hretP, hd0, hd1, hent, fun hold => TagHistory.act earlier (hold ▸ hent)⟩

/-- **Direct establishment of `TagHistory` (first admission)**: starting from
an empty-tree genesis log `emptyAsked H Q 256 Dg.zero`, an accepted `BookSem (book .scoped)`
run whose pre-doors spent-tag root is `emptyRoot H 256 Dg.zero` produces the
singleton `TagHistory H Q [(scope, tag)] fresh`. -/
theorem book_scoped_first_tagHistory {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (asked : emptyAsked H Q 256 Dg.zero)
    (mem : Heap) (r : SRec) (hder : BookSem (book .scoped) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 (entryId .scoped)) (hst : r.status = 0#64) :
    ∃ (preF postF : Frame) (standing history fact scope tag old fresh : Dg),
      dgAt r.carry 0 = preF.commit H ∧ recAt mem (mem r.ret).1 = postF.commit H ∧
      preF.doors = H standing (H history old) ∧
      postF.doors = H standing (H (H history fact) fresh) ∧
      EntersTag H Q scope tag old fresh ∧
      (old = emptyRoot H 256 Dg.zero → TagHistory H Q [(scope, tag)] fresh) :=
  book_scoped_extends_tagHistory hs mem r hder hreg hst (TagHistory.empty asked)

/-- **Direct establishment of `Tracks` (empty book)** for any leaf table `f`. -/
theorem tracks_empty (H : Comp) (f : Nat → Dg) :
    Tracks H f CredentialGate.Book.empty :=
  fun _ _ h => (List.not_mem_nil h).elim

/-- **Direct establishment of `Tracks` (non-empty step)**: recording a non-zero
digest `H scope tag` into leaf table `f` preserves `Tracks` across `b.acted`
and covers the newly acted `(scope, tag)` entry. -/
theorem tracks_insert {H : Comp} {f : Nat → Dg} {b : CredentialGate.Book}
    {scope tag : Dg} (ht : Tracks H f b) (hne : H scope tag ≠ Dg.zero) :
    Tracks H (Book.set f (H scope tag).nat (H scope tag)) ⟨(scope.words, tag.words) :: b.acted⟩ := by
  intro u v hmem
  simp only [Book.set]
  split
  · exact hne
  · rename_i hneIdx
    rcases List.mem_cons.mp hmem with h | h
    · obtain ⟨hu, hv⟩ := Prod.mk.inj h
      exact (hneIdx (by rw [Book.dg_of_words hu, Book.dg_of_words hv])).elim
    · exact ht u v h

/-- **Direct non-trivial establishment of `Tracks` (singleton book)** without
assuming `Tracks`. -/
theorem tracks_singleton {H : Comp} {f : Nat → Dg} {scope tag : Dg}
    (hne : H scope tag ≠ Dg.zero) :
    Tracks H (Book.set f (H scope tag).nat (H scope tag)) ⟨[(scope.words, tag.words)]⟩ :=
  tracks_insert (tracks_empty H f) hne

/-- **Direct `BookSem`-backed establishment of `Tracks`**: under collision-free `Q`,
an accepted `BookSem (book .scoped)` run produces a non-empty tracked book entry
at `H scope tag`. -/
theorem book_scoped_tracks_first {sponge : SpongeRel} (hs : IsComp H Q sponge) (nb : ¬ Book.Broken H Q)
    (mem : Heap) (r : SRec) (hder : BookSem (book .scoped) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 (entryId .scoped)) (hst : r.status = 0#64)
    (f : Nat → Dg) :
    ∃ scope tag : Dg,
      Tracks H (Book.set f (H scope tag).nat (H scope tag)) ⟨[(scope.words, tag.words)]⟩ := by
  obtain ⟨scope, tag, _, _, hent⟩ := book_scoped_enters_tag hs mem r hder hreg hst
  exact ⟨scope, tag, tracks_singleton (block_ne_zero nb hent.1)⟩

/-- **Real child proof extraction for any non-seal book**: an accepted
`BookSem (book k) mem (realSponge 12 dom) r` (`k ≠ .seal`) extracts a genuine
`TransparentMachine.IsProof` of the pinned receiver descriptor `D` (or a hash
collision on `nameOf 12`). -/
theorem book_receiver_proof {dom : UInt8} (hs : IsComp H Q (realSponge 12 dom))
    (k : Kind) (hk : k ≠ .seal) (mem : Heap) (r : SRec)
    (hder : BookSem (book k) mem (realSponge 12 dom) r)
    (hreg : r.region = BitVec.ofNat 64 (entryId k)) (hst : r.status = 0#64)
    (D : List Word) (c : Child) (desc : describes D c = true) :
    ∃ (base : Word) (pin preReq postReq : Dg),
      pin = dgS (fun j => (nameOf 12 D).getD j 0#64) 0 →
      (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
        ∃ S : Streams, IsProof c S ∧
          (∀ j w, c.stated[j]? = some w → Closing.outOf mem base (nameWords + j) = S 0 w) ∧
          dgS (Closing.outOf mem base) (nameWords + instAt) = dgAt r.carry 4 ∧
          dgS (Closing.outOf mem base) (nameWords + preAt) = preReq ∧
          dgS (Closing.outOf mem base) (nameWords + settledAt) = postReq := by
  obtain ⟨base, pin, preReq, postReq, _, _, hans⟩ := book_nonseal_answers hs k hk mem r hder hreg hst
  exact ⟨base, pin, preReq, postReq, fun hpin => receiver_proof (book_is_machine hk) hans D c desc hpin⟩

/-! ## Teeth (skip-proof and zero-pin refusal) -/

/-- No non-seal directory or credential book accepts without invoking a real
transparent child verifier proof pinned by its non-zero configuration key. -/
#tooth tooth_directory_nonseal_requires_child :
    ∀ {H : Comp} {Q : Asked} {sponge : SpongeRel}, IsComp H Q sponge →
      ∀ (k : Kind), k ≠ .seal → ∀ (mem : Heap) (r : SRec),
      BookSem (book k) mem sponge r →
      r.region = BitVec.ofNat 64 (entryId k) → r.status = 0#64 →
      ∃ (base : Word) (pin preReq postReq : Dg),
        pin ≠ Dg.zero ∧ 0 < base.toNat ∧
        Answers (fun c => BookSem (book k) mem sponge c) mem base pin (dgAt r.carry 4) preReq postReq :=
  fun hs k hk mem r hder hreg hst => book_nonseal_answers hs k hk mem r hder hreg hst

#assert_std_axioms linear_bwp rows_bwp constantKey_bwp resultM_bwp entryM_bwp
  book_nonseal_ids book_is_machine book_run book_opens_frame book_scoped_enters_tag
  extendsPath_of_path book_scoped_extends_path emptyAsked_of_spine emptyAsked_genesis
  tagHistory_genesis book_scoped_extends_tagHistory book_scoped_first_tagHistory
  tracks_empty tracks_insert tracks_singleton book_scoped_tracks_first
  book_nonseal_answers scopedBook_credential_step book_receiver_proof
  tooth_directory_nonseal_requires_child

end PanZk.Zkvm.SolanaSquared.DirectoryFrame
