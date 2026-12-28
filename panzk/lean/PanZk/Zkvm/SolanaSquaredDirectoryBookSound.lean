-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryHeader
import PanZk.Zkvm.SolanaSquaredDirectoryWebLeg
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

/-! ## Native 3-block edit digest & looped dual-tree step specifications -/

/-- Pure 17-word rate XOR into a 25-word sponge state. -/
def xorRate17 (blk st : List Word) : List Word :=
  List.zipWith (· ^^^ ·) blk st ++ st.drop blk.length

/-- Pure 3-block `TurboShake12` commitment of `w[base .. base+50)` with `clk` spliced at byte 381. -/
def editDigest (P : Permutation) (w : Nat → Word) (base : Nat) (clk : Word) : Dg :=
  let r0 := (List.range 17).map (fun i => w (base + i))
  let r1 := (List.range 17).map (fun i => w (base + 17 + i))
  let r2 := (List.range 13).map (fun i => w (base + 34 + i)) ++
    [w (base + 47) ^^^ (clk <<< 40), w (base + 48) ^^^ (clk >>> 24),
     w (base + 49) ^^^ 0x00001f0000000000#64, 0x8000000000000000#64]
  let s1 := P (r0 ++ List.replicate 8 0#64)
  let s2 := P (xorRate17 r1 s1)
  let s3 := P (xorRate17 r2 s2)
  ⟨s3.getD 0 0#64, s3.getD 1 0#64, s3.getD 2 0#64, s3.getD 3 0#64⟩

/-- Three chained `sponge` transitions computing the `DRGDIR/STATE/v3` commitment of
`w[base .. base+50)` with `clk` spliced at bytes `381..389`. -/
def SpongeEditDigest (sponge : SpongeRel) (w : Nat → Word) (base : Nat) (clk : Word) (out : Dg) : Prop :=
  let r0 := (List.range 17).map (fun i => w (base + i))
  let r1 := (List.range 17).map (fun i => w (base + 17 + i))
  let r2 := (List.range 13).map (fun i => w (base + 34 + i)) ++
    [w (base + 47) ^^^ (clk <<< 40), w (base + 48) ^^^ (clk >>> 24),
     w (base + 49) ^^^ 0x00001f0000000000#64, 0x8000000000000000#64]
  ∃ s1 s2 s3 : List Word,
    s1.length = 25 ∧ s2.length = 25 ∧ s3.length = 25 ∧
    sponge ((r0 ++ List.replicate 8 0#64) ++ s1) ∧
    sponge (xorRate17 r1 s1 ++ s2) ∧
    sponge (xorRate17 r2 s2 ++ s3) ∧
    out = ⟨s3.getD 0 0#64, s3.getD 1 0#64, s3.getD 2 0#64, s3.getD 3 0#64⟩

/-- Under any deterministic permutation `Book.IsPerm P sponge`, `SpongeEditDigest` pins
`out` uniquely to `editDigest P w base clk`. -/
theorem spongeEditDigest_of_isPerm {P : Permutation} {sponge : SpongeRel}
    (hp : Book.IsPerm P sponge) {w : Nat → Word} {base : Nat} {clk : Word} {out : Dg}
    (h : SpongeEditDigest sponge w base clk out) :
    out = editDigest P w base clk := by
  obtain ⟨s1, s2, s3, h1, h2, h3, hs1, hs2, hs3, hout⟩ := h
  have hr0 : ((List.range 17).map (fun i => w (base + i)) ++ List.replicate 8 0#64).length = 25 := by simp
  have hr1 : (xorRate17 ((List.range 17).map (fun i => w (base + 17 + i))) s1).length = 25 := by
    simp [xorRate17, h1]
  have hr2 : (xorRate17 ((List.range 13).map (fun i => w (base + 34 + i)) ++
      [w (base + 47) ^^^ (clk <<< 40), w (base + 48) ^^^ (clk >>> 24),
       w (base + 49) ^^^ 0x00001f0000000000#64, 0x8000000000000000#64]) s2).length = 25 := by
    simp [xorRate17, h2]
  have e1 : s1 = P ((List.range 17).map (fun i => w (base + i)) ++ List.replicate 8 0#64) := hp _ _ hr0 h1 hs1
  have e2 : s2 = P (xorRate17 ((List.range 17).map (fun i => w (base + 17 + i))) s1) := hp _ _ hr1 h2 hs2
  have e3 : s3 = P (xorRate17 ((List.range 13).map (fun i => w (base + 34 + i)) ++
      [w (base + 47) ^^^ (clk <<< 40), w (base + 48) ^^^ (clk >>> 24),
       w (base + 49) ^^^ 0x00001f0000000000#64, 0x8000000000000000#64]) s2) := hp _ _ hr2 h3 hs3
  subst e1; subst e2; subst e3; exact hout

private theorem permW_sponge_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {l : List Wire} (hl : ∀ w ∈ l, w.id < n) :
    SemBWP mem sponge C V g gVal n es (Book.permW l) (fun o n' _ =>
      n ≤ n' ∧ o.length = 25 ∧ (∀ w ∈ o, w.id < n') ∧
      sponge ((l.map fun w => V w.id) ++ (o.map fun w => V w.id))) := ⟨by
  intro hlen _ _ hAg _ hLog
  dsimp only [runSem, Book.permW] at hAg hLog ⊢
  let op : SOp := .hashAl (l.map (·.id)) 25
  let es' := estep es op
  change Agree V es' at hAg
  change ∀ qr ∈ es'.log, _ at hLog
  have hext : es.Extends es' := (estep_vals_len_and_extends es op rfl).2
  have hagree : ∀ k < es.vals.length, es.v k = V k := fun k hk => by
    obtain ⟨x, e⟩ := hext
    have := hAg k (by rw [e, List.length_append]; omega)
    rw [this]; unfold ESt.v
    rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  have hins : (l.map (·.id)).map es.v = l.map fun w => V w.id := by
    rw [List.map_map]
    exact List.map_congr_left fun w hw => hagree w.id (hlen ▸ hl w hw)
  have hes' : es' = (es.ask (.hash (l.map fun w => V w.id) 25)).pushAll ((List.range 25).map fun i => es.reply.getD i 0#64) := by
    simp only [es', op, estep, hashAlOp, hins]
  have hget : ∀ k < 25, V (n + k) = es.reply.getD k 0#64 := by
    intro k hk
    rw [hAg (n + k) (by rw [(estep_vals_len_and_extends es op rfl).1, hlen]; show n + k < n + 25; omega), hes']
    simp only [ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n + k - es.vals.length = k by omega]
    simp [hk]
  have hmem : (Query.hash (l.map fun w => V w.id) 25, es.reply) ∈ es'.log := by
    rw [hes']; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨hr, hs⟩ := (hLog _ hmem).1
  have hmap : ((List.range 25).map fun i => (⟨n + i⟩ : W .u64)).map (fun w => V w.id) = es.reply := by
    rw [List.map_map]
    apply List.ext_getElem
    · simp [hr]
    · intro i h₁ h₂
      have hi : i < 25 := by simpa using h₁
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      rw [hget i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]
  refine ⟨Nat.le_add_right _ _, ?_, ?_, ?_⟩
  · show ((List.range 25).map fun i => (⟨n + i⟩ : W .u64)).length = 25
    rw [List.length_map, List.length_range]
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    show n + i < n + 25
    have := List.mem_range.1 hi; omega
  · change sponge ((l.map fun w => V w.id) ++ ((List.range 25).map fun i => (⟨n + i⟩ : W .u64)).map (fun w => V w.id))
    rwa [hmap]⟩

private theorem xorRate17M_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} :
    ∀ (bs ss : List Wire) {n : Nat} {es : ESt},
      (∀ w ∈ bs, w.id < n) → (∀ w ∈ ss, w.id < n) →
      SemBWP mem sponge C V g true n es (xorRate17M bs ss) (fun o m _ =>
        n ≤ m ∧ o.length = ss.length ∧ (∀ w ∈ o, w.id < m) ∧
        o.map (fun w => V w.id) = xorRate17 (bs.map fun w => V w.id) (ss.map fun w => V w.id))
  | [], ss, n, es, _, hss => by
    unfold xorRate17M xorRate17
    exact .pure fun _ _ _ => ⟨Nat.le_refl n, rfl, hss, by simp⟩
  | _ :: _, [], n, es, _, _ => by
    unfold xorRate17M xorRate17
    exact .pure fun _ _ _ => ⟨Nat.le_refl n, rfl, (fun _ h => by cases h), by simp⟩
  | b :: bs, s :: ss, n, es, hbs, hss => by
    unfold xorRate17M
    have hb : b.id < n := hbs b List.mem_cons_self
    have hs' : s.id < n := hss s List.mem_cons_self
    refine (SemBWP.of_semWP (wp_xorW hb hs')).step ?_
    intro x n₁ _ _ ⟨l₁, hx, _, hvx⟩
    refine (xorRate17M_bwp bs ss
      (fun u hu => Nat.lt_of_lt_of_le (hbs u (List.mem_cons_of_mem _ hu)) (Nat.le_of_lt l₁))
      (fun u hu => Nat.lt_of_lt_of_le (hss u (List.mem_cons_of_mem _ hu)) (Nat.le_of_lt l₁))).step ?_
    intro rest n₂ _ _ ⟨l₂, hlen, hrest, hvrest⟩
    refine .pure fun _ _ _ => ⟨by omega, by simp [hlen], ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Nat.lt_of_lt_of_le hx l₂
      · exact hrest u hu
    · simp only [List.map_cons, hvx, hvrest, xorRate17, List.zipWith_cons_cons, List.length_cons,
        List.drop_succ_cons, List.cons_append]

private theorem editDigestM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {w : Nat → Wire} {base : Nat} {clock zero : Wire}
    (hw : ∀ i, (w i).id < n) (hclk : clock.id < n) (hz : zero.id < n) (hvz : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (editDigestM w base clock zero) (fun out m _ =>
      n ≤ m ∧ out.Lt m ∧ SpongeEditDigest sponge (fun i => V (w i).id) base (V clock.id) (out.v V)) := by
  unfold editDigestM
  refine (SemBWP.of_semWP (wp_shlW hclk)).step ?_
  intro c40 n₁ _ _ ⟨l₁, hc40, _, hvc40⟩
  refine (SemBWP.of_semWP (wp_xorW (Nat.lt_of_lt_of_le (hw (base + 47)) (Nat.le_of_lt l₁)) hc40)).step ?_
  intro w47 n₂ _ _ ⟨l₂, hw47, _, hvw47⟩
  refine (SemBWP.of_semWP (wp_shrW (Nat.lt_of_lt_of_le hclk (by omega)))).step ?_
  intro c24 n₃ _ _ ⟨l₃, hc24, _, hvc24⟩
  refine (SemBWP.of_semWP (wp_xorW (Nat.lt_of_lt_of_le (hw (base + 48)) (by omega)) hc24)).step ?_
  intro w48 n₄ _ _ ⟨l₄, hw48, _, hvw48⟩
  refine (SemBWP.of_semWP (wp_constW 0x00001f0000000000#64)).step ?_
  intro pad1 n₅ _ _ ⟨l₅, hpad1, _, hvpad1⟩
  refine (SemBWP.of_semWP (wp_xorW (Nat.lt_of_lt_of_le (hw (base + 49)) (by omega)) hpad1)).step ?_
  intro w49 n₆ _ _ ⟨l₆, hw49, _, hvw49⟩
  refine (SemBWP.of_semWP (wp_constW 0x8000000000000000#64)).step ?_
  intro w50 n₇ _ _ ⟨l₇, hw50, _, hvw50⟩
  have hle07 : n ≤ n₇ := by omega
  let r0 := (List.range 17).map (fun i => w (base + i))
  let r1 := (List.range 17).map (fun i => w (base + 17 + i))
  let r2 := (List.range 13).map (fun i => w (base + 34 + i)) ++ [w47, w48, w49, w50]
  have hr0lt : ∀ u ∈ r0 ++ List.replicate 8 zero, u.id < n₇ := by
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h; exact Nat.lt_of_lt_of_le (hw _) hle07
    · rw [List.mem_replicate.mp h |>.2]; exact Nat.lt_of_lt_of_le hz hle07
  refine (permW_sponge_bwp hr0lt).step ?_
  intro s1 n₈ _ _ ⟨l₈, hs1Len, hs1Lt, hs1Sp⟩
  have hr1lt : ∀ u ∈ r1, u.id < n₈ := fun u hu => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact Nat.lt_of_lt_of_le (hw _) (by omega)
  refine (xorRate17M_bwp r1 s1 hr1lt hs1Lt).step ?_
  intro x1 n₉ _ _ ⟨l₉, _, hx1Lt, hvx1⟩
  refine (permW_sponge_bwp hx1Lt).step ?_
  intro s2 n₁₀ _ _ ⟨l₁₀, hs2Len, hs2Lt, hs2Sp⟩
  have hr2lt : ∀ u ∈ r2, u.id < n₁₀ := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h; exact Nat.lt_of_lt_of_le (hw _) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> omega
  refine (xorRate17M_bwp r2 s2 hr2lt hs2Lt).step ?_
  intro x2 n₁₁ _ _ ⟨l₁₁, _, hx2Lt, hvx2⟩
  refine (permW_sponge_bwp hx2Lt).step ?_
  intro s3 n₁₂ _ _ ⟨l₁₂, hs3Len, hs3Lt, hs3Sp⟩
  have hgetLt : ∀ k, (s3.getD k zero).id < n₁₂ := fun k => by
    rw [List.getD_eq_getElem?_getD]
    cases h : s3[k]? with
    | none => exact Nat.lt_of_lt_of_le hz (by omega)
    | some u => exact hs3Lt u (List.mem_of_getElem? h)
  have hgetVal : ∀ k < 4, V (s3.getD k zero).id = (s3.map fun u => V u.id).getD k 0#64 := fun k hk => by
    have hk25 : k < s3.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk25,
      Option.map_some, Option.getD_some]
  change V c40.id = V clock.id <<< 40 at hvc40
  change V c24.id = V clock.id >>> 24 at hvc24
  refine .pure fun _ _ _ => ⟨by omega, ⟨hgetLt 0, hgetLt 1, hgetLt 2, hgetLt 3⟩, ?_⟩
  refine ⟨s1.map (fun u => V u.id), s2.map (fun u => V u.id), s3.map (fun u => V u.id),
    by simp [hs1Len], by simp [hs2Len], by simp [hs3Len], ?_, ?_, ?_, ?_⟩
  · simpa only [r0, List.map_append, List.map_map, Function.comp_def, List.map_replicate, hvz] using hs1Sp
  · rw [hvx1] at hs2Sp
    simpa only [r1, List.map_map, Function.comp_def] using hs2Sp
  · rw [hvx2] at hs3Sp
    simpa only [r2, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
      hvw47, hvc40, hvw48, hvc24, hvw49, hvpad1, hvw50] using hs3Sp
  · exact Dg.ext (hgetVal 0 (by decide)) (hgetVal 1 (by decide)) (hgetVal 2 (by decide)) (hgetVal 3 (by decide))

/-- Inductive contract for calls to `limbStepSrc` (region `10`, 1-level dual Merkle step). -/
def LimbCallOk (H : Comp) (Q : Asked) (mem : Heap) (c : SRec) : Prop :=
  c.region = BitVec.ofNat 64 cLimbStep → c.status = 0#64 →
  ∀ k : Nat, k < 64 → c.arg1 = BitVec.ofNat 64 (k + 1) →
    (c.carry.getD 8 0#64).toNat < 2 ^ (k + 1) →
    ∃ l : List Dg, l.length = k + 1 ∧
      ExtendsPath H Q l (c.carry.getD 8 0#64).toNat (dgAt c.carry 0) (recAt mem (mem c.ret).1) ∧
      ExtendsPath H Q l (c.carry.getD 8 0#64).toNat (dgAt c.carry 4) (recAt mem (mem c.ret).2)

private theorem shr1_toNat (x : Word) : (x >>> 1).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem extend_cons_loop {s a b x y : Dg} {l : List Dg} {i : Nat}
    (left : a = if decide (i % 2 = 1) then s else x)
    (right : b = if decide (i % 2 = 1) then x else s)
    (hash : Q a b) (h : ExtendsPath H Q l (i / 2) (H a b) y) :
    ExtendsPath H Q (s :: l) i x y := by
  intro tail hi r p
  have step := h tail hi r p
  simp only [List.cons_append, List.length_cons, Nat.pow_succ, Nat.mul_right_comm (2 ^ l.length) 2 hi]
  rw [Path, show (i + 2 ^ l.length * hi * 2) % 2 = i % 2 by omega,
    show (i + 2 ^ l.length * hi * 2) / 2 = i / 2 + 2 ^ l.length * hi by omega]
  by_cases bit : i % 2 = 1 <;> simp [bit] at left right ⊢ <;> subst a <;> subst b <;> exact ⟨hash, step⟩

private theorem limbStep_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (hn : 11 ≤ n)
    {k : Nat} (hk : k < 64) (hrem : V 1 = BitVec.ofNat 64 (k + 1))
    (hcur : (V 10).toNat < 2 ^ (k + 1))
    (hRec : ∀ c, C c → c.region = BitVec.ofNat 64 cLimbStep → c.status = 0#64 →
      k > 0 → c.arg1 = BitVec.ofNat 64 k → (c.carry.getD 8 0#64).toNat < 2 ^ k →
      ∃ l : List Dg, l.length = k ∧
        ExtendsPath H Q l (c.carry.getD 8 0#64).toNat (dgAt c.carry 0) (recAt mem (mem c.ret).1) ∧
        ExtendsPath H Q l (c.carry.getD 8 0#64).toNat (dgAt c.carry 4) (recAt mem (mem c.ret).2)) :
    SemBWP mem sponge C V g true n es limbStepProg (fun r m _ =>
      n ≤ m ∧ r.id < m ∧
      ∃ l : List Dg, l.length = k + 1 ∧
        ExtendsPath H Q l (V 10).toNat ((dwAt 2).v V) (recAt mem (mem (V r.id)).1) ∧
        ExtendsPath H Q l (V 10).toNat ((dwAt 6).v V) (recAt mem (mem (V r.id)).2)) := by
  unfold limbStepProg arg0W arg1W carryInW
  simp only [pure_bind]
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro zero n₁ _ _ ⟨l₁, hzero, _, hvzero⟩
  refine (SemBWP.of_semWP (wp_constW 1#64)).step ?_
  intro one n₂ _ _ ⟨l₂, hone, _, hvone⟩
  refine (SemBWP.of_semWP (wp_constW 2#64)).step ?_
  intro two n₃ _ _ ⟨l₃, htwo, _, hvtwo⟩
  refine SemBWP.step (cellsM_bwp 2 (show (⟨0⟩ : Wire).id < n₃ by dsimp; omega)) ?_
  intro sib n₄ _ _ ⟨l₄, _, hsib⟩
  have hsibGet : ∀ i, (sib.getD i zero).id < n₄ := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases h : sib[i]? with
    | none => exact Nat.lt_of_lt_of_le hzero (by omega)
    | some u => exact hsib u (List.mem_of_getElem? h)
  let s : DW := ⟨sib.getD 0 zero, sib.getD 1 zero, sib.getD 2 zero, sib.getD 3 zero⟩
  have hsLt : s.Lt n₄ := ⟨hsibGet 0, hsibGet 1, hsibGet 2, hsibGet 3⟩
  have hpLt : (dwAt 2).Lt n₄ := dwAt_lt (by omega)
  have hnLt : (dwAt 6).Lt n₄ := dwAt_lt (by omega)
  refine (SemBWP.of_semWP (wp_bit0W (show (⟨10⟩ : Wire).id < n₄ by dsimp; omega))).step ?_
  intro side n₅ _ _ ⟨l₅, hside, _, hvside⟩
  refine SemBWP.step (muxD_bwp hside (hsLt.mono (by omega)) (hpLt.mono (by omega))) ?_
  intro ma1 n₆ _ _ ⟨l₆, hma1, hvma1⟩
  refine SemBWP.step (muxD_bwp (Nat.lt_of_lt_of_le hside (by omega)) (hpLt.mono (by omega)) (hsLt.mono (by omega))) ?_
  intro ma2 n₇ _ _ ⟨l₇, hma2, hvma2⟩
  refine SemBWP.step (hashD_bwp hs (hma1.mono l₇) hma2) ?_
  intro a n₈ _ _ ⟨l₈, ha, hva⟩
  obtain ⟨haEq, haQ⟩ := hva rfl
  refine SemBWP.step (muxD_bwp (Nat.lt_of_lt_of_le hside (by omega)) (hsLt.mono (by omega)) (hnLt.mono (by omega))) ?_
  intro mb1 n₉ _ _ ⟨l₉, hmb1, hvmb1⟩
  refine SemBWP.step (muxD_bwp (Nat.lt_of_lt_of_le hside (by omega)) (hnLt.mono (by omega)) (hsLt.mono (by omega))) ?_
  intro mb2 n₁₀ _ _ ⟨l₁₀, hmb2, hvmb2⟩
  refine SemBWP.step (hashD_bwp hs (hmb1.mono l₁₀) hmb2) ?_
  intro b n₁₁ _ _ ⟨l₁₁, hb, hvb⟩
  obtain ⟨hbEq, hbQ⟩ := hvb rfl
  refine (SemBWP.of_semWP (wp_subW (show (⟨1⟩ : Wire).id < n₁₁ by dsimp; omega) (Nat.lt_of_lt_of_le hone (by omega)))).step ?_
  intro rem' n₁₂ _ _ ⟨l₁₂, hrem', _, hvrem'⟩
  refine (SemBWP.of_semWP (wp_neZeroW hrem')).step ?_
  intro more n₁₃ _ _ ⟨l₁₃, hmore, _, hvmore⟩
  refine (SemBWP.of_semWP (wp_shrW (show (⟨10⟩ : Wire).id < n₁₃ by dsimp; omega))).step ?_
  intro cursor' n₁₄ _ _ ⟨l₁₄, hcur', _, hvcur'⟩
  refine (SemBWP.of_semWP (wp_addW (show (⟨0⟩ : Wire).id < n₁₄ by dsimp; omega) (Nat.lt_of_lt_of_le htwo (by omega)))).step ?_
  intro sibCell' n₁₅ _ _ ⟨l₁₅, hsib', _, _⟩
  unfold ifW
  refine (SemBWP.of_semWP (wp_notW (Nat.lt_of_lt_of_le hmore (by omega)))).step ?_
  intro notMore n₁₆ _ _ ⟨l₁₆, hnotMore, _, hvnotMore⟩
  have hremVal : V rem'.id = BitVec.ofNat 64 k := by
    rw [hvrem', hvone]; change V 1 - 1#64 = BitVec.ofNat 64 k; rw [hrem]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hlt1 : k + 1 < 2 ^ 64 := by omega
    have hlt0 : k < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
    omega
  have hmoreBit : (V more.id).getLsbD 0 = decide (k ≠ 0) := by
    rw [hvmore, maskOf_getLsbD_zero, hremVal]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ne_eq, not_false_eq_true, decide_true]
      apply decide_eq_true
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at this
      exact hk0 this
  have hnotMoreBit : (V notMore.id).getLsbD 0 = decide (k = 0) := by
    rw [hvnotMore, BitVec.getLsbD_not]
    simp only [show (0 : Nat) < 64 by decide, decide_true, Bool.true_and, hmoreBit]
    by_cases hk0 : k = 0 <;> simp [hk0]
  have hsideBit : (V side.id).getLsbD 0 = decide ((V 10).toNat % 2 = 1) := by
    rw [hvside, maskOf_getLsbD_zero]
    change (V 10).getLsbD 0 = decide ((V 10).toNat % 2 = 1)
    simp only [BitVec.getLsbD, Nat.testBit_zero]
  rw [hsideBit] at hvma1 hvma2 hvmb1 hvmb2
  refine bwp_withGuard_bind (Nat.lt_of_lt_of_le hmore (by omega)) fun gT nT esT hnT _ => ?_
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 cLimbStep))).step ?_
  intro callee nC _ _ ⟨lC, hcallee, _, hvcallee⟩
  refine (bwp_callW hcallee (Nat.lt_of_lt_of_le hsib' (by omega)) (Nat.lt_of_lt_of_le hrem' (by omega)) (by
    intro u hu
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le ha.a (by omega)
    · exact Nat.lt_of_lt_of_le ha.b (by omega)
    · exact Nat.lt_of_lt_of_le ha.c (by omega)
    · exact Nat.lt_of_lt_of_le ha.d (by omega)
    · exact Nat.lt_of_lt_of_le hb.a (by omega)
    · exact Nat.lt_of_lt_of_le hb.b (by omega)
    · exact Nat.lt_of_lt_of_le hb.c (by omega)
    · exact Nat.lt_of_lt_of_le hb.d (by omega)
    · exact Nat.lt_of_lt_of_le hcur' (by omega))).weaken ?_
  intro tVal n₁₇ es₁₇ _ ⟨lRT, htVal, hCallT, _⟩
  refine bwp_withGuard_bind (Nat.lt_of_lt_of_le hnotMore (by omega)) fun gF nF esF hnF _ => ?_
  refine (allocD_bwp (ha.mono (by omega))).step ?_
  intro aPtr nA _ _ ⟨lA, haPtr, hvaPtr⟩
  refine (allocD_bwp (hb.mono (by omega))).step ?_
  intro bPtr nB _ _ ⟨lB, hbPtr, hvbPtr⟩
  refine (bwp_consAllocW (Nat.lt_of_lt_of_le haPtr lB) hbPtr).step ?_
  intro fVal n₁₈ es₁₈ _ ⟨lP, hfVal, hvpair, _⟩
  refine .pure fun _ _ _ => ?_
  simp only [SemBranchJoin.join]
  refine (SemBWP.of_semWP (wp_muxW (Nat.lt_of_lt_of_le hmore (by omega)) (Nat.lt_of_lt_of_le htVal (by omega)) hfVal)).weaken ?_
  intro r m _ _ ⟨l₁₉, hr, _, hvr⟩
  refine ⟨by omega, hr, ?_⟩
  rw [hvr, hmoreBit]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hF : (true && (V notMore.id).getLsbD 0) = true := by rw [hnotMoreBit]; decide
    have hp := hvpair hF
    have hrecA : recAt mem (mem (V fVal.fromConsPtr.id)).1 = a.v V := by
      change recAt mem (mem (V fVal.id)).1 = a.v V; rw [hp]; exact hvaPtr hF
    have hrecB : recAt mem (mem (V fVal.fromConsPtr.id)).2 = b.v V := by
      change recAt mem (mem (V fVal.id)).2 = b.v V; rw [hp]; exact hvbPtr hF
    have hdiv0 : (V 10).toNat / 2 = 0 := by omega
    have hnilA : ExtendsPath H Q [] ((V 10).toNat / 2) (a.v V) (recAt mem (mem (V fVal.fromConsPtr.id)).1) := by
      rw [hdiv0, hrecA]; intro tail hi rr p; simpa using p
    have hnilB : ExtendsPath H Q [] ((V 10).toNat / 2) (b.v V) (recAt mem (mem (V fVal.fromConsPtr.id)).2) := by
      rw [hdiv0, hrecB]; intro tail hi rr p; simpa using p
    rw [haEq] at hnilA; rw [hbEq] at hnilB
    exact ⟨[s.v V], rfl, extend_cons_loop hvma1 hvma2 haQ hnilA, extend_cons_loop hvmb1 hvmb2 hbQ hnilB⟩
  · simp only [hk0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    have hT : (true && (V more.id).getLsbD 0) = true := by rw [hmoreBit]; simp [hk0]
    have hc := hCallT hT
    rw [hvcallee] at hc
    have hcurDiv : (V cursor'.id).toNat = (V 10).toNat / 2 := by
      change V cursor'.id = V 10 >>> 1 at hvcur'
      rw [hvcur']; exact shr1_toNat (V 10)
    have hcurBound : (V cursor'.id).toNat < 2 ^ k := by
      rw [hcurDiv]; rw [Nat.pow_succ] at hcur; omega
    have hcarry8 : ((a.wires ++ b.wires ++ [cursor']).map fun w => V w.id).getD 8 0#64 = V cursor'.id := by
      simp [DW.wires]
    have hcarry0 : dgAt ((a.wires ++ b.wires ++ [cursor']).map fun w => V w.id) 0 = a.v V := by
      simp [dgAt, DW.wires, DW.v]
    have hcarry4 : dgAt ((a.wires ++ b.wires ++ [cursor']).map fun w => V w.id) 4 = b.v V := by
      simp [dgAt, DW.wires, DW.v]
    obtain ⟨l, hlen, hpA, hpB⟩ := hRec _ hc rfl rfl (by omega) hremVal (by rw [hcarry8]; exact hcurBound)
    rw [hcarry8, hcarry0, hcurDiv, haEq] at hpA
    rw [hcarry8, hcarry4, hcurDiv, hbEq] at hpB
    exact ⟨s.v V :: l, by simp [hlen], extend_cons_loop hvma1 hvma2 haQ hpA, extend_cons_loop hvmb1 hvmb2 hbQ hpB⟩

private theorem limbCallM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hLimb : ∀ c, C c → LimbCallOk H Q mem c)
    {prior next : DW} {sibCell cursor : Wire}
    (hp : prior.Lt n) (hn' : next.Lt n) (hsib : sibCell.id < n) (hcur : cursor.id < n) :
    SemBWP mem sponge C V g true n es (limbCallM prior next sibCell cursor) (fun o m _ =>
      n ≤ m ∧ o.1.Lt m ∧ o.2.Lt m ∧
      ∃ l : List Dg, l.length = 64 ∧
        ExtendsPath H Q l (V cursor.id).toNat (prior.v V) (o.1.v V) ∧
        ExtendsPath H Q l (V cursor.id).toNat (next.v V) (o.2.v V)) := by
  unfold limbCallM
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 cLimbStep))).step ?_
  intro callee n₁ _ _ ⟨l₁, hcallee, _, hvcallee⟩
  refine (SemBWP.of_semWP (wp_constW 64#64)).step ?_
  intro sixtyFour n₂ _ _ ⟨l₂, h64, _, hv64⟩
  refine (bwp_callW (Nat.lt_of_lt_of_le hcallee (Nat.le_of_lt l₂))
    (Nat.lt_of_lt_of_le hsib (by omega)) h64 (by
      intro u hu
      simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.lt_of_lt_of_le hp.a (by omega)
      · exact Nat.lt_of_lt_of_le hp.b (by omega)
      · exact Nat.lt_of_lt_of_le hp.c (by omega)
      · exact Nat.lt_of_lt_of_le hp.d (by omega)
      · exact Nat.lt_of_lt_of_le hn'.a (by omega)
      · exact Nat.lt_of_lt_of_le hn'.b (by omega)
      · exact Nat.lt_of_lt_of_le hn'.c (by omega)
      · exact Nat.lt_of_lt_of_le hn'.d (by omega)
      · exact Nat.lt_of_lt_of_le hcur (by omega))).step ?_
  intro pair n₃ _ _ ⟨l₃, hpair, hcall, _⟩
  refine (bwp_consReadW (p := pair.toConsPtr) hpair).step ?_
  intro ab n₄ _ _ ⟨l₄, haPtr, hbPtr, hvab, _⟩
  refine (readD_bwp haPtr).step ?_
  intro a n₅ _ _ ⟨l₅, ha, hva⟩
  refine (readD_bwp (Nat.lt_of_lt_of_le hbPtr l₅)).step ?_
  intro b n₆ _ _ ⟨l₆, hb, hvb⟩
  refine .pure fun _ _ _ => ⟨by omega, ha.mono l₆, hb, ?_⟩
  have hc := hcall rfl
  rw [hvcallee, hv64] at hc
  have hcarry8 : ((prior.wires ++ next.wires ++ [cursor]).map fun w => V w.id).getD 8 0#64 = V cursor.id := by
    simp [DW.wires]
  have hcarry0 : dgAt ((prior.wires ++ next.wires ++ [cursor]).map fun w => V w.id) 0 = prior.v V := by
    simp [dgAt, DW.wires, DW.v]
  have hcarry4 : dgAt ((prior.wires ++ next.wires ++ [cursor]).map fun w => V w.id) 4 = next.v V := by
    simp [dgAt, DW.wires, DW.v]
  obtain ⟨l, hlen, hpA, hpB⟩ := hLimb _ hc rfl rfl 63 (by decide) rfl (by rw [hcarry8]; exact (V cursor.id).isLt)
  obtain ⟨hv1, hv2⟩ := hvab rfl
  change V ab.1.id = (mem (V pair.id)).1 at hv1
  change V ab.2.id = (mem (V pair.id)).2 at hv2
  have haEq : a.v V = recAt mem (mem (V pair.id)).1 := (hva rfl).trans (by rw [hv1])
  have hbEq : b.v V = recAt mem (mem (V pair.id)).2 := (hvb rfl).trans (by rw [hv2])
  rw [hcarry8, hcarry0, ← haEq] at hpA
  rw [hcarry8, hcarry4, ← hbEq] at hpB
  exact ⟨l, hlen, hpA, hpB⟩

private theorem four_limbs_loop {la lb lc ld : List Dg}
    (ha : la.length = 64) (hb : lb.length = 64) (hc : lc.length = 64) (hd : ld.length = 64)
    {x v a b c r : Dg}
    (pa : ExtendsPath H Q la x.a.toNat v a)
    (pb : ExtendsPath H Q lb x.b.toNat a b)
    (pc : ExtendsPath H Q lc x.c.toNat b c)
    (pd : ExtendsPath H Q ld x.d.toNat c r) :
    Path H Q (la ++ (lb ++ (lc ++ ld))) x.nat v r := by
  have p := pa _ _ _ (pb _ _ _ (pc _ _ _ (pd [] 0 r ⟨rfl, rfl⟩)))
  simp only [ha, hb, hc, hd, List.append_nil, Nat.mul_zero, Nat.add_zero] at p
  exact p

private theorem insertLoopM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (hLimb : ∀ c, C c → LimbCallOk H Q mem c)
    {s t root z : DW} (hS : s.Lt n) (hT : t.Lt n) (hR : root.Lt n) (hZ : z.Lt n) (hzv : z.v V = Dg.zero) :
    SemBWP mem sponge C V g true n es (insertLoopM s t root z) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ EntersTag H Q (s.v V) (t.v V) (root.v V) (o.v V)) := by
  unfold insertLoopM
  refine neZeroD_cont_bwp hS hZ fun n₁ _ l₁ _ => ?_
  refine neZeroD_cont_bwp (hT.mono l₁) (hZ.mono l₁) fun n₂ _ l₂ _ => ?_
  refine SemBWP.step (hashD_bwp hs (hS.mono (by omega)) (hT.mono (by omega))) ?_
  intro idx n₃ _ _ ⟨l₃, hidx, hvidx⟩
  obtain ⟨hidxEq, hidxQ⟩ := hvidx rfl
  refine neZeroD_cont_bwp hidx (hZ.mono (by omega)) fun n₄ _ l₄ _ => ?_
  refine (SemBWP.of_semWP (wp_constW 54#64)).step ?_
  intro p0 n₅ _ _ ⟨l₅, hp0, _, _⟩
  refine SemBWP.step (limbCallM_bwp hLimb (hZ.mono (by omega)) (hidx.mono (by omega)) hp0 (Nat.lt_of_lt_of_le hidx.a (by omega))) ?_
  intro a n₆ _ _ ⟨l₆, ha1, ha2, la, hla, hpa1, hpa2⟩
  refine (SemBWP.of_semWP (wp_constW 182#64)).step ?_
  intro p1 n₇ _ _ ⟨l₇, hp1, _, _⟩
  refine SemBWP.step (limbCallM_bwp hLimb (ha1.mono (by omega)) (ha2.mono (by omega)) hp1 (Nat.lt_of_lt_of_le hidx.b (by omega))) ?_
  intro b n₈ _ _ ⟨l₈, hb1, hb2, lb, hlb, hpb1, hpb2⟩
  refine (SemBWP.of_semWP (wp_constW 310#64)).step ?_
  intro p2 n₉ _ _ ⟨l₉, hp2, _, _⟩
  refine SemBWP.step (limbCallM_bwp hLimb (hb1.mono (by omega)) (hb2.mono (by omega)) hp2 (Nat.lt_of_lt_of_le hidx.c (by omega))) ?_
  intro c n₁₀ _ _ ⟨l₁₀, hc1, hc2, lc, hlc, hpc1, hpc2⟩
  refine (SemBWP.of_semWP (wp_constW 438#64)).step ?_
  intro p3 n₁₁ _ _ ⟨l₁₁, hp3, _, _⟩
  refine SemBWP.step (limbCallM_bwp hLimb (hc1.mono (by omega)) (hc2.mono (by omega)) hp3 (Nat.lt_of_lt_of_le hidx.d (by omega))) ?_
  intro d n₁₂ _ _ ⟨l₁₂, hd1, hd2, ld, hld, hpd1, hpd2⟩
  refine SemBWP.step (sameD_bwp hd1 (hR.mono (by omega))) ?_
  intro _ n₁₃ _ _ ⟨l₁₃, hsame⟩
  refine .pure fun _ _ _ => ⟨by omega, hd2.mono l₁₃, hidxQ, la ++ (lb ++ (lc ++ ld)), by simp [hla, hlb, hlc, hld], ?_, ?_⟩
  · have := four_limbs_loop (x := idx.v V) hla hlb hlc hld hpa1 hpb1 hpc1 hpd1
    rw [hzv, hsame rfl, hidxEq] at this; exact this
  · have := four_limbs_loop (x := idx.v V) hla hlb hlc hld hpa2 hpb2 hpc2 hpd2
    rw [hidxEq] at this; exact this

/-! ## Whole-book run specification -/

/-- **What an accepted run of `SolanaSquaredDirectoryLeg.book k` establishes.** -/
def DirectoryRun (H : Comp) (Q : Asked) (sponge : SpongeRel) (CallOk : SRec → Prop) (mem : Heap) (k : Kind) (pre config : Dg) (ret : Word) : Prop :=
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
      ∃ (w : Nat → Word) (a b meta0 meta1 fact : Dg) (base : Word),
        (∀ r ∈ Edit.policyCircuit.allAndRows, r.Sat w) ∧
        (∀ r ∈ Edit.policyCircuit.mulRows, r.Sat w) ∧
        SpongeEditDigest sponge w 20 (w 1) a ∧
        SpongeEditDigest sponge w 70 (w 2) b ∧
        slot = w 2 ∧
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
      ChainIn H Q (pre.v V) [inst.v V, tx.v V, key.v V, ⟨V nonce.id, V slot.id, code, 0#64⟩] →
      Q (post.v V) (fact.v V) →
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
  obtain ⟨hvbound, hbasked⟩ := hvb rfl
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
  refine hcont m es' (Nat.le_trans hle5 l₆) hneShape hbasePos ?_ (hvpf rfl).2 hans
  simpa [List.map_cons, List.map_nil, DW.v, hvcodeW, hzeroV] using hbasked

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
      n ≤ m ∧ r.id < m ∧ DirectoryRun H Q sponge C mem .seal ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  refine (sealBody_bwp hs Seal.circuit 1006 1331 hn).weaken ?_
  intro r m _ _ ⟨le, hr, tx, key, inst, auth, editPin, gatePin, studioPin, nonce, slot,
    preF, postF, w, metaDg, hcfg, hcfgA, hpc, hpoc, hst, hdrs, hpre, hpreA, hpostA,
    hretP, hretO, hand, hmul, hslot, hq0, hdir0, hq1, hdir1⟩
  exact ⟨le, hr, tx, key, inst, auth, editPin, gatePin, studioPin, nonce, slot, preF, postF,
    hcfg, hcfgA, hpc, hpoc, hst, hpre, hpreA, hpostA, hretP, hretO,
    w, metaDg, hand, hmul, hslot, hq0, hdir0, hq1, hdir1, hdrs⟩

/-- An opening of the directory authority down to the actual, nonzero
descriptor name in its web policy. Blocks are numbered as in `editTrailerM`. -/
def WebOpening (H : Comp) (Q : Asked) (authority : Dg) (b : Nat → Dg) : Prop :=
  let web := [b 7, b 8, b 9, b 10, b 11, b 12]
  let dir := [b 2, b 3, b 4, b 5, b 6, chain H web]
  let auth := [chain H dir, b 1]
  authority = chain H auth ∧ ChainIn H Q Dg.zero auth ∧
    ChainIn H Q Dg.zero dir ∧ ChainIn H Q Dg.zero web ∧ b 12 ≠ Dg.zero

/-- The original header supplies both the pointer and the policy opening.
The second word of cell five is the web child, the first is the edit child. -/
def WebAnswer (H : Comp) (Q : Asked) (C : SRec → Prop) (mem : Heap)
    (authority config due : Dg) (b : Nat → Dg) : Prop :=
  WebOpening H Q authority b ∧ 0 < (mem 5#64).2.toNat ∧
    Answers C mem (mem 5#64).2 (b 12) config Dg.zero due

def CheckedTrailer (web : Bool) (H : Comp) (Q : Asked) (C : SRec → Prop) (mem : Heap)
    (start : Nat) (authority config : Dg) (trailer : List Dg) : Prop :=
  if web then
    let b := headerBlock mem (w64 start)
    trailer = [b 0] ∧ (b 0 ≠ Dg.zero → WebAnswer H Q C mem authority config (b 0) b)
  else trailer = []

private theorem whenActive_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g cond : W .mask} {n : Nat} {es : ESt} {body : SemM Unit} {P : Prop}
    (hc : cond.id < n)
    (onTrue : ∀ (g' : W .mask) (m : Nat) (es' : ESt), n < m →
      SemBWP mem sponge C V g' true m es' body (fun _ k _ => m ≤ k ∧ P)) :
    SemBWP mem sponge C V g true n es (whenW cond body)
      (fun _ k _ => n ≤ k ∧ ((V cond.id).getLsbD 0 = true → P)) := by
  refine bwp_whenW_tail hc fun g' m es' hm _ => ?_
  cases h : (V cond.id).getLsbD 0
  · exact ⟨fun _ _ _ _ _ _ => ⟨Nat.le_trans (Nat.le_of_lt hm) ((body g').wf m 0 []).2.2.2.2.1,
      fun e => by cases e⟩⟩
  · exact (onTrue g' m es' hm).weaken fun _ _ _ _ ⟨le, ok⟩ => ⟨by omega, fun _ => ok⟩

private theorem editTrailerM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (web : Bool) (start : Nat) (hs : IsComp H Q sponge)
    {authority config : DW} {base zero : Wire}
    (ha : authority.Lt n) (hc : config.Lt n) (hb : base.id < n) (hz : zero.id < n)
    (ez : V zero.id = 0#64) (baseAt : V base.id = (mem 5#64).2) :
    SemBWP mem sponge C V g true n es (editTrailerM web start authority config base zero)
      (fun tail m _ => n ≤ m ∧ (∀ d ∈ tail, d.Lt m) ∧
        CheckedTrailer web H Q C mem start (authority.v V) (config.v V) (tail.map (DW.v V))) := by
  cases web
  · exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩
  · simp only [editTrailerM, ↓reduceIte]
    have zV : (⟨zero,zero,zero,zero⟩ : DW).v V = Dg.zero := Dg.ext ez ez ez ez
    have zLt := dw_rep_lt hz
    bstep ptr hptr
    refine (header_bwp 26 zero (by omega)).step ?_
    intro more k _ _ ⟨_, hmore, reads⟩
    rw [hptr] at reads
    let y : Nat → Wire := fun i => more.toArray[i]?.getD zero
    let b : Nat → DW := fun i => ⟨y (4*i), y (4*i+1), y (4*i+2), y (4*i+3)⟩
    have atBlock (i : Nat) (hi : i < 13) : (b i).v V = headerBlock mem (w64 start) i :=
      headerBlock_eq (w := y) reads i (by omega)
    have blt : ∀ i, (b i).Lt k := fun i =>
      dw_array_lt (arrayGetD_lt hmore (Nat.lt_of_lt_of_le hz (by omega))) (4*i)
    refine (eqD_bwp (blt 0) (zLt.mono (by omega))).step ?_
    intro eqz _ _ _ ⟨_, _, heq⟩
    bstep active hact
    refine (whenActive_bwp (P := WebAnswer H Q C mem (authority.v V) (config.v V) ((b 0).v V) (headerBlock mem (w64 start)))
      (by omega) ?_).step ?_
    · intro g' m es' hm
      refine (chainM_bwp hs _ (zLt.mono (by omega)) (by
        intro a h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (blt _).mono (by omega))).step ?_
      intro policy _ _ _ ⟨_, bp, ep⟩
      refine (chainM_bwp hs _ (zLt.mono (by omega)) (by
        intro a h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (blt 2).mono (by omega)
        · exact (blt 3).mono (by omega)
        · exact (blt 4).mono (by omega)
        · exact (blt 5).mono (by omega)
        · exact (blt 6).mono (by omega)
        · exact bp)).step ?_
      intro dir _ _ _ ⟨_, bd, ed⟩
      refine (chainM_bwp hs _ (zLt.mono (by omega)) (by
        intro a h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact bd
        · exact (blt 1).mono (by omega))).step ?_
      intro auth _ _ _ ⟨_, ba, ea⟩
      refine (sameD_bwp (ha.mono (by omega)) ba).step ?_
      intro _ _ _ _ ⟨_, same⟩
      refine neZeroD_cont_bwp ((blt 12).mono (by omega)) (zLt.mono (by omega)) fun _ _ _ nonzero => ?_
      refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
      intro _ _ _ _ ⟨_, _, positive⟩
      refine (requireChildM_bwp (by omega) ((blt 12).mono (by omega)) (hc.mono (by omega))
        (zLt.mono (by omega)) ((blt 0).mono (by omega))).weaken ?_
      intro _ _ _ _ ⟨_, ans⟩
      have hp := ep rfl
      have hd := ed rfl
      have hu := ea rfl
      have pos := positive rfl
      rw [ez] at pos
      rw [zV] at hp hd hu nonzero ans
      simp only [List.map_cons, List.map_nil, hp.1] at hd
      simp only [List.map_cons, List.map_nil, hd.1] at hu
      have opening : WebOpening H Q (authority.v V) (fun i => (b i).v V) :=
        ⟨(same rfl).trans hu.1, hu.2, hd.2, hp.2, nonzero⟩
      simp only [WebOpening, atBlock 1 (by decide), atBlock 2 (by decide), atBlock 3 (by decide),
        atBlock 4 (by decide), atBlock 5 (by decide), atBlock 6 (by decide),
        atBlock 7 (by decide), atBlock 8 (by decide), atBlock 9 (by decide),
        atBlock 10 (by decide), atBlock 11 (by decide), atBlock 12 (by decide)] at opening
      rw [baseAt, atBlock 12 (by decide)] at ans
      rw [baseAt] at pos
      exact ⟨by omega, opening, pos, ans⟩
    · intro _ _ _ _ ⟨_, owed⟩
      refine .pure fun _ _ _ => ⟨by omega, ?_, ?_⟩
      · intro d hd
        obtain rfl := List.mem_singleton.mp hd
        exact (blt 0).mono (by omega)
      · simp only [CheckedTrailer, ↓reduceIte, List.map_cons, List.map_nil]
        rw [← atBlock 0 (by decide)]
        refine ⟨rfl, fun ne => owed ?_⟩
        rw [hact, BitVec.getLsbD_not, heq, zV]
        simp [show (b 0).v V ≠ Dg.zero from ne]

/-- The first ten blocks are identical in both versions. -/
def editBlocks (keyC : SlabCircuit) (a b meta0 meta1 : Dg) (w : Nat → Word) : List Dg :=
  [circuitVk keyC, a, b, meta0, meta1,
    ⟨w 0, w 1, w 2, w 3⟩, ⟨w 4, w 5, w 6, w 7⟩, ⟨w 8, w 9, w 10, w 11⟩,
    ⟨w 12, w 13, w 14, w 15⟩, ⟨w 16, w 17, w 18, w 19⟩]

/-- A checked account edit, including the queries needed to open the two
children's statements against the very same account and transaction. -/
def EditLegRun (web : Bool) (H : Comp) (Q : Asked) (sponge : SpongeRel) (C : SRec → Prop)
    (mem : Heap) (c keyC : SlabCircuit) (pre config : Dg) (ret : Word) : Prop :=
  ∃ (tx key inst authority editPin gatePin studioPin : Dg) (nonce slot : Word)
    (preF postF : Frame) (w : Nat → Word) (a b meta0 meta1 fact : Dg) (base : Word) (extra : List Dg),
    config = chain H [authority, editPin, gatePin, studioPin] ∧
    ChainIn H Q Dg.zero [authority, editPin, gatePin, studioPin] ∧
    preF.config = config ∧ postF.config = config ∧
    postF.studio = preF.studio ∧ postF.doors = preF.doors ∧
    pre = preF.commit H ∧ preF.AskedIn H Q ∧ postF.AskedIn H Q ∧
    recAt mem (mem ret).1 = postF.commit H ∧
    (List.range 17).map (spineWord mem (mem ret).2) =
      [0#64, 0#64, 0#64] ++ tx.words ++ [nonce, slot] ++ key.words ++ inst.words ∧
    (∀ row ∈ c.allAndRows, row.Sat w) ∧ (∀ row ∈ c.mulRows, row.Sat w) ∧
    SpongeEditDigest sponge w 20 (w 1) a ∧
    SpongeEditDigest sponge w 70 (w 2) b ∧
    slot = w 2 ∧
    Q a meta0 ∧ preF.directory = H a meta0 ∧
    Q b meta1 ∧ postF.directory = H b meta1 ∧
    CheckedTrailer web H Q C mem (26 + (c.numWords + 1) / 2) authority config extra ∧
    fact = chain H (editBlocks keyC a b meta0 meta1 w ++ extra) ∧
    ChainIn H Q Dg.zero (editBlocks keyC a b meta0 meta1 w ++ extra) ∧
    Q (postF.commit H) fact ∧
    ChainIn H Q pre [inst, tx, key, ⟨nonce, slot, Kind.edit.code, 0#64⟩] ∧
    editPin ≠ Dg.zero ∧ base = (mem 5#64).1 ∧ 0 < base.toNat ∧
    Answers C mem base editPin config
      (chainFrom H pre [inst, tx, key, ⟨nonce, slot, Kind.edit.code, 0#64⟩])
      (H (postF.commit H) fact)

private theorem editBody_bwp (web : Bool) {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (c keyC : SlabCircuit) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es
      (editWithM web c keyC)
      (fun r m _ => n ≤ m ∧ r.id < m ∧
        EditLegRun web H Q sponge C mem c keyC ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold editWithM
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro zero n₁ _ _ ⟨l₁, hzero, _, hvzero⟩
  have hzv : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := Dg.ext hvzero hvzero hvzero hvzero
  refine SemBWP.step (header_bwp 26 zero hzero) ?_
  intro hdr n₂ _ _ ⟨l₂, hhdr, reads⟩
  rw [hvzero] at reads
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
  refine SemBWP.step (editDigestM_bwp (fun i => Nat.lt_of_lt_of_le (hwlt i) (by omega))
    (Nat.lt_of_lt_of_le (hwlt 1) (by omega)) (Nat.lt_of_lt_of_le hzero (by omega)) hvzero) ?_
  intro a n₁₀a _ _ ⟨l₁₀a, haLt, haSp⟩
  refine SemBWP.step (editDigestM_bwp (fun i => Nat.lt_of_lt_of_le (hwlt i) (by omega))
    (Nat.lt_of_lt_of_le (hwlt 2) (by omega)) (Nat.lt_of_lt_of_le hzero (by omega)) hvzero) ?_
  intro b n₁₀b _ _ ⟨l₁₀b, hbLt, hbSp⟩
  refine SemBWP.step (hashD_bwp hs (haLt.mono l₁₀b) ((hblt 10).mono (by omega))) ?_
  intro hd0 n₁₁ _ _ ⟨l₁₁, hhd0, hvhd0⟩
  obtain ⟨hd0Eq, hd0Q⟩ := hvhd0 rfl
  refine SemBWP.step (sameD_bwp ((hblt 7).mono (by omega)) hhd0) ?_
  intro _ n₁₂ _ _ ⟨l₁₂, hdirSame⟩
  refine SemBWP.step (hashD_bwp hs (hbLt.mono (by omega)) ((hblt 11).mono (by omega))) ?_
  intro dir1 n₁₃ _ _ ⟨l₁₃, hdir1, hvdir1⟩
  obtain ⟨dir1Eq, dir1Q⟩ := hvdir1 rfl
  refine (editTrailerM_bwp web _ hs ((hblt 3).mono (by omega)) (hcfg.mono (by omega))
    (Nat.lt_of_lt_of_le (hxlt 11) (by omega)) (Nat.lt_of_lt_of_le hzero (by omega)) hvzero (reads 11 (by decide))).step ?_
  intro extra _ _ _ ⟨_, bextra, hextra⟩
  rw [hcfgDw] at hextra
  refine SemBWP.step (constantKey_bwp keyC) ?_
  intro ckey n₁₄ _ _ ⟨l₁₄, hckey, hvckey⟩
  have hle814 : n₈ ≤ n₁₄ := by omega
  have hle214 : n₂ ≤ n₁₄ := by omega
  refine SemBWP.step (chainM_bwp hs _ (dw_rep_lt (Nat.lt_of_lt_of_le hzero (by omega))) (by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    case inr => exact (bextra y hy).mono (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hckey
    · exact haLt.mono (by omega)
    · exact hbLt.mono (by omega)
    · exact (hblt 10).mono hle214
    · exact (hblt 11).mono hle214
    · exact (dw_array_lt hwlt 0).mono hle814
    · exact (dw_array_lt hwlt 4).mono hle814
    · exact (dw_array_lt hwlt 8).mono hle814
    · exact (dw_array_lt hwlt 12).mono hle814
    · exact (dw_array_lt hwlt 16).mono hle814)) ?_
  intro fact n₁₅ _ _ ⟨l₁₅, hfact, hvfact⟩
  obtain ⟨hfactEq, hfactAsk⟩ := hvfact rfl
  rw [hzv] at hfactEq hfactAsk
  refine SemBWP.step (commitM_bwp hs (hdir1.mono (by omega)) ((hblt 8).mono (by omega))
    ((hblt 9).mono (by omega)) (hcfg.mono (by omega))) ?_
  intro post n₁₆ _ _ ⟨l₁₆, hpost, hvpost, hpostAsk⟩
  refine requireNonsealChild_cont_bwp hs Kind.edit.code (hpre.mono (by omega)) hpost
    (hfact.mono l₁₆) ((hblt 12).mono (by omega)) ((hblt 0).mono (by omega))
    ((hblt 1).mono (by omega)) ((hblt 4).mono (by omega)) (hcfg.mono (by omega))
    (dw_rep_lt (Nat.lt_of_lt_of_le hzero (by omega)))
    (Nat.lt_of_lt_of_le (hxlt 8) (by omega)) (Nat.lt_of_lt_of_le (hxlt 9) (by omega))
    (Nat.lt_of_lt_of_le (hxlt 10) (by omega)) (Nat.lt_of_lt_of_le hzero (by omega)) hzv hvzero
    fun n₁₇ _ l₁₇ hpinNe hbasePos hboundQ hsetQ hans => ?_
  refine (resultM_bwp (hpost.mono l₁₇) ((hblt 0).mono (by omega)) ((hblt 1).mono (by omega))
    ((hblt 12).mono (by omega)) (Nat.lt_of_lt_of_le (hxlt 8) (by omega))
    (Nat.lt_of_lt_of_le (hxlt 9) (by omega)) (Nat.lt_of_lt_of_le hzero (by omega)) hvzero).weaken ?_
  intro r m _ _ ⟨l₁₈, hr, hretPost, hretOuts⟩
  have hpostCommit : post.v V = ({ directory := dir1.v V, studio := (blk 8).v V, doors := (blk 9).v V, config := (dwAt 6).v V } : Frame).commit H := by
    rw [← hcfgDw]; exact hvpost
  rw [hcfgDw, hpreDw, hpostCommit] at hans
  rw [hpreDw] at hboundQ
  rw [hpostCommit] at hsetQ
  simp only [List.map_append, List.map_cons, List.map_nil, hvckey] at hfactEq hfactAsk
  refine ⟨by omega, hr, (blk 0).v V, (blk 1).v V, (blk 12).v V,
    (blk 3).v V, (blk 4).v V, (blk 5).v V, (blk 6).v V, V (x 8).id, V (x 9).id,
    ⟨(blk 7).v V, (blk 8).v V, (blk 9).v V, (dwAt 6).v V⟩,
    ⟨dir1.v V, (blk 8).v V, (blk 9).v V, (dwAt 6).v V⟩,
    fun i => V (wf i).id, a.v V, b.v V, (blk 10).v V, (blk 11).v V, fact.v V, V (x 10).id, extra.map (DW.v V),
    hcfgDw.symm.trans hcfgEq, hcfgAsk, rfl, rfl, rfl, rfl,
    hpreDw.symm.trans (by rw [← hcfgDw]; exact hvpre),
    by rw [← hcfgDw]; exact hpreAsk,
    by rw [← hcfgDw]; exact hpostAsk,
    hretPost.trans hpostCommit, hretOuts,
    hand, hmul, haSp, hbSp, hslotEq rfl, hd0Q, (hdirSame rfl).trans hd0Eq, dir1Q, dir1Eq,
    hextra, hfactEq, hfactAsk, hsetQ, hboundQ, hpinNe, reads 10 (by decide), hbasePos, hans⟩

-- Eliminate the pure trailer while both circuits are abstract. Reducing
-- the whole compiled Mosaic circuit here exhausts the kernel's stack.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem ordinaryBody_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (c keyC : SlabCircuit) (hn : 11 ≤ n) :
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
        let a ← editDigestM w 20 (w 1) zero
        let b ← editDigestM w 70 (w 2) zero
        sameD (block 7) (← hashD a (block 10))
        let directory ← hashD b (block 11)
        let fact ← chainM z [← Mosaic.constantKey keyC, a, b, block 10, block 11,
          dg 0, dg 4, dg 8, dg 12, dg 16]
        let post ← commitM directory (block 8) (block 9) config
        let code ← constW Kind.edit.code
        let bound ← chainM pre [block 12, tx, key, ⟨nonce, slot, code, zero⟩]
        requireW (← ~w (← eqD (block 4) z))
        requireLtW zero (x 10)
        requireChildM (x 10) (block 4) config bound (← hashD post fact)
        resultM post tx key (block 12) nonce slot zero)
      (fun r m _ => n ≤ m ∧ r.id < m ∧
        EditLegRun false H Q sponge C mem c keyC ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  have body := editBody_bwp false (mem := mem) (C := C) (V := V) (g := g) (es := es) hs c keyC hn
  simp only [editWithM, editTrailerM, Bool.false_eq_true, ↓reduceIte, sem_pure_bind, List.append_nil] at body
  exact body

private theorem entryM_edit_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es (entryM .edit) (fun r m _ =>
      n ≤ m ∧ r.id < m ∧ DirectoryRun H Q sponge C mem .edit ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold entryM
  refine (ordinaryBody_bwp hs Edit.policyCircuit Edit.circuit hn).weaken ?_
  intro r m _ _ ⟨le, hr, tx, key, inst, auth, editPin, gatePin, studioPin, nonce, slot,
    preF, postF, w, a, b, meta0, meta1, fact, base, extra, hcfg, hcfgA, hpc, hpoc, hst, hdrs, hpre, hpreA,
    hpostA, hretP, hretO, hand, hmul, haSp, hbSp, hslot, hq0, hdir0, hq1, hdir1, hextra, hfact, _, _, _, hne, _, hpos, hans⟩
  have emp : extra = [] := hextra
  rw [emp, List.append_nil] at hfact
  exact ⟨le, hr, tx, key, inst, auth, editPin, gatePin, studioPin, nonce, slot, preF, postF,
    hcfg, hcfgA, hpc, hpoc, hst, hpre, hpreA, hpostA, hretP, hretO,
    w, a, b, meta0, meta1, fact, base, hand, hmul, haSp, hbSp, hslot, hq0, hdir0, hq1, hdir1, hdrs, hfact, hne, hpos, hans⟩

private theorem scopedBody_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (hLimb : ∀ c, C c → LimbCallOk H Q mem c) (vc : SlabCircuit) (hn : 11 ≤ n) :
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
        let fresh ← insertLoopM scope tag old z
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
  refine SemBWP.step (cellsM_bwp 28 hdata) ?_
  intro vals n₈ _ _ ⟨l₈, _, hvals⟩
  let wf : Nat → Wire := fun i => vals.toArray[i]?.getD zero
  have hwlt : ∀ i, (wf i).id < n₈ := arrayGetD_lt hvals (Nat.lt_of_lt_of_le hzero (by omega))
  refine (SemBWP.of_semWP (wp_requireEqW (hwlt 47) (Nat.lt_of_lt_of_le hzero (by omega)))).step ?_
  intro _ n₉ _ _ ⟨l₉, _, hpad⟩
  refine (SemBWP.of_semWP (wp_requireLeW (Nat.lt_of_lt_of_le (hxlt 9) (by omega))
    (Nat.lt_of_lt_of_le (hwlt 41) (Nat.le_of_lt l₉)))).step ?_
  intro _ n₁₀ _ _ ⟨l₁₀, _, hexp⟩
  have hle810 : n₈ ≤ n₁₀ := by omega
  refine SemBWP.step (insertLoopM_bwp hs hLimb ((dw_array_lt hwlt 19).mono hle810)
    ((dw_array_lt hwlt 23).mono hle810) ((dw_array_lt hwlt 52).mono hle810)
    (dw_rep_lt (Nat.lt_of_lt_of_le hzero (by omega))) hzv) ?_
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
    fun n₂₁ _ l₂₁ hpinNe hbasePos _ _ hans => ?_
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
    (hs : IsComp H Q sponge) (hLimb : ∀ c, C c → LimbCallOk H Q mem c) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es (entryM .scoped) (fun r m _ =>
      n ≤ m ∧ r.id < m ∧ DirectoryRun H Q sponge C mem .scoped ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold entryM
  refine (scopedBody_bwp hs hLimb (PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2) hn).weaken ?_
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
    fun n₂₁ _ l₂₁ hpinNe hbasePos _ _ hans => ?_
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
      n ≤ m ∧ r.id < m ∧ DirectoryRun H Q sponge C mem .trade ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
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
    (hs : IsComp H Q sponge) (k : Kind) (hLimb : k = .scoped → ∀ c, C c → LimbCallOk H Q mem c) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es (entryM k) (fun r m _ =>
      n ≤ m ∧ r.id < m ∧ DirectoryRun H Q sponge C mem k ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) :=
  match k with
  | .seal => entryM_seal_bwp hs hn
  | .edit => entryM_edit_bwp hs hn
  | .scoped => entryM_scoped_bwp hs (hLimb rfl) hn
  | .trade => entryM_trade_bwp hs hn

/-! ## Book-level theorems (directly establishing `Frame.AskedIn`, `EntersTag`, `Answers`) -/

private theorem machineBook_srcs_len : machineBook.srcs.length = 9 := by
  have h := congrArg List.length ids
  simpa using h

private theorem webEdit_ids : webEditBook.srcs.map (·.regionId) = List.range 10 := by
  change (machineBook.srcs ++ [SemM.regionC 9 "directory_edit_web" 1 8 webEditEntryM]).map SemSrc.regionId = List.range 10
  rw [List.map_append, ids]
  simp only [List.map_cons, List.map_nil, regionC_id]
  rfl

theorem webEdit_is_machine : IsMachine webEditBook := by
  have key := has_of webEditBook 10 (by decide) webEdit_ids
  have at_ : ∀ i < 9, webEditBook.srcs[i]? = machineBook.srcs[i]? := fun i h => by
    change (machineBook.srcs ++ [SemM.regionC 9 "directory_edit_web" 1 8 webEditEntryM])[i]? = _
    rw [List.getElem?_append_left (by rw [machineBook_srcs_len]; exact h)]
  exact ⟨key 0 _ (at_ 0 (by decide)), key 1 _ (at_ 1 (by decide)), key 2 _ (at_ 2 (by decide)),
    key 3 _ (at_ 3 (by decide)), key 4 _ (at_ 4 (by decide)), key 5 _ (at_ 5 (by decide)),
    key 6 _ (at_ 6 (by decide)), key 7 _ (at_ 7 (by decide)), key 8 _ (at_ 8 (by decide))⟩

private theorem webEdit_entry {src : SemSrc} (m : src ∈ webEditBook.srcs)
    (id : BitVec.ofNat 64 src.regionId = 9#64) :
    src = SemM.regionC 9 "directory_edit_web" 1 8 webEditEntryM := by
  have small : src.regionId < 10 := by
    have := List.mem_map_of_mem (f := (·.regionId)) m
    rwa [webEdit_ids, List.mem_range] at this
  have nine : src.regionId = 9 := by
    have e := congrArg BitVec.toNat id
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
    exact e
  have last : webEditBook.srcs[9]? = some (SemM.regionC 9 "directory_edit_web" 1 8 webEditEntryM) := by
    change (machineBook.srcs ++ [SemM.regionC 9 "directory_edit_web" 1 8 webEditEntryM])[9]? = _
    rw [List.getElem?_append_right (by rw [machineBook_srcs_len]; exact Nat.le_refl 9), machineBook_srcs_len]
    rfl
  exact has_of webEditBook 10 (by decide) webEdit_ids 9 _ last src m (by rw [nine])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Every nonzero debt in the fact is answered by the actual verifier in
this book, under this configuration and the receiver named by the policy. -/
theorem webEdit_run {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (mem : Heap) (r : SRec) (d : BookSem webEditBook mem sponge r)
    (reg : r.region = 9#64) (st : r.status = 0#64) :
    EditLegRun true H Q sponge (BookSem webEditBook mem sponge) mem Edit.policyCircuit Edit.circuit
      (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  cases d with
  | mk _ calls runs called =>
    obtain ⟨src, m, id, clen, rs, ret, _, status, filt, logOk⟩ := runs
    have e := webEdit_entry m (id.trans reg)
    rw [e] at clen ret status filt logOk
    have log : ∀ qr ∈ (evalSrc (SemM.regionC 9 "directory_edit_web" 1 8 webEditEntryM)
        r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge (BookSem webEditBook mem sponge) qr := fun qr h =>
      ⟨logOk qr h, fun c hc => called c (by rw [← filt]; exact List.mem_filterMap.mpr ⟨qr, h, hc⟩)⟩
    have res := meets_of_bwp (sponge := sponge) (K := BookSem webEditBook mem sponge) (mem := mem)
      (P := fun _ _ cs out => EditLegRun true H Q sponge (BookSem webEditBook mem sponge) mem
        Edit.policyCircuit Edit.circuit (dgAt cs 0) (dgAt cs 4) out)
      9 "directory_edit_web" 1 8 webEditEntryM
      (fun _ _ cs _ V es₁ _ _ hvc => by
        have pre : (dwAt 2).v V = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
        have cfg : (dwAt 6).v V = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
        exact (editBody_bwp true hs Edit.policyCircuit Edit.circuit (Nat.le_refl 11)).weaken
          fun _ _ _ _ ⟨_, _, hrun⟩ => by rwa [pre, cfg] at hrun)
      r.arg0 r.arg1 r.fuelIn r.carry rs clen (status.trans st) log
    rwa [ret] at res

/-- Two valid openings of an authority fix the same policy, seats and receiver. -/
theorem WebOpening.pinned {authority : Dg} {b b' : Nat → Dg} (nb : ¬ Book.Broken H Q)
    (x : WebOpening H Q authority b) (y : WebOpening H Q authority b') :
    [b 7, b 8, b 9, b 10, b 11, b 12] = [b' 7, b' 8, b' 9, b' 10, b' 11, b' 12] := by
  obtain ⟨e, a, d, w, _⟩ := x
  obtain ⟨e', a', d', w', _⟩ := y
  have dir := (List.cons.inj (chain_eq nb a a' (e.symm.trans e'))).1
  have pol := chain_eq nb d d' dir
  simp only [List.cons.injEq, and_true] at pol
  exact chain_eq nb w w' pol.2.2.2.2.2

/-- Opening the policy to a particular descriptor obtains a proof of that
descriptor on the exact debt or two different descriptors with the same name. -/
theorem WebAnswer.proof {dom : UInt8} {sp : SpongeRel} (real : ∀ io, sp io → realSponge 12 dom io)
    {mem : Heap} {authority config due : Dg}
    {b other : Nat → Dg} (nb : ¬ Book.Broken H Q)
    (answer : WebAnswer H Q (BookSem webEditBook mem sp) mem authority config due other)
    (pins : WebOpening H Q authority b)
    (D : List Word) (c : Child) (desc : describes D c = true)
    (pin : b 12 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0) :
    0 < (mem 5#64).2.toNat ∧
      ((readBy mem (mem 5#64).2.toNat ≠ D ∧ nameOf 12 (readBy mem (mem 5#64).2.toNat) = nameOf 12 D) ∨
        ∃ S : Streams, IsProof c S ∧
          (∀ j w, c.stated[j]? = some w → Closing.outOf mem (mem 5#64).2 (nameWords + j) = S 0 w) ∧
          dgS (Closing.outOf mem (mem 5#64).2) (nameWords + instAt) = config ∧
          dgS (Closing.outOf mem (mem 5#64).2) (nameWords + preAt) = Dg.zero ∧
          dgS (Closing.outOf mem (mem 5#64).2) (nameWords + settledAt) = due) := by
  obtain ⟨opening, pos, ans⟩ := answer
  have eq := WebOpening.pinned nb opening pins
  simp only [List.cons.injEq, and_true] at eq
  exact ⟨pos, receiver_proof webEdit_is_machine (ans.on_machine real) D c desc (eq.2.2.2.2.2.trans pin)⟩

#assert_std_axioms webEdit_is_machine webEdit_run WebOpening.pinned WebAnswer.proof

theorem book_nonseal_ids {k : Kind} (hk : k ≠ .seal) :
    (book k).srcs.map (·.regionId) = List.range (if k == .scoped then 11 else 10) := by
  match k with
  | .seal => exact absurd rfl hk
  | .edit =>
    change (machineBook.srcs ++ [SemM.regionC 9 Kind.edit.name 1 8 (entryM .edit)] ++ []).map SemSrc.regionId = List.range 10
    rw [List.append_nil, List.map_append, ids]
    simp only [List.map_cons, List.map_nil, regionC_id]
    rfl
  | .trade =>
    change (machineBook.srcs ++ [SemM.regionC 9 Kind.trade.name 1 8 (entryM .trade)] ++ []).map SemSrc.regionId = List.range 10
    rw [List.append_nil, List.map_append, ids]
    simp only [List.map_cons, List.map_nil, regionC_id]
    rfl
  | .scoped =>
    change (machineBook.srcs ++ [SemM.regionC 9 Kind.scoped.name 1 8 (entryM .scoped)] ++ [limbStepSrc]).map SemSrc.regionId = List.range 11
    rw [List.map_append, List.map_append, ids]
    simp only [List.map_cons, List.map_nil, limbStepSrc, cLimbStep, regionC_id]
    rfl

private theorem book_nonseal_get_lt9 {k : Kind} (hk : k ≠ .seal) (i : Nat) (hi : i < 9) :
    (book k).srcs[i]? = machineBook.srcs[i]? := by
  have hlen : i < machineBook.srcs.length := by rw [machineBook_srcs_len]; exact hi
  match k with
  | .seal => exact absurd rfl hk
  | .edit =>
    change (machineBook.srcs ++ [SemM.regionC 9 Kind.edit.name 1 8 (entryM .edit)] ++ [])[i]? = machineBook.srcs[i]?
    rw [List.append_nil, List.getElem?_append_left hlen]
  | .trade =>
    change (machineBook.srcs ++ [SemM.regionC 9 Kind.trade.name 1 8 (entryM .trade)] ++ [])[i]? = machineBook.srcs[i]?
    rw [List.append_nil, List.getElem?_append_left hlen]
  | .scoped =>
    change (machineBook.srcs ++ [SemM.regionC 9 Kind.scoped.name 1 8 (entryM .scoped)] ++ [limbStepSrc])[i]? = machineBook.srcs[i]?
    rw [List.append_assoc, List.getElem?_append_left hlen]

/-- Every non-seal directory/door book embeds the exact `TransparentMachine` verifier. -/
theorem book_is_machine {k : Kind} (hk : k ≠ .seal) : IsMachine (book k) := by
  match k with
  | .seal => exact absurd rfl hk
  | .edit | .trade =>
    have key := has_of (book _) 10 (by decide) (book_nonseal_ids hk)
    exact ⟨key 0 _ (book_nonseal_get_lt9 hk 0 (by decide)),
      key 1 _ (book_nonseal_get_lt9 hk 1 (by decide)),
      key 2 _ (book_nonseal_get_lt9 hk 2 (by decide)),
      key 3 _ (book_nonseal_get_lt9 hk 3 (by decide)),
      key 4 _ (book_nonseal_get_lt9 hk 4 (by decide)),
      key 5 _ (book_nonseal_get_lt9 hk 5 (by decide)),
      key 6 _ (book_nonseal_get_lt9 hk 6 (by decide)),
      key 7 _ (book_nonseal_get_lt9 hk 7 (by decide)),
      key 8 _ (book_nonseal_get_lt9 hk 8 (by decide))⟩
  | .scoped =>
    have key := has_of (book .scoped) 11 (by decide) (book_nonseal_ids hk)
    exact ⟨key 0 _ (book_nonseal_get_lt9 hk 0 (by decide)),
      key 1 _ (book_nonseal_get_lt9 hk 1 (by decide)),
      key 2 _ (book_nonseal_get_lt9 hk 2 (by decide)),
      key 3 _ (book_nonseal_get_lt9 hk 3 (by decide)),
      key 4 _ (book_nonseal_get_lt9 hk 4 (by decide)),
      key 5 _ (book_nonseal_get_lt9 hk 5 (by decide)),
      key 6 _ (book_nonseal_get_lt9 hk 6 (by decide)),
      key 7 _ (book_nonseal_get_lt9 hk 7 (by decide)),
      key 8 _ (book_nonseal_get_lt9 hk 8 (by decide))⟩

private theorem book_nonseal_entrySrc {k : Kind} (hk : k ≠ .seal) {src : SemSrc}
    (hsrc : src ∈ (book k).srcs) (hid : BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (entryId k)) :
    src = SemM.regionC (entryId k) k.name 1 8 (entryM k) := by
  have hids := book_nonseal_ids hk
  have hsmall : ∀ s ∈ (book k).srcs, s.regionId < 2 ^ 64 := fun s hm => by
    have hmem := List.mem_map_of_mem (f := (·.regionId)) hm
    rw [hids, List.mem_range] at hmem
    split at hmem <;> omega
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
  have hget9 : (book k).srcs[9]? = some (SemM.regionC (entryId k) k.name 1 8 (entryM k)) := by
    match k with
    | .seal => exact absurd rfl hk
    | .edit =>
      change (machineBook.srcs ++ [SemM.regionC 9 Kind.edit.name 1 8 (entryM .edit)] ++ [])[9]? = _
      rw [List.append_nil, List.getElem?_append_right (by rw [machineBook_srcs_len]; exact Nat.le_refl 9), machineBook_srcs_len]; rfl
    | .trade =>
      change (machineBook.srcs ++ [SemM.regionC 9 Kind.trade.name 1 8 (entryM .trade)] ++ [])[9]? = _
      rw [List.append_nil, List.getElem?_append_right (by rw [machineBook_srcs_len]; exact Nat.le_refl 9), machineBook_srcs_len]; rfl
    | .scoped =>
      change (machineBook.srcs ++ [SemM.regionC 9 Kind.scoped.name 1 8 (entryM .scoped)] ++ [limbStepSrc])[9]? = _
      rw [List.append_assoc, List.getElem?_append_right (by rw [machineBook_srcs_len]; exact Nat.le_refl 9), machineBook_srcs_len]; rfl
  match k, hk with
  | .seal, h => exact absurd rfl h
  | .edit, _ =>
    exact has_of (book .edit) 10 (by decide) hids 9 _ hget9 src hsrc (by rw [hz])
  | .trade, _ =>
    exact has_of (book .trade) 10 (by decide) hids 9 _ hget9 src hsrc (by rw [hz])
  | .scoped, _ =>
    exact has_of (book .scoped) 11 (by decide) hids 9 _ hget9 src hsrc (by rw [hz])

private theorem book_scoped_limbSrc {src : SemSrc}
    (hsrc : src ∈ (book .scoped).srcs) (hid : BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 cLimbStep) :
    src = limbStepSrc := by
  have hids : (book .scoped).srcs.map (·.regionId) = List.range 11 := book_nonseal_ids (fun h => by cases h)
  have hsmall : src.regionId < 2 ^ 64 := by
    have := List.mem_map_of_mem (f := (·.regionId)) hsrc
    rw [hids, List.mem_range] at this; omega
  have hz : src.regionId = cLimbStep := by
    have e := congrArg BitVec.toNat hid
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall,
      Nat.mod_eq_of_lt (by decide)] at e
  have hget10 : (book .scoped).srcs[10]? = some limbStepSrc := by
    change (machineBook.srcs ++ [SemM.regionC 9 Kind.scoped.name 1 8 (entryM .scoped)] ++ [limbStepSrc])[10]? = _
    rw [List.append_assoc, List.getElem?_append_right (by rw [machineBook_srcs_len]; decide), machineBook_srcs_len]; rfl
  exact has_of (book .scoped) 11 (by decide) hids 10 _ hget10 src hsrc (by rw [hz]; rfl)

/-- Inductive soundness of the looped single-level dual Merkle step region (`limbStepSrc`). -/
theorem limbStep_sound {sponge : SpongeRel} (hs : IsComp H Q sponge) (mem : Heap) :
    ∀ (k : Nat), k < 64 → ∀ (r : SRec),
      BookSem (book .scoped) mem sponge r →
      r.region = BitVec.ofNat 64 cLimbStep → r.status = 0#64 →
      r.arg1 = BitVec.ofNat 64 (k + 1) →
      (r.carry.getD 8 0#64).toNat < 2 ^ (k + 1) →
      ∃ l : List Dg, l.length = k + 1 ∧
        ExtendsPath H Q l (r.carry.getD 8 0#64).toNat (dgAt r.carry 0) (recAt mem (mem r.ret).1) ∧
        ExtendsPath H Q l (r.carry.getD 8 0#64).toNat (dgAt r.carry 4) (recAt mem (mem r.ret).2) := by
  intro k
  induction k with
  | zero =>
    intro _ r hder hreg hst harg1 hcur
    cases hder with
    | mk _ calls hruns hcalls =>
      obtain ⟨src, hsrc, hid0, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
      have hsrcEq : src = limbStepSrc := book_scoped_limbSrc hsrc (hid0.trans hreg)
      subst hsrcEq
      have hlog : ∀ qr ∈ (evalSrc limbStepSrc r.arg0 r.arg1 r.fuelIn r.carry rs).log,
          EnvLogOk mem sponge (fun c => BookSem (book .scoped) mem sponge c) qr := by
        intro qr hqr
        exact ⟨hlogOk qr hqr, fun c hc => hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩)⟩
      have res := meets_of_bwp (sponge := sponge) (K := fun c => BookSem (book .scoped) mem sponge c) (mem := mem)
        (P := fun _ a1 cs ret => a1 = BitVec.ofNat 64 1 → (cs.getD 8 0#64).toNat < 2 ^ 1 →
          ∃ l : List Dg, l.length = 1 ∧
            ExtendsPath H Q l (cs.getD 8 0#64).toNat (dgAt cs 0) (recAt mem (mem ret).1) ∧
            ExtendsPath H Q l (cs.getD 8 0#64).toNat (dgAt cs 4) (recAt mem (mem ret).2))
        cLimbStep "dir_limb_step" 1 9 limbStepProg
        (fun a0 a1 cs _ V es₁ e0 e1 hvc => by
          by_cases h1 : a1 = BitVec.ofNat 64 1
          · by_cases hc : (cs.getD 8 0#64).toNat < 2 ^ 1
            · have hv1 : V 1 = BitVec.ofNat 64 1 := e1.trans h1
              have hv10 : V 10 = cs.getD 8 0#64 := hvc 8 (by decide)
              have hpre : (dwAt 2).v V = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
              have hnxt : (dwAt 6).v V = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
              exact (limbStep_bwp (mem := mem) hs (by decide : 11 ≤ 12) (k := 0) (by decide) hv1 (by rw [hv10]; exact hc)
                (fun _ _ _ _ hgt => absurd hgt (by decide))).weaken fun _ _ _ _ ⟨_, _, hres⟩ => fun _ _ => by
                rwa [hv10, hpre, hnxt] at hres
            · exact ⟨fun _ _ _ _ _ _ _ hc' => absurd hc' hc⟩
          · exact ⟨fun _ _ _ _ _ _ h1' _ => absurd h1' h1⟩)
        r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hstatus.trans hst) hlog
      rw [← hret]
      exact res harg1 hcur
  | succ k' ih =>
    intro hk r hder hreg hst harg1 hcur
    cases hder with
    | mk _ calls hruns hcalls =>
      obtain ⟨src, hsrc, hid0, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
      have hsrcEq : src = limbStepSrc := book_scoped_limbSrc hsrc (hid0.trans hreg)
      subst hsrcEq
      have hlog : ∀ qr ∈ (evalSrc limbStepSrc r.arg0 r.arg1 r.fuelIn r.carry rs).log,
          EnvLogOk mem sponge (fun c => BookSem (book .scoped) mem sponge c) qr := by
        intro qr hqr
        exact ⟨hlogOk qr hqr, fun c hc => hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩)⟩
      have res := meets_of_bwp (sponge := sponge) (K := fun c => BookSem (book .scoped) mem sponge c) (mem := mem)
        (P := fun _ a1 cs ret => a1 = BitVec.ofNat 64 (k' + 2) → (cs.getD 8 0#64).toNat < 2 ^ (k' + 2) →
          ∃ l : List Dg, l.length = k' + 2 ∧
            ExtendsPath H Q l (cs.getD 8 0#64).toNat (dgAt cs 0) (recAt mem (mem ret).1) ∧
            ExtendsPath H Q l (cs.getD 8 0#64).toNat (dgAt cs 4) (recAt mem (mem ret).2))
        cLimbStep "dir_limb_step" 1 9 limbStepProg
        (fun a0 a1 cs _ V es₁ e0 e1 hvc => by
          by_cases h1 : a1 = BitVec.ofNat 64 (k' + 2)
          · by_cases hc : (cs.getD 8 0#64).toNat < 2 ^ (k' + 2)
            · have hv1 : V 1 = BitVec.ofNat 64 (k' + 2) := e1.trans h1
              have hv10 : V 10 = cs.getD 8 0#64 := hvc 8 (by decide)
              have hpre : (dwAt 2).v V = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
              have hnxt : (dwAt 6).v V = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
              exact (limbStep_bwp (mem := mem) hs (by decide : 11 ≤ 12) (k := k' + 1) hk hv1 (by rw [hv10]; exact hc)
                (fun c hcd hcreg hcst _ hca1 hccur => ih (by omega) c hcd hcreg hcst hca1 hccur)).weaken
                fun _ _ _ _ ⟨_, _, hres⟩ => fun _ _ => by rwa [hv10, hpre, hnxt] at hres
            · exact ⟨fun _ _ _ _ _ _ _ hc' => absurd hc' hc⟩
          · exact ⟨fun _ _ _ _ _ _ h1' _ => absurd h1' h1⟩)
        r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hstatus.trans hst) hlog
      rw [← hret]
      exact res harg1 hcur

/-- **Whole-book soundness for all four directory/door books**: any accepted
`BookSem (book k) mem sponge r` from `entryId k` with status `0` produces a
`DirectoryRun` whose child calls derive in `BookSem (book k) mem sponge`. -/
theorem book_run {sponge : SpongeRel} (hs : IsComp H Q sponge) (k : Kind)
    (mem : Heap) (r : SRec) (hder : BookSem (book k) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 (entryId k)) (hst : r.status = 0#64) :
    DirectoryRun H Q sponge (fun c => BookSem (book k) mem sponge c) mem k (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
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
    have hLimb : k = .scoped → ∀ c, BookSem (book k) mem sponge c → LimbCallOk H Q mem c := by
      intro hk c hc hcreg hcst j hj hja1 hjcur
      subst hk
      exact limbStep_sound hs mem j hj c hc hcreg hcst hja1 hjcur
    have res := meets_of_bwp (sponge := sponge) (K := fun c => BookSem (book k) mem sponge c) (mem := mem)
      (P := fun _ _ cs ret => DirectoryRun H Q sponge (fun c => BookSem (book k) mem sponge c) mem k (dgAt cs 0) (dgAt cs 4) ret)
      (entryId k) k.name 1 8 (entryM k)
      (fun _ _ cs _ V es₁ _ _ hvc => by
        have hpre : (dwAt 2).v V = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
        have hcfg : (dwAt 6).v V = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
        exact (entryM_bwp hs k hLimb (Nat.le_refl 11)).weaken fun _ _ _ _ ⟨_, _, hrun⟩ => by rwa [hpre, hcfg] at hrun)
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

/-- **Direct establishment of `SpongeEditDigest`**: any accepted `BookSem (book .edit)`
computes both 397-byte preimage commitments via three chained `sponge` transitions. -/
theorem book_edit_sponge_digests {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (mem : Heap) (r : SRec) (hder : BookSem (book .edit) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 (entryId .edit)) (hst : r.status = 0#64) :
    ∃ (w : Nat → Word) (a b : Dg),
      SpongeEditDigest sponge w 20 (w 1) a ∧ SpongeEditDigest sponge w 70 (w 2) b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    w, a, b, _, _, _, _, _, _, haSp, hbSp, _⟩ := book_run hs .edit mem r hder hreg hst
  exact ⟨w, a, b, haSp, hbSp⟩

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
    obtain ⟨_, _, _, _, _, _, base, _, _, _, _, _, _, _, _, _, _, _, hne, hpos, hans⟩ := pay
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

#assert_std_axioms spongeEditDigest_of_isPerm linear_bwp rows_bwp constantKey_bwp resultM_bwp
  entryM_bwp limbStep_sound book_nonseal_ids book_is_machine book_run book_opens_frame
  book_edit_sponge_digests book_scoped_enters_tag
  extendsPath_of_path book_scoped_extends_path emptyAsked_of_spine emptyAsked_genesis
  tagHistory_genesis book_scoped_extends_tagHistory book_scoped_first_tagHistory
  tracks_empty tracks_insert tracks_singleton book_scoped_tracks_first
  book_nonseal_answers scopedBook_credential_step book_receiver_proof
  tooth_directory_nonseal_requires_child

end PanZk.Zkvm.SolanaSquared.DirectoryFrame
