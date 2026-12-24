-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramWords

/-!
# What a program's lane reads: tapes and hints

The tapes of a program are in the heap (`tpOf`). `rdM` reads a word of one as the machine does; `tapes_eq` says that the tapes a leg's lane has required are
the machine's tapes of that leg: the key's, the statement's, what comes in and goes out, no challenges, and one message.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.ZkLean.AgileVerifier (tapeOf tapesC zerosC pushTC)

set_option autoImplicit false

/-- The first of the cells of a list of digests. -/
private theorem add_even_zero {mem : Heap} (b : Word) : recAt mem (b + BitVec.ofNat 64 (2 * 0)) = recAt mem b :=
  congrArg (recAt mem) (BitVec.add_zero b)

private theorem even_succ (j : Nat) : 2#64 + BitVec.ofNat 64 (2 * j) = BitVec.ofNat 64 (2 * (j + 1)) := by
  rw [← BitVec.ofNat_add, Nat.mul_add, Nat.add_comm]

private theorem shl_even (i : Nat) : BitVec.ofNat 64 i <<< 1 = BitVec.ofNat 64 (2 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem hintM_bwp {e : PEnv} (he : e.Ok V n) (k : Nat) :
    SemBWP mem sponge CallOk V g gVal n es (hintM e k) (fun o n' _ => n ≤ n' ∧ o.1.id < n' ∧ o.2.id < n') := by
  have := he.hp
  unfold hintM
  bstep p h1
  refine (bwp_consReadW (p := p.toConsPtr) (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, h2, h3, _, _⟩
  exact ⟨by omega, h2, h3⟩

/-- **A read of a tape is the machine's.** -/
theorem rdM_bwp {e : PEnv} (he : e.Ok V n) {t i : DW} (ht : t.Lt n) (hi : i.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (rdM e t i) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → (o.v V).nat = tpOf mem (V e.tb.id) (t.v V).nat (i.v V).nat)) := by
  have := he.tb
  have := he.zero
  have := ht.a
  have := hi.a
  unfold rdM
  bstep six h0
  bfrag belowM_bwp (ht.mono (by omega)) (by wlt) with okT h1
  bstep ts h2
  bstep ta h3
  bstep c h4
  bfrag belowM_bwp (hi.mono (by omega)) (by wlt) with okI h5
  bstep ix h6
  bstep off h7
  bstep addr h8
  bfrag readD_bwp (by wlt) with v h9
  bstep ok h10
  refine (muxD_bwp (by wlt) (by dlt) (he.z.1.mono (by omega))).weaken ?_
  intro o _ _ _ ⟨_, lo, h11⟩
  refine ⟨by omega, lo, fun tt => ?_⟩
  have h1 : (V okT.id).getLsbD 0 = decide ((t.v V).nat < 6) := by rw [h1, h0]; rfl
  have h4 : V c.1.id = (mem (V ta.id)).1 ∧ V c.2.id = (mem (V ta.id)).2 := h4 tt
  have h7 : V off.id = V ix.id <<< 1 := h7
  by_cases a : (t.v V).nat < 6
  · have e2 : V ts.id = BitVec.ofNat 64 (t.v V).nat := by
      rw [h2, h1, decide_eq_true a, ofNat_nat]; exact ite_eq_left rfl
    rw [h3, e2] at h4
    rw [h4.2] at h5
    by_cases b : (i.v V).nat < (mem (V e.tb.id + BitVec.ofNat 64 (t.v V).nat)).2.toNat
    · have e6 : V ix.id = BitVec.ofNat 64 (i.v V).nat := by
        rw [h6, h5, decide_eq_true b, ofNat_nat]; exact ite_eq_left rfl
      have k : (V ok.id).getLsbD 0 = true := by
        simp only [h10, BitVec.getLsbD_and, h1, h5, a, b, decide_true, Bool.and_self]
      dsimp only [tpOf]
      rw [ite_eq_left a, ite_eq_left b, h11, ite_eq_left k, h9 tt, h8, h4.1, h7, e6]
    · have k : (V ok.id).getLsbD 0 = false := by
        simp only [h10, BitVec.getLsbD_and, h5, b, decide_false, Bool.and_false]
      dsimp only [tpOf]
      rw [ite_eq_left a, ite_eq_right b, h11, k, he.z.2]
      exact nat_zero
  · have k : (V ok.id).getLsbD 0 = false := by
      simp only [h10, BitVec.getLsbD_and, h1, a, decide_false, Bool.false_and]
    dsimp only [tpOf]
    rw [ite_eq_right a, h11, k, he.z.2]
    exact nat_zero

/-- Tape `t` of the table is where the fragment says, and has `len` words. -/
theorem tapeM_bwp {tb : W .u64} (t len : Nat) (hb : tb.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (tapeM tb t len) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (gVal = true → mem (V tb.id + BitVec.ofNat 64 t) = (V o.id, BitVec.ofNat 64 len))) := by
  unfold tapeM
  bstep p h1
  bstep c h2
  bstep k h3
  bstep u h4
  refine .pure fun _ _ _ => ⟨by omega, by wlt, fun tt => ?_⟩
  have h2 : V c.1.id = (mem (V p.id)).1 ∧ V c.2.id = (mem (V p.id)).2 := h2 tt
  rw [← h1]
  exact Prod.ext h2.1.symm ((h2.2.symm.trans (h4 tt)).trans h3)

theorem digestsM_bwp : ∀ (k : Nat) {p : W .u64} {n : Nat} {es : ESt}, p.id < n →
    SemBWP mem sponge CallOk V g gVal n es (digestsM p k) (fun o n' _ => n ≤ n' ∧ (o.length = k ∧ ∀ x ∈ o, x.Lt n') ∧
      (gVal = true → o.map (DW.v V) = (List.range k).map fun j => recAt mem (V p.id + BitVec.ofNat 64 (2 * j))))
  | 0, p, n, es, _ => by
    unfold digestsM; exact .pure fun _ _ _ => ⟨Nat.le_refl _, ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩, fun _ => rfl⟩
  | k + 1, p, n, es, hp => by
    unfold digestsM
    bfrag readD_bwp hp with x h1
    bstep q h2
    refine (digestsM_bwp k (by wlt)).step ?_
    intro r _ _ _ ⟨_, ⟨len, hr⟩, h3⟩
    refine .pure fun _ _ _ => ⟨by omega, ⟨by rw [List.length_cons, len], fun w h => ?_⟩, fun t => ?_⟩
    · rcases List.mem_cons.1 h with rfl | h
      · dlt
      · exact hr w h
    rw [List.map_cons, h1 t, h3 t, h2, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congr (congrArg List.cons (add_even_zero _).symm) (List.map_congr_left fun j _ => ?_)
    show recAt mem (V p.id + 2#64 + BitVec.ofNat 64 (2 * j)) = recAt mem (V p.id + BitVec.ofNat 64 (2 * (j + 1)))
    rw [BitVec.add_assoc, even_succ]

/-- A tape of two words that are `x` and `y`. -/
theorem pairM_bwp {tb : W .u64} (t : Nat) {x y : DW} (hb : tb.id < n) (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (pairM tb t x y) (fun _ n' _ => n ≤ n' ∧
      (gVal = true → ∃ b : Word, mem (V tb.id + BitVec.ofNat 64 t) = (b, 2#64) ∧ recAt mem b = x.v V ∧ recAt mem (b + 2#64) = y.v V)) := by
  unfold pairM
  bfrag tapeM_bwp t 2 hb with b h1
  bfrag readD_bwp (by wlt) with u h2
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h3⟩
  bstep q h4
  bfrag readD_bwp (by wlt) with v h5
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, h6⟩
  exact ⟨by omega, fun tt => ⟨V b.id, h1 tt, (h2 tt).symm.trans (h3 tt), by rw [← h4, ← h5 tt]; exact h6 tt⟩⟩

end

/-! ## The tapes of a leg -/

/-- The words of the tape at `b` with `len` words. -/
def wordsAt (mem : Heap) (b : Word) (len : Nat) : List Dg := (List.range len).map fun j => recAt mem (b + BitVec.ofNat 64 (2 * j))

/-- A tape of the table is its words. -/
private theorem tape_words {mem : Heap} {tb b : Word} {t len : Nat} (ht : t < 6) (hl : len < 2 ^ 64)
    (h : mem (tb + BitVec.ofNat 64 t) = (b, BitVec.ofNat 64 len)) (i : Nat) :
    tpOf mem tb t i = tapeOf ((wordsAt mem b len).map Dg.nat) i := by
  dsimp only [tpOf]
  rw [ite_eq_left ht, h]
  dsimp only
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, shl_even]
  dsimp only [tapeOf, wordsAt]
  rw [List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases l : i < len
  · rw [ite_eq_left l, List.getElem?_range l]; rfl
  · rw [ite_eq_right l, List.getElem?_eq_none (by rw [List.length_range]; omega)]; rfl

/-- **The tapes a leg's lane has required are the machine's tapes of the leg.** The table at `tb` has the key's words, the two commitments and the leg's digest,
what comes in and what goes out, and no challenges; the sixth tape is the message, whatever words it has. -/
theorem tapes_eq {mem : Heap} {tb b₀ b₁ b₂ b₃ b₄ : Word} {kw : Nat} {before com y : Dg} {i0 i1 o0 o1 : Word} (hk : kw < 2 ^ 32)
    (t₀ : mem (tb + BitVec.ofNat 64 0) = (b₀, BitVec.ofNat 64 kw))
    (t₁ : mem (tb + BitVec.ofNat 64 1) = (b₁, BitVec.ofNat 64 3)) (h₀ : recAt mem b₁ = before) (h₁ : recAt mem (b₁ + 2#64) = com)
    (h₂ : recAt mem (b₁ + 4#64) = y)
    (t₂ : mem (tb + BitVec.ofNat 64 2) = (b₂, 2#64)) (u₀ : recAt mem b₂ = ⟨i0, 0#64, 0#64, 0#64⟩) (u₁ : recAt mem (b₂ + 2#64) = ⟨i1, 0#64, 0#64, 0#64⟩)
    (t₃ : mem (tb + BitVec.ofNat 64 3) = (b₃, 2#64)) (w₀ : recAt mem b₃ = ⟨o0, 0#64, 0#64, 0#64⟩) (w₁ : recAt mem (b₃ + 2#64) = ⟨o1, 0#64, 0#64, 0#64⟩)
    (t₄ : mem (tb + BitVec.ofNat 64 4) = (b₄, BitVec.ofNat 64 0)) :
    ∃ msg : List Dg, tpOf mem tb = tapesC (tapeOf ((wordsAt mem b₀ kw).map Dg.nat)) (tapeOf [before.nat, com.nat, y.nat]) (tapeOf [i0.toNat, i1.toNat])
      (tapeOf [o0.toNat, o1.toNat]) zerosC (pushTC (tapeOf (msg.map Dg.nat)) (fun _ => zerosC)) := by
  refine ⟨wordsAt mem (mem (tb + BitVec.ofNat 64 5)).1 (mem (tb + BitVec.ofNat 64 5)).2.toNat, funext fun t => funext fun i => ?_⟩
  match t with
  | 0 => exact tape_words (by decide) (by omega) t₀ i
  | 1 =>
    refine (tape_words (len := 3) (by decide) (by decide) t₁ i).trans (congrArg (fun l => tapeOf l i) ?_)
    show [(recAt mem (b₁ + BitVec.ofNat 64 (2 * 0))).nat, (recAt mem (b₁ + 2#64)).nat, (recAt mem (b₁ + 4#64)).nat] = _
    rw [add_even_zero, h₀, h₁, h₂]
  | 2 =>
    refine (tape_words (len := 2) (by decide) (by decide) t₂ i).trans (congrArg (fun l => tapeOf l i) ?_)
    show [(recAt mem (b₂ + BitVec.ofNat 64 (2 * 0))).nat, (recAt mem (b₂ + 2#64)).nat] = _
    rw [add_even_zero, u₀, u₁, nat_word, nat_word]
  | 3 =>
    refine (tape_words (len := 2) (by decide) (by decide) t₃ i).trans (congrArg (fun l => tapeOf l i) ?_)
    show [(recAt mem (b₃ + BitVec.ofNat 64 (2 * 0))).nat, (recAt mem (b₃ + 2#64)).nat] = _
    rw [add_even_zero, w₀, w₁, nat_word, nat_word]
  | 4 => exact (tape_words (len := 0) (by decide) (by decide) t₄ i).trans (by simp [tapeOf, wordsAt]; rfl)
  | 5 => exact tape_words (by decide) (BitVec.isLt _) (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) i
  | t + 6 =>
    dsimp only [tpOf]
    rw [ite_eq_right (by omega)]
    rfl

#assert_std_axioms hintM_bwp rdM_bwp tapeM_bwp digestsM_bwp pairM_bwp tapes_eq

end PanZk.Zkvm.SolanaSquared.Book
