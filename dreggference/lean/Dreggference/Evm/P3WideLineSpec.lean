-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3WideLine
import Dreggference.Evm.P3OrdinaryFront

/-!
# What straight-line field code computes

`P3WideLine.Fx` and `P3WideLine.Ln` are the field expressions and store blocks the round
evaluators run. Over `P3GateField.F`, with memory read through `rep`:

* `dec`: the element of `F` a packed word holds, read off its six planes (`dec_rep`);
* `fx_spec`: from memory whose words at the addresses an expression loads are the packed words of
  `ρ`, the expression's statement leaves the packed word of `Fx.eval ρ` on the stack and changes no
  byte from 96 on (`P3Wide.times` uses the 96 scratch bytes below);
* `ln_spec`: a block whose loads are each covered by the addresses known so far (`Ln.ok`), and
  whose stores go to 32-aligned words from 96 on (`Good`), leaves the packed words of `Ln.run ρ` at
  every known address (`Ln.out`), and changes no byte from 96 on outside the words it stores.

Both are partial correctness: any exceptional halt is allowed.
-/

namespace Dreggference.Evm.P3WideLine
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length scratch scratch_frame times_tail)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt rep_add product_rep tw tw_valid plane_eq rep_limbs)
open Dreggference.Evm.RowRadix (W decode wire_roundtrip)
open Dreggference.Evm.P3GateField (limbs induction_limbs)
open Dsig.Piop CommRingOps
open Dsig.BinField (GF2_64)
set_option autoImplicit false

/-! ## Packed words as field elements -/

/-- Plane `s` of a word: bit `s` of each byte. -/
def plane (n s : Nat) : Nat := W &&& (n >>> s)

/-- The coefficient of `GF(2^64)` whose two tower planes a word holds at planes `2k` and `2k + 1`. -/
def coeffAt (n k : Nat) : GF2_64 := GF2_64.ofNat (decode 64 (plane n (2 * k), plane n (2 * k + 1)))

/-- The element of `F` a packed word holds, read off its planes (a word that holds none reads as
some element; `Fits` says which words are packed words). -/
def dec (n : Nat) : F := limbs (coeffAt n 0) (coeffAt n 1) (coeffAt n 2)

theorem coeffAt_tw (a : GF2_64) (n k : Nat) (h1 : plane n (2 * k) = (tw a).1)
    (h2 : plane n (2 * k + 1) = (tw a).2) : coeffAt n k = a := by
  unfold coeffAt
  rw [h1, h2]
  apply GF2_64.ext
  show decode 64 (tw a) % 2 ^ 64 = a.val
  rw [tw, wire_roundtrip a.val a.isLt, Nat.mod_eq_of_lt a.isLt]

/-- **`dec` reads back the packed word of every element.** -/
theorem dec_rep (x : F) : dec (rep x) = x := by
  apply induction_limbs x; intro a0 a1 a2
  have p (s : Nat) (hs : s < 6) := plane_eq (tw_valid a0) (tw_valid a1) (tw_valid a2) s hs
  show limbs _ _ _ = _
  rw [rep_limbs, coeffAt_tw a0 _ 0 (p 0 (by decide)) (p 1 (by decide)),
    coeffAt_tw a1 _ 1 (p 2 (by decide)) (p 3 (by decide)),
    coeffAt_tw a2 _ 2 (p 4 (by decide)) (p 5 (by decide))]

/-- A word that is the packed word of an element of `F` (decided by computing `dec`). -/
def Fits (n : Nat) : Bool := rep (dec n) == n

theorem fits_iff {n : Nat} : Fits n = true ↔ ∃ x : F, rep x = n :=
  ⟨fun h => ⟨dec n, beq_iff_eq.1 h⟩, fun ⟨x, hx⟩ => by subst hx; rw [Fits, dec_rep]; exact beq_self_eq_true _⟩

/-! ## Meaning -/

/-- The value of an expression when the word at each address `a` holds `ρ a`. -/
def Fx.eval (ρ : Nat → F) : Fx → F
  | .ld a => ρ a
  | .zero => CommRingOps.zero
  | .one => CommRingOps.one
  | .k n => dec n
  | .xor x y => CommRingOps.add (x.eval ρ) (y.eval ρ)
  | .mul x y => CommRingOps.mul (x.eval ρ) (y.eval ρ)

/-- `ρ` with address `a` holding `x`. -/
def assign (ρ : Nat → F) (a : Nat) (x : F) : Nat → F := fun b => if b = a then x else ρ b

mutual
/-- The values after a block. -/
def Ln.run : Ln → (Nat → F) → Nat → F
  | .put a x, ρ => assign ρ a (x.eval ρ)
  | .seq l, ρ => Ln.runs l ρ

def Ln.runs : List Ln → (Nat → F) → Nat → F
  | [], ρ => ρ
  | x :: l, ρ => Ln.runs l (x.run ρ)
end

/-- A store address the reasoning covers: a 32-aligned word from 96 on. -/
def Good (a : Nat) : Bool := 96 ≤ a && a % 32 == 0 && a < 2 ^ 64

mutual
/-- The addresses known after a block, from the known addresses `S`. -/
def Ln.out : Ln → List Nat → List Nat
  | .put a _, S => a :: S
  | .seq l, S => Ln.outs l S

def Ln.outs : List Ln → List Nat → List Nat
  | [], S => S
  | x :: l, S => Ln.outs l (x.out S)
end

mutual
/-- Every load of the block reads a known address, every constant it pushes is a packed word
(`Fits`) and every store is `Good`. -/
def Ln.ok : Ln → List Nat → Bool
  | .put a x, S => x.reads.all (S.contains ·) && x.consts.all Fits && Good a
  | .seq l, S => Ln.oks l S

def Ln.oks : List Ln → List Nat → Bool
  | [], _ => true
  | x :: l, S => x.ok S && Ln.oks l (x.out S)
end

mutual
/-- The addresses a block stores. -/
def Ln.writes : Ln → List Nat
  | .put a _ => [a]
  | .seq l => Ln.writess l

def Ln.writess : List Ln → List Nat
  | [] => []
  | x :: l => x.writes ++ Ln.writess l
end

/-! ## Memory -/

/-- The words at the addresses `S` are the packed words of `ρ`. -/
def Agree (G : Nat → UInt8) (ρ : Nat → F) (S : List Nat) : Prop := ∀ a ∈ S, val G a = rep (ρ a)

/-- Every byte from 96 on outside the words at `W` is unchanged. -/
def Frame (G G' : Nat → UInt8) (W : List Nat) : Prop :=
  ∀ k, 96 ≤ k → (∀ a ∈ W, k < a ∨ a + 32 ≤ k) → G' k = G k

theorem good_iff {a : Nat} : Good a = true ↔ 96 ≤ a ∧ a % 32 = 0 ∧ a < 2 ^ 64 := by
  simp [Good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

theorem apart {a b : Nat} (ha : Good a = true) (hb : Good b = true) (h : a ≠ b) : a + 32 ≤ b ∨ b + 32 ≤ a := by
  rw [good_iff] at ha hb
  omega

theorem agree_low {G G' : Nat → UInt8} {ρ : Nat → F} {S : List Nat} (hS : ∀ a ∈ S, Good a = true)
    (h : Agree G ρ S) (hk : ∀ k, 96 ≤ k → G' k = G k) : Agree G' ρ S := fun a ha => by
  have := (good_iff.1 (hS a ha)).1
  rw [val_congr fun k h1 _ => hk k (by omega)]
  exact h a ha

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem hoare_and' {P : Prop} {Pre Q : Frame.State → Prop} {X : EvmStmt}
    (h : P → EvmHoare fns ctx rank hidden Pre Q R X) :
    EvmHoare fns ctx rank hidden (fun t => Pre t ∧ P) Q R X := fun s ⟨hs, e⟩ => h e s hs

/-! ## Expressions -/

/-- **An expression leaves its value.** -/
theorem fx_spec (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    {S : List Nat} (hS : ∀ a ∈ S, Good a = true) {ρ : Nat → F} :
    ∀ (x : Fx), (∀ a ∈ x.reads, a ∈ S) → x.consts.all Fits = true → ∀ {G : Nat → UInt8} {st : List Nat}, Agree G ρ S →
      EvmHoare fns ctx rank hidden (Line w G st)
        (fun s => ∃ G', Line w G' (rep (x.eval ρ) :: st) s ∧ ∀ k, 96 ≤ k → G' k = G k) R x.stmt
  | .ld a, hx, _, G, st, hA => by
    have ha := good_iff.1 (hS a (hx a (List.mem_singleton_self a)))
    refine hoare_weaken (fun _ h => h) (fun t ht => ⟨G, ?_, fun _ _ => rfl⟩) (fun _ h => h)
      (prun_sound hR (EvmDsl.eMload (EvmDsl.pushNat a)) (F := G) (st := st) (σ := (G, val G a :: st)) (by
        simp only [EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some,
          P3OrdinaryProg.pstep_mload, Nat.mod_eq_of_lt (show a < 2 ^ 256 by omega)]))
    show Line w G (rep (ρ a) :: st) t
    rw [← hA a (hx a (List.mem_singleton_self a))]
    exact ht
  | .zero, _, _, G, st, _ => by
    refine hoare_weaken (fun _ h => h) (fun t ht => ⟨G, ?_, fun _ _ => rfl⟩) (fun _ h => h)
      (prun_sound hR (EvmDsl.pushNat 0) (prun_pushNat ctx.calldata 0 G st))
    show Line w G (rep (CommRingOps.zero : F) :: st) t
    rw [P3OrdinaryFront.rep_zero]; exact ht
  | .one, _, _, G, st, _ => by
    refine hoare_weaken (fun _ h => h) (fun t ht => ⟨G, ?_, fun _ _ => rfl⟩) (fun _ h => h)
      (prun_sound hR (EvmDsl.pushNat 1) (prun_pushNat ctx.calldata 1 G st))
    show Line w G (rep (CommRingOps.one : F) :: st) t
    rw [P3OrdinaryFront.rep_one]; exact ht
  | .k n, _, hk, G, st, _ => by
    refine hoare_weaken (fun _ h => h) (fun t ht => ⟨G, ?_, fun _ _ => rfl⟩) (fun _ h => h)
      (prun_sound hR (EvmDsl.pushNat n) (prun_pushNat ctx.calldata n G st))
    show Line w G (rep (dec n) :: st) t
    have e : rep (dec n) = n := beq_iff_eq.1 (show Fits n = true by simpa [Fx.consts] using hk)
    have hn : n % 2 ^ 256 = n := Nat.mod_eq_of_lt (e ▸ rep_lt _)
    rw [e]; rw [hn] at ht; exact ht
  | .xor x y, hx, hk, G, st, hA => by
    have hx' : ∀ a ∈ x.reads, a ∈ S := fun a h => hx a (List.mem_append_left _ h)
    have hy' : ∀ a ∈ y.reads, a ∈ S := fun a h => hx a (List.mem_append_right _ h)
    simp only [Fx.consts, List.all_append, Bool.and_eq_true] at hk
    show EvmHoare _ _ _ _ _ _ _ (.seq y.stmt (.seq x.stmt (.prim (.coreOp 0x18))))
    refine hoare_seq (fx_spec hR hfn hrank hS y hy' hk.2 hA) (P3OrdinaryRun.hoare_ex fun G1 => ?_)
    refine hoare_and' fun h1 => ?_
    refine hoare_seq (fx_spec hR hfn hrank hS x hx' hk.1 (agree_low hS hA h1)) (P3OrdinaryRun.hoare_ex fun G2 => ?_)
    refine hoare_and' fun h2 => ?_
    refine hoare_weaken (fun _ h => h) (fun t ht => ⟨G2, ?_, fun k hk => (h2 k hk).trans (h1 k hk)⟩)
      (fun _ h => h) (prun_sound hR (.prim (.coreOp 0x18)) (F := G2)
        (st := rep (x.eval ρ) :: rep (y.eval ρ) :: st) rfl)
    show Line w G2 (rep (CommRingOps.add (x.eval ρ) (y.eval ρ)) :: st) t
    rw [rep_add]; exact ht
  | .mul x y, hx, hk, G, st, hA => by
    have hx' : ∀ a ∈ x.reads, a ∈ S := fun a h => hx a (List.mem_append_left _ h)
    have hy' : ∀ a ∈ y.reads, a ∈ S := fun a h => hx a (List.mem_append_right _ h)
    simp only [Fx.consts, List.all_append, Bool.and_eq_true] at hk
    show EvmHoare _ _ _ _ _ _ _ (.seq x.stmt (.seq y.stmt (EvmDsl.seqList [EvmDsl.pushNat 32,
      .prim (.coreOp 0x52), EvmDsl.pushNat 0, .prim (.coreOp 0x52), .callFn 0,
      EvmDsl.eMload (EvmDsl.pushNat 64)])))
    refine hoare_seq (fx_spec hR hfn hrank hS x hx' hk.1 hA) (P3OrdinaryRun.hoare_ex fun G1 => ?_)
    refine hoare_and' fun h1 => ?_
    refine hoare_seq (fx_spec hR hfn hrank hS y hy' hk.2 (agree_low hS hA h1)) (P3OrdinaryRun.hoare_ex fun G2 => ?_)
    refine hoare_and' fun h2 => ?_
    have tt := times_tail (fns := fns) (ctx := ctx) (hidden := hidden) (w := w) hR hfn hrank
      (F := G2) (rep_lt (x.eval ρ)) (rep_lt (y.eval ρ)) st
    rw [product_rep] at tt
    exact hoare_weaken (fun _ h => h) (fun t ht => ⟨scratch G2 (rep (x.eval ρ)) (rep (y.eval ρ)), ht,
      fun k hk => by rw [scratch_frame _ _ _ _ hk, h2 k hk, h1 k hk]⟩) (fun _ h => h) tt

/-! ## Blocks -/

/-- A field expression can use the low scratch bytes. The store after it
adds exactly one word to the set of bytes the caller must exclude. -/
theorem frame_of_put {G G1 : Nat → UInt8} (low : ∀ k, 96 ≤ k → G1 k = G k) (a v : Nat) :
    Frame G (upd G1 a (word v)) [a] := by
  intro k hk hw
  have := hw a (List.mem_singleton_self a)
  rw [upd_apart _ _ _ (by rw [word_length]; omega)]
  exact low k hk

theorem frame_trans {G G1 G2 : Nat → UInt8} {W1 W2 : List Nat} (h1 : Frame G G1 W1) (h2 : Frame G1 G2 W2) :
    Frame G G2 (W1 ++ W2) := fun k hk hw =>
  (h2 k hk fun a ha => hw a (List.mem_append_right _ ha)).trans
    (h1 k hk fun a ha => hw a (List.mem_append_left _ ha))

theorem seqList_cons (a : EvmStmt) (l : List EvmStmt) :
    EvmDsl.seqList (a :: l) = match l with | [] => a | _ => .seq a (EvmDsl.seqList l) := by
  cases l <;> rfl

theorem hoare_skip' {P : Frame.State → Prop} : EvmHoare fns ctx rank hidden P P R .skip :=
  Tactics.hoare_skip fun _ h => h

mutual
/-- **A block stores its values.** -/
theorem ln_spec (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank) :
    ∀ (L : Ln) (S : List Nat) {G : Nat → UInt8} {ρ : Nat → F}, (∀ a ∈ S, Good a = true) →
      L.ok S = true → Agree G ρ S →
      EvmHoare fns ctx rank hidden (Line w G [])
        (fun s => ∃ G', Line w G' [] s ∧ Agree G' (L.run ρ) (L.out S) ∧ Frame G G' L.writes) R L.stmt
  | .put a x, S, G, ρ, hS, hok, hA => by
    simp only [Ln.ok, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hok
    obtain ⟨⟨hr, hk⟩, ha⟩ := hok
    have ha' := good_iff.1 ha
    show EvmHoare _ _ _ _ _ _ _ (.seq x.stmt (.seq (EvmDsl.pushNat a) (.prim (.coreOp 0x52))))
    refine hoare_seq (fx_spec hR hfn hrank hS x hr (by simpa using hk) hA) (P3OrdinaryRun.hoare_ex fun G1 => ?_)
    refine hoare_and' fun h1 => ?_
    refine hoare_weaken (fun _ h => h) (fun t ht => ⟨upd G1 a (word (rep (x.eval ρ))), ht, ?_, ?_⟩)
      (fun _ h => h) (prun_sound hR (.seq (EvmDsl.pushNat a) (.prim (.coreOp 0x52))) (F := G1) (st := [rep (x.eval ρ)])
        (σ := (upd G1 a (word (rep (x.eval ρ))), [])) (by
          simp only [prun, prun_pushNat, Option.bind_some, Nat.mod_eq_of_lt (show a < 2 ^ 256 by omega)]
          rfl))
    · intro b hb
      show val _ b = rep (assign ρ a (x.eval ρ) b)
      unfold assign
      rcases List.mem_cons.1 hb with rfl | hb
      · rw [if_pos rfl]; exact P3OrdinaryRun.val_word _ _ (rep_lt _)
      · by_cases e : b = a
        · subst e; rw [if_pos rfl]; exact P3OrdinaryRun.val_word _ _ (rep_lt _)
        · rw [if_neg e, val_upd_apart _ _ (word_length _) (apart (hS b hb) ha e),
            val_congr fun k h1' _ => h1 k (by have := (good_iff.1 (hS b hb)).1; omega)]
          exact hA b hb
    · exact frame_of_put h1 a _
  | .seq l, S, G, ρ, hS, hok, hA => lns_spec hR hfn hrank l S hS hok hA

theorem lns_spec (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank) :
    ∀ (l : List Ln) (S : List Nat) {G : Nat → UInt8} {ρ : Nat → F}, (∀ a ∈ S, Good a = true) →
      Ln.oks l S = true → Agree G ρ S →
      EvmHoare fns ctx rank hidden (Line w G [])
        (fun s => ∃ G', Line w G' [] s ∧ Agree G' (Ln.runs l ρ) (Ln.outs l S) ∧ Frame G G' (Ln.writess l))
        R (EvmDsl.seqList (Ln.stmts l))
  | [], S, G, ρ, _, _, hA => hoare_weaken (fun _ h => h) (fun t ht => ⟨G, ht, hA, fun _ _ _ => rfl⟩)
      (fun _ h => h) hoare_skip'
  | x :: l, S, G, ρ, hS, hok, hA => by
    simp only [Ln.oks, Bool.and_eq_true] at hok
    obtain ⟨h1, h2⟩ := hok
    have hS' : ∀ a ∈ x.out S, Good a = true := out_good x S hS h1
    have hx := ln_spec hR hfn hrank x S hS h1 hA
    show EvmHoare _ _ _ _ _ _ _ (EvmDsl.seqList (x.stmt :: Ln.stmts l))
    rw [seqList_cons]
    cases l with
    | nil =>
      refine hoare_weaken (fun _ h => h) (fun t ⟨G', ht, ha, hf⟩ => ⟨G', ht, ha, ?_⟩) (fun _ h => h) hx
      simpa [Ln.writess] using hf
    | cons y l' =>
      refine hoare_seq hx (P3OrdinaryRun.hoare_ex fun G1 => ?_)
      intro s ⟨hs, ha1, hf1⟩
      exact hoare_weaken (fun _ h => h) (fun t ⟨G2, ht, ha2, hf2⟩ => ⟨G2, ht, ha2, frame_trans hf1 hf2⟩)
        (fun _ h => h) (lns_spec hR hfn hrank (y :: l') (x.out S) hS' h2 ha1) s hs

/-- The known addresses stay `Good`. -/
theorem out_good : ∀ (L : Ln) (S : List Nat), (∀ a ∈ S, Good a = true) → L.ok S = true →
    ∀ a ∈ L.out S, Good a = true
  | .put a x, S, hS, hok, b, hb => by
    simp only [Ln.ok, Bool.and_eq_true] at hok
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hok.2
    · exact hS b hb
  | .seq l, S, hS, hok, b, hb => outs_good l S hS hok b hb

theorem outs_good : ∀ (l : List Ln) (S : List Nat), (∀ a ∈ S, Good a = true) → Ln.oks l S = true →
    ∀ a ∈ Ln.outs l S, Good a = true
  | [], S, hS, _, b, hb => hS b hb
  | x :: l, S, hS, hok, b, hb => by
    simp only [Ln.oks, Bool.and_eq_true] at hok
    exact outs_good l (x.out S) (out_good x S hS hok.1) hok.2 b hb
end

#assert_std_axioms dec_rep fits_iff fx_spec frame_of_put ln_spec

end Dreggference.Evm.P3WideLine
