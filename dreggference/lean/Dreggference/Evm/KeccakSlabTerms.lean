-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabShift

/-!
# One term of a key, read and added to its row

A key's `WPRG` holds, for each side of each row, a range of terms of six bytes: a word index, a shift's tag and its amount.
`Ent` is a term read off the call data (`entAt`), `Ent.Ok` what the contract checks of it, and `Ent.slot` the bucket of its
canonical shift, none when the shift maps every word to zero. `term_wp`: one turn of the term loop of `fWeights` checks
the term and adds the `eq` weight of its word to the row's sum for that bucket, which it marks as touched.
-/

namespace Dreggference.Evm.KeccakSlab.Run
open Jaune Dreggference.Evm Dreggference.Evm.KeccakSlab
open Dreggference.Evm.KeccakSlab.Mul (rep rep_lt rep_add rep_one rep_zero)
open Dreggference.Evm.KeccakSlab.Binding (wordAt' wordAt_lt)
open Dreggference.Evm.P3GateField (F)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit (SlabShiftOp)
open Dsig.Verifier.WiringSpec (sumList)
open Dsig.Verifier.WordRowsSpec (sumList_append)
set_option autoImplicit false

/-! ## Terms -/

structure Ent where
  row : Nat
  side : Nat
  word : Nat
  tag : Nat
  arg : Nat

/-- The term at a byte of the call data: two bytes of word index, two that must be zero, the tag, the amount. -/
def entAt (data : Bytes) (row side p : Nat) : Ent :=
  let s := wordAt' data p
  ⟨row, side, (s >>> 248) ||| ((s >>> 232) &&& 0xff00), (s >>> 208 &&& 0xffff) >>> 8, (s >>> 208 &&& 0xffff) &&& 0xff⟩

/-- The canonical amount of a shift, none when it maps every word to zero. -/
def live (t a : Nat) : Option Nat :=
  if t = 1 ∨ t = 2 then if a < 64 then some a else none
  else if t = 3 then some (min a 63)
  else if t = 4 then some (a % 32)
  else if t = 5 then some (a % 64)
  else if t = 6 ∨ t = 7 then if a < 32 then some a else none
  else some 0

def Ent.slot (e : Ent) : Option Nat := (live e.tag e.arg).map fun a => 512 * e.side + 64 * e.tag + a

/-- What the contract checks: the word is one of the circuit's, the tag is known, the identity has no amount. -/
structure Ent.Ok (W : Nat) (e : Ent) : Prop where
  word : e.word < W
  tag : e.tag ≤ 7
  id : e.tag = 0 → e.arg = 0

theorem live_canon {t a b : Nat} (ht : t ≤ 7) (h : live t a = some b) : Canon t b := by
  unfold live at h
  refine ⟨ht, ?_, ?_⟩ <;> (repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> omega

theorem slot_lt {e : Ent} {W s : Nat} (ok : e.Ok W) (hs : e.side < 3) (h : e.slot = some s) : s < 1536 := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  have := (live_canon ok.tag ha).2.1
  have := ok.tag
  omega

/-- The sum of a row's terms in one bucket. -/
def rsum (eW : Nat → F) (ts : List Ent) (s : Nat) : F := sumList (ts.map fun e => if e.slot = some s then eW e.word else zero)

theorem rsum_snoc (eW : Nat → F) (ts : List Ent) (e : Ent) (s : Nat) : rsum eW (ts ++ [e]) s = add (rsum eW ts s) (if e.slot = some s then eW e.word else zero) := by
  unfold rsum
  rw [List.map_append, sumList_append]
  simp only [List.map_cons, List.map_nil, sumList, LawfulCommRing.add_zero]

section
variable {data : Bytes} {Γ : Nat → Option Spec} {rank : Nat}

/-! ## The memory of the row loop -/

/-- Where the tables are, in words. -/
structure Lay where
  eI : Nat
  eW : Nat
  bk : Nat
  rt : Nat
  seen : Nat
  touched : Nat

structure Lay.Ok (L : Lay) (N W : Nat) : Prop where
  low : 4096 ≤ L.eI ∧ 4096 ≤ L.eW
  i : L.eI + N ≤ L.bk
  w : L.eW + W ≤ L.bk
  b : L.bk + 1536 ≤ L.rt
  r : L.rt + 1536 ≤ L.seen
  s : L.seen + 1536 ≤ L.touched
  top : L.touched < 2 ^ 40

/-- Words that the loops may change. -/
def rowD (L : Lay) (i : Nat) : Prop := (128 ≤ i ∧ i ≤ 137) ∨ (181 ≤ i ∧ i ≤ 183) ∨ i = 658 ∨ (666 ≤ i ∧ i ≤ 677) ∨ (705 ≤ i ∧ i ≤ 707) ∨ L.bk ≤ i

/-- The registers that hold the layout and the key's bounds: `N` rows, `M` terms, `W` words, offsets at byte `O`, terms at `T`. -/
structure Regs (L : Lay) (N M W O T : Nat) (μ : Mem) : Prop where
  rows : μ 184 = N
  terms : μ 185 = M
  offs : μ 187 = O
  termsB : μ 188 = T
  eI : μ 189 = 32 * L.eI
  eW : μ 190 = 32 * L.eW
  bk : μ 191 = 32 * L.bk
  words : μ 656 = W
  rt : μ 663 = 32 * L.rt
  seen : μ 664 = 32 * L.seen
  touched : μ 665 = 32 * L.touched

theorem Regs.same {L : Lay} {N M W O T : Nat} {μ ν : Mem} (h : Regs L N M W O T μ) (s : Same (rowD L) μ ν) (hb : 4096 ≤ L.bk) : Regs L N M W O T ν := by
  have k : ∀ i, (184 ≤ i ∧ i ≤ 191) ∨ i = 656 ∨ (663 ≤ i ∧ i ≤ 665) → ν i = μ i := fun i hi => s i (by simp only [rowD]; omega)
  exact ⟨(k 184 (by decide)).trans h.rows, (k 185 (by decide)).trans h.terms, (k 187 (by decide)).trans h.offs, (k 188 (by decide)).trans h.termsB, (k 189 (by decide)).trans h.eI,
    (k 190 (by decide)).trans h.eW, (k 191 (by decide)).trans h.bk, (k 656 (by decide)).trans h.words, (k 663 (by decide)).trans h.rt, (k 664 (by decide)).trans h.seen, (k 665 (by decide)).trans h.touched⟩

/-- The row's sums of the terms `ts`, and the buckets they touched: each once, marked with the row's number plus one. -/
structure RowSums (L : Lay) (eW : Nat → F) (i : Nat) (ts : List Ent) (μ : Mem) : Prop where
  sums : ∀ s, s < 1536 → μ (L.rt + s) = rep (rsum eW ts s)
  marks : ∀ s, s < 1536 → μ (L.seen + s) ≤ i + 1
  list : ∃ l : List Nat, l.Nodup ∧ l.length ≤ ts.length ∧ μ 666 = l.length ∧ (∀ j (h : j < l.length), μ (L.touched + j) = l[j]) ∧
    (∀ s, s < 1536 → (μ (L.seen + s) = i + 1 ↔ s ∈ l)) ∧ (∀ s ∈ l, s < 1536) ∧ ∀ s, s < 1536 → s ∉ l → rsum eW ts s = zero

theorem slot_xor : ∀ s : Fin 3, ∀ t : Fin 8, ∀ a : Fin 64, (s.val * 512) ^^^ ((t.val <<< 6) ^^^ a.val) = 512 * s.val + 64 * t.val + a.val := by decide +kernel

/-- **The end of a turn**: the word's weight goes to bucket `s` of the row. -/
theorem add_wp {L : Lay} {N M W O T i σ t a w : Nat} {eW : Nat → F} {ts : List Ent} {e : Ent} {ξ : Mem} {Q : Mem → Prop} (lay : L.Ok N W) (rg : Regs L N M W O T ξ)
    (tb : Arr ξ L.eW W eW) (hσ : σ < 3) (cn : Canon t a) (hw : w < W) (hi : i < 2 ^ 32) (len : ts.length < 2 ^ 33) (h53 : ξ 181 = i) (h12 : ξ 668 = w) (h13 : ξ 669 = t) (h14 : ξ 670 = a) (h20 : ξ 676 = σ * 512)
    (es : e.slot = some (512 * σ + 64 * t + a)) (ew : e.word = w) (rs : RowSums L eW i ts ξ)
    (h : ∀ ν, RowSums L eW i (ts ++ [e]) ν → Same (fun j => j = 666 ∨ j = 671 ∨ j = 705 ∨ j = 706 ∨ L.rt ≤ j) ξ ν → Q ν) :
    (S.block [
      .set (Fr 15) (X.xors [.r (Fr 20), .shl (.r (Fr 13)) (.k 6), .r (Fr 14)]),
      .set (Fr 49) (X.adr (.r (Fr 7)) (.r (Fr 15))),
      .store (.r (Fr 49)) (.xor (.m (.r (Fr 49))) (X.idx (.r (R 62)) (.r (Fr 12)))),
      .set (Fr 50) (X.adr (.r (Fr 8)) (.r (Fr 15))),
      S.when' (X.ne (.m (.r (Fr 50))) (X.inc (R 53))) (.block [
        .store (.r (Fr 50)) (X.inc (R 53)),
        .store (X.adr (.r (Fr 9)) (.r (Fr 10))) (.r (Fr 15)),
        S.up (Fr 10)])]).wp data Γ rank Q ξ := by
  obtain ⟨⟨l1, l2⟩, l3, l4, l5, l6, l7, l8⟩ := lay
  let s := 512 * σ + 64 * t + a
  have hs : s < 1536 := by have := cn.1; have := cn.2.1; omega
  have v15 : (X.xors [.r (Fr 20), .shl (.r (Fr 13)) (.k 6), .r (Fr 14)]).ev data ξ = s := by
    show ξ 676 ^^^ ((ξ 669 <<< (6 % 2 ^ 256)) % 2 ^ 256 ^^^ ξ 670) = _
    rw [h20, h13, h14, show 6 % 2 ^ 256 = 6 by decide, Nat.mod_eq_of_lt (show t <<< 6 < 2 ^ 256 by rw [Nat.shiftLeft_eq]; have := cn.1; omega)]
    exact slot_xor ⟨σ, hσ⟩ ⟨t, by have := cn.1; omega⟩ ⟨a, cn.2.1⟩
  have o : ∀ i, i < 1000 → i < 2 ^ 64 := fun i h => Nat.lt_trans h (by decide)
  refine ⟨by decide, ⟨o 676 (by decide), ⟨o 669 (by decide), trivial⟩, o 670 (by decide)⟩, ?_⟩
  rw [v15]
  let ξ1 := put ξ 671 s
  have k1 : ∀ j, j ≠ 671 → ξ1 j = ξ j := fun j hj => put_ne _ _ hj
  have v49 : (X.adr (.r (Fr 7)) (.r (Fr 15))).ev data ξ1 = 32 * (L.rt + s) :=
    adr_ev (p := L.rt) (k := s) ((k1 663 (by decide)).trans rg.rt) (put_same _ _ _) (by omega)
  refine ⟨by decide, ⟨o 663 (by decide), o 671 (by decide), trivial⟩, ?_⟩
  rw [show (put ξ (Fr 15) s) = ξ1 from rfl, v49]
  let ξ2 := put ξ1 705 (32 * (L.rt + s))
  have k2 : ∀ j, j ≠ 671 → j ≠ 705 → ξ2 j = ξ j := fun j h1 h2 => (put_ne _ _ h2).trans (k1 j h1)
  have e49 : (X.r (Fr 49)).ev data ξ2 = 32 * (L.rt + s) := put_same _ _ _
  have ob := idx_ok (data := data) (μ := ξ2) (b := .r (R 62)) (i := .r (Fr 12)) (p := L.eW) (k := w) (o 190 (by decide)) (o 668 (by decide)) ((k2 190 (by decide) (by decide)).trans rg.eW)
    ((k2 668 (by decide) (by decide)).trans h12) (by omega)
  have ov := idx_ev (data := data) (μ := ξ2) (b := .r (R 62)) (i := .r (Fr 12)) (p := L.eW) (k := w) ((k2 190 (by decide) (by decide)).trans rg.eW)
    ((k2 668 (by decide) (by decide)).trans h12) (by omega)
  refine ⟨o 705 (by decide), ⟨⟨o 705 (by decide), by rw [e49]; omega⟩, ob⟩, by rw [show (put ξ1 (Fr 49) (32 * (L.rt + s))) = ξ2 from rfl, e49]; omega, ?_⟩
  have vs : (X.xor (.m (.r (Fr 49))) (X.idx (.r (R 62)) (.r (Fr 12)))).ev data ξ2 = rep (rsum eW (ts ++ [e]) s) := by
    show ξ2 ((X.r (Fr 49)).ev data ξ2 / 32) ^^^ (X.idx _ _).ev data ξ2 = _
    rw [e49, Nat.mul_div_cancel_left _ (by decide), ov, k2 _ (by omega) (by omega), k2 _ (by omega) (by omega), rs.sums s hs, tb w hw, ← rep_add, rsum_snoc, ite_eq_left es, ew]
  rw [show (put ξ1 (Fr 49) (32 * (L.rt + s))) = ξ2 from rfl, e49, vs, Nat.mul_div_cancel_left _ (by decide)]
  let ξ3 := put ξ2 (L.rt + s) (rep (rsum eW (ts ++ [e]) s))
  have k3 : ∀ j, j ≠ 671 → j ≠ 705 → j ≠ L.rt + s → ξ3 j = ξ j := fun j h1 h2 h3 => (put_ne _ _ h3).trans (k2 j h1 h2)
  have v50 : (X.adr (.r (Fr 8)) (.r (Fr 15))).ev data ξ3 = 32 * (L.seen + s) :=
    adr_ev (p := L.seen) (k := s) ((k3 664 (by decide) (by decide) (by omega)).trans rg.seen)
      (by show ξ3 671 = s; rw [show ξ3 671 = ξ2 671 from put_ne _ _ (by omega), show ξ2 671 = ξ1 671 from put_ne _ _ (by decide)]; exact put_same _ _ _) (by omega)
  refine ⟨by decide, ⟨o 664 (by decide), o 671 (by decide), trivial⟩, ?_⟩
  rw [show put ξ2 (L.rt + s) (rep (rsum eW (ts ++ [e]) s)) = ξ3 from rfl, v50]
  let ξ4 := put ξ3 706 (32 * (L.seen + s))
  have k4 : ∀ j, j ≠ 671 → j ≠ 705 → j ≠ 706 → j ≠ L.rt + s → ξ4 j = ξ j := fun j h1 h2 h3 h4 => (put_ne _ _ h3).trans (k3 j h1 h2 h4)
  have e50 : (X.r (Fr 50)).ev data ξ4 = 32 * (L.seen + s) := put_same _ _ _
  have v53 : (X.inc (R 53)).ev data ξ4 = i + 1 := by show (ξ4 181 + 1 % 2 ^ 256) % 2 ^ 256 = _; rw [k4 181 (by decide) (by decide) (by decide) (by omega), h53]; omega
  have m50 : (X.m (.r (Fr 50))).ev data ξ4 = ξ (L.seen + s) := by
    show ξ4 ((X.r (Fr 50)).ev data ξ4 / 32) = _
    rw [e50, Nat.mul_div_cancel_left _ (by decide), k4 _ (by omega) (by omega) (by omega) (by omega)]
  obtain ⟨l, nd, ll, h10, hl, mk, lt, un⟩ := rs.list
  -- the sums, wherever these words are kept
  have sums : ∀ ν : Mem, (∀ j, L.rt ≤ j → j < L.rt + 1536 → ν j = ξ4 j) → ∀ s', s' < 1536 → ν (L.rt + s') = rep (rsum eW (ts ++ [e]) s') := by
    intro ν hν s' hs'
    rw [hν _ (by omega) (by omega)]
    by_cases q : s' = s
    · subst q; rw [show ξ4 (L.rt + s) = ξ3 (L.rt + s) from put_ne _ _ (by omega)]; exact put_same _ _ _
    · rw [k4 _ (by omega) (by omega) (by omega) (by omega), rs.sums s' hs', rsum_snoc, ite_eq_right (by rw [es]; intro h; exact q (Option.some.inj h).symm), LawfulCommRing.add_zero]
  have off : ∀ s', s' ≠ s → rsum eW (ts ++ [e]) s' = rsum eW ts s' := fun s' q => by
    rw [rsum_snoc, ite_eq_right (by rw [es]; intro h; exact q (Option.some.inj h).symm), LawfulCommRing.add_zero]
  have nv : (X.ne (.m (.r (Fr 50))) (X.inc (R 53))).ev data ξ4 = if (if ξ (L.seen + s) = i + 1 then 1 else 0) = 0 then 1 else 0 := isz_ev (eq_ev m50 v53)
  refine ⟨⟨⟨o 706 (by decide), by rw [show put ξ3 (Fr 50) (32 * (L.seen + s)) = ξ4 from rfl, e50]; omega⟩, o 181 (by decide), trivial⟩, fun hn => ?_, fun hz => ?_⟩
  · -- a bucket not touched before
    have fresh : ξ (L.seen + s) ≠ i + 1 := by
      have hn : (X.ne (.m (.r (Fr 50))) (X.inc (R 53))).ev data ξ4 ≠ 0 := hn
      rw [nv] at hn; exact ite00.1 (ite01.1 hn)
    have nl : s ∉ l := fun h => fresh ((mk s hs).2 h)
    refine ⟨o 706 (by decide), ⟨o 181 (by decide), trivial⟩, by rw [show put ξ3 (Fr 50) (32 * (L.seen + s)) = ξ4 from rfl, e50]; omega, ?_⟩
    rw [show put ξ3 (Fr 50) (32 * (L.seen + s)) = ξ4 from rfl, e50, v53, Nat.mul_div_cancel_left _ (by decide)]
    let ξ5 := put ξ4 (L.seen + s) (i + 1)
    have k5 : ∀ j, j ≠ 671 → j ≠ 705 → j ≠ 706 → j ≠ L.rt + s → j ≠ L.seen + s → ξ5 j = ξ j := fun j h1 h2 h3 h4 h5 => (put_ne _ _ h5).trans (k4 j h1 h2 h3 h4)
    have va : (X.adr (.r (Fr 9)) (.r (Fr 10))).ev data ξ5 = 32 * (L.touched + l.length) :=
      adr_ev (p := L.touched) (k := l.length) ((k5 665 (by decide) (by decide) (by decide) (by omega) (by omega)).trans rg.touched)
        ((k5 666 (by decide) (by decide) (by decide) (by omega) (by omega)).trans h10) (by omega)
    have s15 : ξ5 671 = s := by
      rw [show ξ5 671 = ξ4 671 from put_ne _ _ (by omega), show ξ4 671 = ξ3 671 from put_ne _ _ (by decide), show ξ3 671 = ξ2 671 from put_ne _ _ (by omega),
        show ξ2 671 = ξ1 671 from put_ne _ _ (by decide)]; exact put_same _ _ _
    refine ⟨⟨o 665 (by decide), o 666 (by decide), trivial⟩, o 671 (by decide), by rw [show put ξ4 (L.seen + s) (i + 1) = ξ5 from rfl, va]; omega, ?_⟩
    rw [show put ξ4 (L.seen + s) (i + 1) = ξ5 from rfl, va, Nat.mul_div_cancel_left _ (by decide), show (X.r (Fr 15)).ev data ξ5 = s from s15]
    let ξ6 := put ξ5 (L.touched + l.length) s
    have k6 : ∀ j, j ≠ 671 → j ≠ 705 → j ≠ 706 → j ≠ L.rt + s → j ≠ L.seen + s → j ≠ L.touched + l.length → ξ6 j = ξ j := fun j h1 h2 h3 h4 h5 h6 =>
      (put_ne _ _ h6).trans (k5 j h1 h2 h3 h4 h5)
    have v10 : (X.inc (Fr 10)).ev data ξ6 = l.length + 1 := by
      show (ξ6 666 + 1 % 2 ^ 256) % 2 ^ 256 = _; rw [k6 666 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega), h10]; omega
    refine ⟨by decide, ⟨o 666 (by decide), trivial⟩, ?_⟩
    rw [show put ξ5 (L.touched + l.length) s = ξ6 from rfl, v10]
    have p6 : ∀ j, j ≠ 666 → put ξ6 (Fr 10) (l.length + 1) j = ξ6 j := fun j h => put_ne _ _ h
    refine h _ ⟨sums _ fun j h1 h2 => ?_, fun s' hs' => ?_, ⟨l ++ [s], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ fun j hj => ?_
    · rw [p6 _ (by omega), show ξ6 j = ξ5 j from put_ne _ _ (by omega)]; exact put_ne _ _ (by omega)
    · rw [p6 _ (by omega), show ξ6 (L.seen + s') = ξ5 (L.seen + s') from put_ne _ _ (by omega)]
      by_cases q : s' = s
      · subst q; rw [show ξ5 (L.seen + s) = i + 1 from put_same _ _ _]
      · rw [k5 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact rs.marks s' hs'
    · rw [List.nodup_append]
      exact ⟨nd, by simp, fun x hx y hy e => nl (by rw [List.mem_singleton] at hy; rw [← hy, ← e]; exact hx)⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · rw [put_same, List.length_append]; rfl
    · intro j hj
      rw [p6 _ (by omega)]
      by_cases q : j = l.length
      · subst q; rw [show ξ6 (L.touched + l.length) = s from put_same _ _ _]; simp
      · have hj' : j < l.length := by simp only [List.length_append, List.length_cons, List.length_nil] at hj; omega
        rw [k6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hl j hj', List.getElem_append_left hj']
    · intro s' hs'
      rw [p6 _ (by omega), show ξ6 (L.seen + s') = ξ5 (L.seen + s') from put_ne _ _ (by omega)]
      by_cases q : s' = s
      · subst q; rw [show ξ5 (L.seen + s) = i + 1 from put_same _ _ _]; simp
      · rw [k5 _ (by omega) (by omega) (by omega) (by omega) (by omega), mk s' hs']; simp [q]
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact lt x hx
      · rw [List.mem_singleton.1 hx]; exact hs
    · intro s' hs' hn'
      have q : s' ≠ s := fun e => hn' (by rw [e]; simp)
      rw [off s' q]; exact un s' hs' fun hm => hn' (List.mem_append_left _ hm)
    · have hj' : ¬ (j = 666 ∨ j = 671 ∨ j = 705 ∨ j = 706 ∨ L.rt ≤ j) := hj
      rw [p6 _ (by omega), k6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  · -- one touched before
    have old : ξ (L.seen + s) = i + 1 := by
      have hz : (X.ne (.m (.r (Fr 50))) (X.inc (R 53))).ev data ξ4 = 0 := hz
      rw [nv] at hz
      by_cases q : ξ (L.seen + s) = i + 1
      · exact q
      · rw [ite_eq_right q] at hz; cases hz
    have hm := (mk s hs).1 old
    refine h ξ4 ⟨sums _ fun j _ _ => rfl, fun s' hs' => ?_, l, nd, ?_, ?_, fun j hj => ?_, fun s' hs' => ?_, lt, fun s' hs' hn' => ?_⟩ fun j hj => ?_
    · rw [k4 _ (by omega) (by omega) (by omega) (by omega)]; exact rs.marks s' hs'
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · rw [k4 666 (by decide) (by decide) (by decide) (by omega)]; exact h10
    · rw [k4 _ (by omega) (by omega) (by omega) (by omega)]; exact hl j hj
    · rw [k4 _ (by omega) (by omega) (by omega) (by omega)]; exact mk s' hs'
    · rw [off s' fun e => hn' (e ▸ hm)]; exact un s' hs' hn'
    · have hj' : ¬ (j = 666 ∨ j = 671 ∨ j = 705 ∨ j = 706 ∨ L.rt ≤ j) := hj
      exact k4 _ (by omega) (by omega) (by omega) (by omega)
/-! ## One turn -/

/-- The unshifted amount check: the canonical amounts of the tags 1, 2, 3 and 5 below 64. -/
theorem plain_ev {t a : Nat} (ht : t ≤ 7) : ((if a < 64 then 1 else 0) &&& ((0b101110 >>> t) &&& 1) : Nat) = if a < 64 ∧ (t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5) then 1 else 0 := by
  have : ∀ t : Fin 8, ((0b101110 >>> t.val) &&& 1 : Nat) = if t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 5 then 1 else 0 := by decide
  rw [this ⟨t, by omega⟩]
  by_cases h : a < 64 <;> by_cases g : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5 <;> simp [h, g]

theorem or_ne {a b : Nat} : a ||| b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  constructor
  · intro h
    by_cases q : a = 0
    · right; rw [q, Nat.zero_or] at h; exact h
    · exact .inl q
  · intro h e
    have := Nat.or_eq_zero_iff.1 e
    omega

/-- What the canonicalization leaves: `live` in the flag and the amount. -/
def Canonized (t a : Nat) (ν : Mem) : Prop := match live t a with | some b => ν 677 ≠ 0 ∧ ν 670 = b | none => ν 677 = 0

theorem canon_wp {ξ : Mem} {Q : Mem → Prop} {t a : Nat} (hrank : fnReject < rank) (ht : t ≤ 7) (ha : a < 256) (h13 : ξ 669 = t) (h14 : ξ 670 = a) (h21 : ξ 677 = 1)
    (h : ∀ ν, Same (fun i => i = 670 ∨ i = 677) ξ ν → Canonized t a ν → (t = 0 → a = 0) → Q ν) :
    (S.unless' (.and (.lt (.r (Fr 14)) (.k 64)) (.and (.shr (.k 0b101110) (.r (Fr 13))) (.k 1))) (.block [
      .need (.or (.r (Fr 13)) (.isz (.r (Fr 14)))) errVk,
      S.when' (.or (.eq (.r (Fr 13)) (.k 1)) (.eq (.r (Fr 13)) (.k 2))) (S.when' (.gt (.r (Fr 14)) (.k 63)) (.set (Fr 21) (.k 0))),
      S.when' (.eq (.r (Fr 13)) (.k 3)) (S.when' (.gt (.r (Fr 14)) (.k 63)) (.set (Fr 14) (.k 63))),
      S.when' (.eq (.r (Fr 13)) (.k 4)) (.set (Fr 14) (.and (.r (Fr 14)) (.k 31))),
      S.when' (.eq (.r (Fr 13)) (.k 5)) (.set (Fr 14) (.and (.r (Fr 14)) (.k 63))),
      S.when' (.gt (.r (Fr 13)) (.k 5)) (S.when' (.gt (.r (Fr 14)) (.k 31)) (.set (Fr 21) (.k 0)))])).wp data Γ rank Q ξ := by
  have o : ∀ i, i < 1000 → i < 2 ^ 64 := fun i h => Nat.lt_trans h (by decide)
  have o13 := o 669 (by decide); have o14 := o 670 (by decide)
  have m31 : ∀ x : Nat, x &&& 31 = x % 32 := fun x => Nat.and_two_pow_sub_one_eq_mod x 5
  have m63 : ∀ x : Nat, x &&& 63 = x % 64 := fun x => Nat.and_two_pow_sub_one_eq_mod x 6
  have pv : (X.and (.lt (.r (Fr 14)) (.k 64)) (.and (.shr (.k 0b101110) (.r (Fr 13))) (.k 1))).ev data ξ = if a < 64 ∧ (t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5) then 1 else 0 := by
    show (X.lt _ _).ev data ξ &&& ((0b101110 % 2 ^ 256) >>> ξ 669 &&& (1 % 2 ^ 256)) = _
    rw [lt_ev (show (X.r (Fr 14)).ev data ξ = a from h14) (show (X.k 64).ev data ξ = 64 from rfl), h13]; exact plain_ev ht
  -- a conditional on the tag, and one on the amount
  have on : ∀ {ν : Mem} {c : X} {p : Prop} [Decidable p] {b : S} {Q : Mem → Prop}, c.ok data ν → c.ev data ν = (if p then 1 else 0) → (p → b.wp data Γ rank Q ν) → (¬ p → Q ν) →
      (S.when' c b).wp data Γ rank Q ν := fun ok e f g => ⟨ok, fun h => f (ite01.1 (e ▸ h)), fun h => g (ite00.1 (e ▸ h))⟩
  have tq : ∀ {ν : Mem} (c : Nat), c < 8 → ν 669 = t → (X.eq (.r (Fr 13)) (.k c)).ev data ν = if t = c then 1 else 0 := fun {ν} c hc e =>
    eq_ev (show (X.r (Fr 13)).ev data ν = t from e) (Nat.mod_eq_of_lt (Nat.lt_trans hc (by decide)))
  refine ⟨⟨⟨o14, trivial⟩, ⟨trivial, o13⟩, trivial⟩, fun hp => ?_, fun hp => ?_⟩
  · have hc := ite01.1 (pv ▸ hp)
    refine h ξ (Same.refl _ _) ?_ (by omega)
    unfold Canonized live
    have hl : (if t = 1 ∨ t = 2 then if a < 64 then some a else none else if t = 3 then some (min a 63) else if t = 4 then some (a % 32) else if t = 5 then some (a % 64)
        else if t = 6 ∨ t = 7 then if a < 32 then some a else none else some 0) = some a := by
      obtain ⟨h1, h2⟩ := hc
      rcases h2 with rfl | rfl | rfl | rfl <;> simp [h1] <;> omega
    rw [hl]; exact ⟨by rw [h21]; decide, h14⟩
  · have hc := ite00.1 (pv ▸ hp)
    refine ⟨hrank, by decide, ⟨o13, o14⟩, fun hn => ?_⟩
    have idz : t = 0 → a = 0 := fun e => by
      have hn : ξ 669 ||| (X.isz (.r (Fr 14))).ev data ξ ≠ 0 := hn
      rw [isz_ev (show (X.r (Fr 14)).ev data ξ = a from h14), h13, e, Nat.zero_or] at hn
      exact ite01.1 hn
    have gt14 : ∀ {ν : Mem} {b : Nat} (c : Nat), c < 64 → ν 670 = b → (X.gt (.r (Fr 14)) (.k c)).ev data ν = if c < b then 1 else 0 := fun {ν} {b} c hc e =>
      gt_ev (show (X.r (Fr 14)).ev data ν = b from e) (Nat.mod_eq_of_lt (Nat.lt_trans hc (by decide)))
    have done : ∀ ν, Same (fun i => i = 670 ∨ i = 677) ξ ν → Canonized t a ν → Q ν := fun ν a b => h ν a b idz
    have e12 : (X.or (.eq (.r (Fr 13)) (.k 1)) (.eq (.r (Fr 13)) (.k 2))).ev data ξ = if t = 1 ∨ t = 2 then 1 else 0 := by
      show (X.eq _ _).ev data ξ ||| (X.eq _ _).ev data ξ = _
      rw [tq 1 (by decide) h13, tq 2 (by decide) h13]; by_cases q1 : t = 1 <;> by_cases q2 : t = 2 <;> simp [q1, q2]
    have s14 : ∀ v, Same (fun i => i = 670 ∨ i = 677) ξ (put ξ 670 v) := fun v => (Same.refl _ _).put (.inl rfl)
    have s21 : ∀ v, Same (fun i => i = 670 ∨ i = 677) ξ (put ξ 677 v) := fun v => (Same.refl _ _).put (.inr rfl)
    -- after the tag's own step nothing else applies
    have rest3 : ∀ ν, ν 669 = t → t ≤ 2 → Q ν → (S.block [S.when' (.eq (.r (Fr 13)) (.k 3)) (S.when' (.gt (.r (Fr 14)) (.k 63)) (.set (Fr 14) (.k 63))),
        S.when' (.eq (.r (Fr 13)) (.k 4)) (.set (Fr 14) (.and (.r (Fr 14)) (.k 31))), S.when' (.eq (.r (Fr 13)) (.k 5)) (.set (Fr 14) (.and (.r (Fr 14)) (.k 63))),
        S.when' (.gt (.r (Fr 13)) (.k 5)) (S.when' (.gt (.r (Fr 14)) (.k 31)) (.set (Fr 21) (.k 0)))]).wp data Γ rank Q ν := fun ν e h2 q =>
      on ⟨o13, trivial⟩ (tq 3 (by decide) e) (fun x => by omega) fun _ => on ⟨o13, trivial⟩ (tq 4 (by decide) e) (fun x => by omega) fun _ =>
        on ⟨o13, trivial⟩ (tq 5 (by decide) e) (fun x => by omega) fun _ => on ⟨o13, trivial⟩ (gt_ev (show (X.r (Fr 13)).ev data ν = t from e) rfl) (fun (x : 5 < t) => by omega) fun _ => q
    have rest4 : ∀ ν, ν 669 = t → t ≤ 3 → Q ν → (S.block [
        S.when' (.eq (.r (Fr 13)) (.k 4)) (.set (Fr 14) (.and (.r (Fr 14)) (.k 31))), S.when' (.eq (.r (Fr 13)) (.k 5)) (.set (Fr 14) (.and (.r (Fr 14)) (.k 63))),
        S.when' (.gt (.r (Fr 13)) (.k 5)) (S.when' (.gt (.r (Fr 14)) (.k 31)) (.set (Fr 21) (.k 0)))]).wp data Γ rank Q ν := fun ν e h2 q =>
      on ⟨o13, trivial⟩ (tq 4 (by decide) e) (fun x => by omega) fun _ =>
        on ⟨o13, trivial⟩ (tq 5 (by decide) e) (fun x => by omega) fun _ => on ⟨o13, trivial⟩ (gt_ev (show (X.r (Fr 13)).ev data ν = t from e) rfl) (fun (x : 5 < t) => by omega) fun _ => q
    refine on ⟨⟨o13, trivial⟩, o13, trivial⟩ e12 (fun t12 => ?_) fun n12 => ?_
    · refine on ⟨o14, trivial⟩ (gt14 63 (by decide) h14) (fun big => ?_) fun small => ?_
      · refine ⟨by decide, trivial, rest3 _ ((put_ne _ _ (by decide)).trans h13) (by omega) (done _ (s21 _) ?_)⟩
        unfold Canonized live; rw [ite_eq_left t12, ite_eq_right (by omega)]; exact put_same _ _ _
      · refine rest3 _ h13 (by omega) (done _ (Same.refl _ _) ?_)
        unfold Canonized live; rw [ite_eq_left t12, ite_eq_left (by omega)]; exact ⟨by rw [h21]; decide, h14⟩
    · refine on ⟨o13, trivial⟩ (tq 3 (by decide) h13) (fun t3 => ?_) fun n3 => ?_
      · refine on ⟨o14, trivial⟩ (gt14 63 (by decide) h14) (fun big => ?_) fun small => ?_
        · refine ⟨by decide, trivial, rest4 _ ((put_ne _ _ (by decide)).trans h13) (by omega) (done _ (s14 _) ?_)⟩
          unfold Canonized live; rw [ite_eq_right n12, ite_eq_left t3]
          exact ⟨by rw [put_ne _ _ (by decide), h21]; decide, by rw [put_same]; show 63 % 2 ^ 256 = _; omega⟩
        · refine rest4 _ h13 (by omega) (done _ (Same.refl _ _) ?_)
          unfold Canonized live; rw [ite_eq_right n12, ite_eq_left t3]
          exact ⟨by rw [h21]; decide, by rw [h14]; omega⟩
      · refine on ⟨o13, trivial⟩ (tq 4 (by decide) h13) (fun t4 => ?_) fun n4 => ?_
        · refine ⟨by decide, ⟨o14, trivial⟩, ?_⟩
          have e : put ξ (Fr 14) ((X.and (.r (Fr 14)) (.k 31)).ev data ξ) 669 = t := (put_ne _ _ (by decide)).trans h13
          refine on ⟨o13, trivial⟩ (tq 5 (by decide) e) (fun x => by omega) fun _ => on ⟨o13, trivial⟩ (gt_ev (show (X.r (Fr 13)).ev data _ = t from e) rfl) (fun (x : 5 < t) => by omega) fun _ =>
            done _ (s14 _) ?_
          unfold Canonized live; rw [ite_eq_right n12, ite_eq_right n3, ite_eq_left t4]
          exact ⟨by rw [put_ne _ _ (by decide), h21]; decide, by rw [put_same]; show ξ 670 &&& (31 % 2 ^ 256) = _; rw [h14]; exact m31 a⟩
        · refine on ⟨o13, trivial⟩ (tq 5 (by decide) h13) (fun t5 => ?_) fun n5 => ?_
          · refine ⟨by decide, ⟨o14, trivial⟩, ?_⟩
            have e : put ξ (Fr 14) ((X.and (.r (Fr 14)) (.k 63)).ev data ξ) 669 = t := (put_ne _ _ (by decide)).trans h13
            refine on ⟨o13, trivial⟩ (gt_ev (show (X.r (Fr 13)).ev data _ = t from e) rfl) (fun (x : 5 < t) => by omega) fun _ => done _ (s14 _) ?_
            unfold Canonized live; rw [ite_eq_right n12, ite_eq_right n3, ite_eq_right n4, ite_eq_left t5]
            exact ⟨by rw [put_ne _ _ (by decide), h21]; decide, by rw [put_same]; show ξ 670 &&& (63 % 2 ^ 256) = _; rw [h14]; exact m63 a⟩
          · refine on ⟨o13, trivial⟩ (gt_ev (show (X.r (Fr 13)).ev data ξ = t from h13) rfl) (fun (t6 : 5 < t) => ?_) fun (n6 : ¬ 5 < t) => ?_
            · refine on ⟨o14, trivial⟩ (gt14 31 (by decide) h14) (fun big => ?_) fun small => ?_
              · refine ⟨by decide, trivial, done _ (s21 _) ?_⟩
                unfold Canonized live; rw [ite_eq_right n12, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_left (by omega), ite_eq_right (by omega)]; exact put_same _ _ _
              · refine done _ (Same.refl _ _) ?_
                unfold Canonized live; rw [ite_eq_right n12, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_left (by omega), ite_eq_left (by omega)]
                exact ⟨by rw [h21]; decide, h14⟩
            · refine done _ (Same.refl _ _) ?_
              unfold Canonized live; rw [ite_eq_right n12, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_right (by omega)]
              exact ⟨by rw [h21]; decide, by rw [h14]; exact idz (by omega)⟩

/-- **One term.** Its checks pass, and its word's weight is in the row's bucket for its shift. -/
theorem term_wp {L : Lay} {N M W O T i σ p : Nat} {eW : Nat → F} {ts : List Ent} {ξ : Mem} {Q : Mem → Prop} (hrank : fnReject < rank) (lay : L.Ok N W) (rg : Regs L N M W O T ξ)
    (tb : Arr ξ L.eW W eW) (hσ : σ < 3) (hi : i < 2 ^ 32) (len : ts.length < 2 ^ 33) (hp : p < 2 ^ 64) (h55 : ξ 183 = p) (h53 : ξ 181 = i) (h20 : ξ 676 = σ * 512) (rs : RowSums L eW i ts ξ)
    (h : ∀ ν, (entAt data i σ p).Ok W → RowSums L eW i (ts ++ [entAt data i σ p]) ν → ν 183 = p + 6 →
      Same (fun j => j = 183 ∨ j = 666 ∨ (668 ≤ j ∧ j ≤ 671) ∨ j = 677 ∨ j = 705 ∨ j = 706 ∨ L.rt ≤ j) ξ ν → Q ν) : termS.wp data Γ rank Q ξ := by
  have o : ∀ i, i < 1000 → i < 2 ^ 64 := fun i h => Nat.lt_trans h (by decide)
  have lay' := lay
  obtain ⟨⟨l1, l2⟩, l3, l4, l5, l6, l7, l8⟩ := lay'
  have o15 := o 671 (by decide); have o14 := o 670 (by decide); have o13 := o 669 (by decide)
  let s := wordAt' data p
  let e := entAt data i σ p
  have slt : s < 2 ^ 256 := wordAt_lt _ _
  refine ⟨by decide, o 183 (by decide), ?_⟩
  rw [show (X.cd (.r (R 55))).ev data ξ = s by show wordAt' data (ξ 183) = _; rw [h55]]
  let ξ1 := put ξ 671 s
  have g15 : ξ1 671 = s := put_same _ _ _
  refine ⟨hrank, by decide, ⟨⟨o15, trivial⟩, trivial⟩, fun _ => ⟨by decide, ⟨⟨o15, trivial⟩, ⟨o15, trivial⟩, trivial⟩, ?_⟩⟩
  have vw : (X.or (.shr (.r (Fr 15)) (.k 248)) (.and (.shr (.r (Fr 15)) (.k 232)) (.k 0xff00))).ev data ξ1 = e.word := by
    show (ξ1 671 >>> 248) ||| ((ξ1 671 >>> 232) &&& 0xff00) = _; rw [g15]; rfl
  rw [show put ξ (Fr 15) s = ξ1 from rfl, vw]
  let ξ2 := put ξ1 668 e.word
  have hW : ξ2 656 = W := by rw [show ξ2 656 = ξ1 656 from put_ne _ _ (by decide), show ξ1 656 = ξ 656 from put_ne _ _ (by decide)]; exact rg.words
  refine ⟨hrank, by decide, ⟨o 668 (by decide), o 656 (by decide)⟩, fun hw => ?_⟩
  have okw : e.word < W := ite01.1 (lt_ev (data := data) (show (X.r (Fr 12)).ev data ξ2 = e.word from put_same _ _ _) (show (X.r (Fr 0)).ev data ξ2 = W from hW) ▸ hw)
  have g2 : ξ2 671 = s := (put_ne _ _ (by decide)).trans g15
  refine ⟨by decide, ⟨⟨o15, trivial⟩, trivial⟩, ?_⟩
  let u := s >>> 208 &&& 0xffff
  have v14 : (X.and (.shr (.r (Fr 15)) (.k 208)) (.k 0xffff)).ev data ξ2 = u := by show ξ2 671 >>> 208 &&& 0xffff = _; rw [g2]
  rw [show put ξ1 (Fr 12) e.word = ξ2 from rfl, v14]
  let ξ3 := put ξ2 670 u
  have g3 : ξ3 670 = u := put_same _ _ _
  refine ⟨by decide, ⟨o14, trivial⟩, ?_⟩
  have v13 : (X.shr (.r (Fr 14)) (.k 8)).ev data ξ3 = e.tag := by show ξ3 670 >>> 8 = _; rw [g3]; rfl
  rw [show put ξ2 (Fr 14) u = ξ3 from rfl, v13]
  let ξ4 := put ξ3 669 e.tag
  refine ⟨by decide, ⟨o14, trivial⟩, ?_⟩
  have va : (X.and (.r (Fr 14)) (.k 0xff)).ev data ξ4 = e.arg := by show ξ4 670 &&& 0xff = _; rw [show ξ4 670 = ξ3 670 from put_ne _ _ (by decide), g3]; rfl
  rw [show put ξ3 (Fr 13) e.tag = ξ4 from rfl, va]
  let ξ5 := put ξ4 670 e.arg
  have g13 : ξ5 669 = e.tag := (put_ne _ _ (by decide)).trans (put_same _ _ _)
  refine ⟨hrank, by decide, ⟨o13, trivial⟩, fun ht => ⟨by decide, trivial, ?_⟩⟩
  have okt : e.tag ≤ 7 := ite01.1 (le_ev (data := data) (show (X.r (Fr 13)).ev data ξ5 = e.tag from g13) (show (X.k 7).ev data ξ5 = 7 from rfl) ▸ ht)
  let ξ6 := put ξ5 677 1
  have k6 : ∀ j, j ≠ 668 → j ≠ 669 → j ≠ 670 → j ≠ 671 → j ≠ 677 → ξ6 j = ξ j := fun j a b c d f =>
    (put_ne _ _ f).trans ((put_ne _ _ c).trans ((put_ne _ _ b).trans ((put_ne _ _ c).trans ((put_ne _ _ a).trans (put_ne _ _ d)))))
  have a256 : e.arg < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (show 0xff < 256 by decide)
  have g12 : ξ6 668 = e.word := (put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans (put_same _ _ _))))
  refine canon_wp (t := e.tag) (a := e.arg) hrank okt a256 ((put_ne _ _ (by decide)).trans g13) ((put_ne _ _ (by decide)).trans (put_same _ _ _)) (put_same _ _ _) fun ν1 s1 c1 hid => ?_
  have ok : e.Ok W := ⟨okw, okt, hid⟩
  have q1 : ∀ j, j ≠ 668 → j ≠ 669 → j ≠ 670 → j ≠ 671 → j ≠ 677 → ν1 j = ξ j := fun j a b c d f => by rw [s1 j (by omega)]; exact k6 j a b c d f
  have rs1 : RowSums L eW i ts ν1 := by
    obtain ⟨l, a, b, c, d, f, g, h⟩ := rs.list
    refine ⟨fun x hx => (q1 _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (rs.sums x hx), fun x hx => by rw [q1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact rs.marks x hx,
      l, a, b, (q1 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans c, fun j hj => (q1 _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (d j hj),
      fun x hx => by rw [q1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact f x hx, g, h⟩
  -- the cursor
  have step : ∀ ν : Mem, RowSums L eW i (ts ++ [e]) ν → Same (fun j => j = 666 ∨ (668 ≤ j ∧ j ≤ 671) ∨ j = 677 ∨ j = 705 ∨ j = 706 ∨ L.rt ≤ j) ξ ν →
      (S.set (R 55) (.add (.r (R 55)) (.k 6))).wp data Γ rank Q ν := fun ν r sm => by
    have v : (X.add (.r (R 55)) (.k 6)).ev data ν = p + 6 := by show (ν 183 + 6 % 2 ^ 256) % 2 ^ 256 = _; rw [sm 183 (by omega), h55]; omega
    refine ⟨by decide, ⟨o 183 (by decide), trivial⟩, ?_⟩
    rw [v]
    have k : ∀ j, j ≠ 183 → put ν (R 55) (p + 6) j = ν j := fun j hj => put_ne _ _ hj
    obtain ⟨l, a, b, c, d, f, g, h'⟩ := r.list
    refine h _ ok ⟨fun x hx => (k _ (by omega)).trans (r.sums x hx), fun x hx => by rw [k _ (by omega)]; exact r.marks x hx,
      l, a, b, (k _ (by decide)).trans c, fun j hj => (k _ (by omega)).trans (d j hj), fun x hx => by rw [k _ (by omega)]; exact f x hx, g, h'⟩ (put_same _ _ _) fun j hj => ?_
    have hj' : ¬ (j = 183 ∨ j = 666 ∨ (668 ≤ j ∧ j ≤ 671) ∨ j = 677 ∨ j = 705 ∨ j = 706 ∨ L.rt ≤ j) := hj
    rw [k _ (by omega)]; exact sm j (by omega)
  unfold Canonized at c1
  cases hl : live e.tag e.arg with
  | none =>
    rw [hl] at c1
    refine ⟨o 677 (by decide), fun hn => absurd c1 hn, fun _ => step ν1 ?_ fun j hj => q1 j (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    have ns : e.slot = none := by unfold Ent.slot; rw [hl]; rfl
    have same : ∀ x, rsum eW (ts ++ [e]) x = rsum eW ts x := fun x => by rw [rsum_snoc, ns, ite_eq_right (by simp), LawfulCommRing.add_zero]
    obtain ⟨l, a, b, c, d, f, g, h'⟩ := rs1.list
    exact ⟨fun x hx => by rw [same]; exact rs1.sums x hx, rs1.marks, l, a, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, c, d, f, g, fun x hx hn => by rw [same]; exact h' x hx hn⟩
  | some b =>
    rw [hl] at c1
    refine ⟨o 677 (by decide), fun _ => ?_, fun hz => absurd hz c1.1⟩
    refine add_wp (N := N) (M := M) (W := W) (O := O) (T := T) (σ := σ) (t := e.tag) (a := b) (w := e.word) (e := e) lay ?_ ?_ hσ (live_canon okt hl) okw hi len
      ((q1 181 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h53) ((s1 668 (by decide)).trans g12) ((s1 669 (by decide)).trans ((put_ne _ _ (by decide)).trans g13)) c1.2
      ((q1 676 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20) (by unfold Ent.slot; rw [hl]; rfl) rfl rs1 fun ν r sm => step ν r fun j hj => ?_
    · have k : ∀ j, (184 ≤ j ∧ j ≤ 191) ∨ j = 656 ∨ (663 ≤ j ∧ j ≤ 665) → ν1 j = ξ j := fun j hj => q1 j (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨(k 184 (by decide)).trans rg.rows, (k 185 (by decide)).trans rg.terms, (k 187 (by decide)).trans rg.offs, (k 188 (by decide)).trans rg.termsB, (k 189 (by decide)).trans rg.eI,
        (k 190 (by decide)).trans rg.eW, (k 191 (by decide)).trans rg.bk, (k 656 (by decide)).trans rg.words, (k 663 (by decide)).trans rg.rt, (k 664 (by decide)).trans rg.seen, (k 665 (by decide)).trans rg.touched⟩
    · exact fun x hx => (q1 _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (tb x hx)
    · rw [sm j (by omega)]; exact q1 j (by omega) (by omega) (by omega) (by omega) (by omega)
end

#assert_std_axioms add_wp canon_wp term_wp

end Dreggference.Evm.KeccakSlab.Run
