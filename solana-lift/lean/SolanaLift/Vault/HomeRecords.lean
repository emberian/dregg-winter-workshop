-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.HomeReads

/-!
# What an account's way home writes

The parts of `HomeRuns` that write more than the heap: `place_ok`, the bit of the account's place; `port_ok`, what left an instance; `draw_ok`, the lamports. Of the first two a record is at the address of
its seeds, and it is this program's, or nobody's until now (`Recorded`).
-/

namespace SolanaLift.Vault.Crossing
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit PanZk.Zkvm.SolanaSquared.Book Life

set_option autoImplicit false

theorem _root_.SolanaLift.Vault.SameOf.sub {K K' : List Nat} {A : Nat → Nat} {who who' : Nat → Nat} (h : SameOf K A who) (sub : ∀ i ∈ K', i ∈ K) (cl : ∀ i ∈ K', who i = who' i ∧ who' i ∈ K') : SameOf K' A who' :=
  ⟨fun i hi => by
    obtain ⟨-, f2, f3⟩ := h.first i (sub i hi)
    obtain ⟨e, m⟩ := cl i hi
    exact ⟨m, by rw [← (cl _ m).1, ← e]; exact f2, by rw [← e]; exact f3⟩,
   fun i hi j hj ei ej => h.apart i (sub i hi) j (sub j hj) ((cl i hi).1.trans ei) ((cl j hj).1.trans ej)⟩

section
variable {S : Runtime} {g m m' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat} {ε : Env} {U : List Nat}

/-- What a part writes that makes or changes the record at `a`, paid for by who is at `b`. -/
def recW (a b : Nat) : List (Nat × Nat) := [(heap, 32768), (a + 40, 10288), (b + aLamports, 8)]

/-- The record at `a` is at the address of those seeds; and it is this program's, or was nobody's. -/
def Recorded (S : Runtime) (m : GuestMem) (name : String) (vault prog a : Nat) (v : UInt64) : Prop :=
  Derived S (dgOf m (.ofNat prog)) [tagB name, dgB (dgOf m (.ofNat (vault + aKey))), leB 4 v] (dgOf m (.ofNat (a + aKey))) ∧ (OwnedAt m a prog ∨ ∀ j, j < 4 → wd m (a + (aOwner + 8 * j)) = some 0)

theorem onlyAt_ok {s : Sym} (H : Holds ε U s m) {r a b : Nat} (hr : ε.base r = a) (h1 : ε.base 1 = b) (h : onlyAt r s.cells = true) : Keeps (recW a b) ε.g0 m := by
  refine H.frame.widen fun w hw => ?_
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.1 hw
  have ok := List.all_eq_true.mp h cell hc
  have hb : ε.base 0 = heap := H.lay.heap
  rcases Bool.or_eq_true_iff.1 ok with ok | ok
  · refine ⟨(heap, 32768), by simp [recW], ?_⟩
    cases cell <;> simp only [Cell.inHeap, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    all_goals first
      | (obtain ⟨rfl, z⟩ := ok; simp only [Cell.range, hb]; omega)
      | cases ok
  · cases cell with
    | tail => cases ok
    | word | gone =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      rcases ok with ⟨rfl, z⟩ | ⟨rfl, z⟩
      · refine ⟨(a + 40, 10288), by simp [recW], ?_⟩; simp only [Cell.range, hr]; omega
      · refine ⟨(b + aLamports, 8), by simp [recW], ?_⟩; simp only [Cell.range, h1]; omega

/-- The address of seeds of the heap. -/
theorem seeded_ok (T : Tidy' S) {s : Sym} (H : Holds ε U s m) (h0 : 0 ∈ U) (R : Roomy 32768 ε.g0) (eb : ε.base = baseOf A D l) {name : String} {p : Nat} {pv : V} (h : seeded s.cells name p 4 = true) (hv : says [(p, pv)] s.cells = true) {u : GuestMem}
    (call : S sysFindPda [.ofNat slices, .ofNat 3, .ofNat (D + l), .ofNat pdaAt, .ofNat bumpAt] m = some (0, u)) :
    Derived S (dgOf m (.ofNat (D + l))) [tagB name, dgB (dgOf m (.ofNat (A 1 + aKey))), leB 4 (pv.val ε)] (dgOf u (.ofNat pdaAt)) := by
  have w := says_ok H h0 R h
  have b2 : (V.ptr 2 aKey).val ε = .ofNat (A 1 + aKey) := by show UInt64.ofNat (ε.base 2 + aKey) = _; rw [eb]; exact congrArg (fun x => UInt64.ofNat (x + aKey)) (base_acct (i := 1) (by decide))
  have a := derived_at (S := S) (g := m) (m := u) H.flat (k1 := A 1 + aKey) (k2 := p) (pr := D + l) (n2 := 4) (name := name) (w (slices, .lit (.ofNat (nameAt 0))) (by simp)) (w (slices + 8, .lit 8) (by simp))
    ((w (slices + 16, .ptr 2 aKey) (by simp)).trans (congrArg some b2)) (w (slices + 24, .lit 32) (by simp)) (w (slices + 32, .lit (.ofNat p)) (by simp)) (w (slices + 40, .lit (.ofNat 4)) (by simp))
    (w (nameAt 0, .lit (word name)) (by simp)) call
  rwa [show (4 : UInt64).toNat = 4 from rfl, bytes_four H.flat (says_ok H h0 R hv (p, pv) (by simp))] at a

/-- Either way a record is what `Recorded` says. -/
theorem recorded_ok (T : Tidy' S) {o : Trail} {r k : Nat} (h0 : 0 ∈ U) (R : Roomy 32768 ε.g0) (eb : ε.base = baseOf A D l) (hk : ε.base r = A k) (H : Holds ε U o.at_.sym m') (hA : input ≤ A 1 ∧ A 1 + 10328 ≤ D ∧ D + l < 2 ^ 40) (hB : input ≤ A k ∧ A k + 10328 ≤ D)
    (rd : ∀ p, input ≤ p → p + 8 ≤ D + l + 32 → ∃ x, wd ε.g0 p = some x)
    (log : ∀ x ∈ o.at_.log, x.holds S ε U) (ev : ∀ e ∈ o.evs, e.holds S ε U) {name : String} {p len : Nat} {pv : V} (h : madeSays r name p 4 len pv o = true ∨ thereSays_ r name p 4 pv o = true) :
    Recorded S ε.g0 name (A 1) (D + l) (A k) (pv.val ε) := by
  have i0 : input = 17179869184 := rfl
  have ck : aKey = 8 := rfl
  have co : aOwner = 40 := rfl
  have bp : ε.base rProg = D + l := by rw [eb]; rfl
  have F := H.flat0
  have back : ∀ {q : GuestMem} {name : String} {v : UInt64} {x : Dg}, Keeps [(heap, 32768)] ε.g0 q → Derived S (dgOf q (.ofNat (D + l))) [tagB name, dgB (dgOf q (.ofNat (A 1 + aKey))), leB 4 v] x →
      Derived S (dgOf ε.g0 (.ofNat (D + l))) [tagB name, dgB (dgOf ε.g0 (.ofNat (A 1 + aKey))), leB 4 v] x := fun K h => by
    rwa [K.dg (a := .ofNat (D + l)) (by rw [lit_toNat (by omega)]; exact heap_far (by omega)) (by rw [lit_toNat (by omega)]; omega),
      K.dg (a := .ofNat (A 1 + aKey)) (by rw [lit_toNat (by omega)]; exact heap_far (by omega)) (by rw [lit_toNat (by omega)]; omega)] at h
  have key : ∀ {u : GuestMem}, (∀ j, j < 4 → ∃ x, wd ε.g0 (A k + (aKey + 8 * j)) = some x ∧ wAt u (.ofNat (pdaAt + 8 * j)) = x) → dgOf u (.ofNat pdaAt) = dgOf ε.g0 (.ofNat (A k + aKey)) := fun h =>
    Life.dg4_congr fun j hj => by
      obtain ⟨x, h1, h2⟩ := h j hj
      rw [ofNat_add, ofNat_add, Nat.add_assoc, wAt_load F h1]; exact h2
  rcases h with h | h
  · -- It is made.
    obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h
    obtain ⟨gc, mc, Hc, did, -⟩ := ev e he
    rw [a1] at did
    have did : Created S (ε.base 1) (ε.base r) (ε.base rProg) 3 len gc mc := did
    rw [hk, bp] at did
    have Kc := Hc.only_heap a2
    obtain ⟨u, call, addr⟩ := did.address
    have a := back Kc (seeded_ok T (s := ⟨e.cells, [], e.given⟩) Hc h0 R eb a3 a4 call)
    have Ku := T.tidy sysFindPda _ [(3, 32), (4, 1)] gc 0 u Hc.flat rfl call
    refine ⟨?_, .inr fun j hj => ?_⟩
    · rwa [key fun j hj => ?_] at a
      obtain ⟨x, b1, b2⟩ := addr j hj
      rw [Kc.wd F (by omega) (heap_far (by omega))] at b1
      exact ⟨x, b1, wAt_load Ku.flat b2⟩
    · rw [← Kc.wd F (by omega) (heap_far (by omega))]; exact did.nobody j hj
  · -- It is there.
    unfold thereSays_ at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨fo, h⟩ := h
    obtain ⟨cl, hc, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range 4), List.mem_range] at h
    obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := h
    obtain ⟨gc, mc, Hc, call, gave⟩ := log cl hc
    rw [c1, c2] at call
    have Kc := Hc.only_heap c3
    have call : S sysFindPda [.ofNat slices, .ofNat 3, .ofNat (D + l), .ofNat pdaAt, .ofNat bumpAt] gc = some (0, mc) := by
      rw [← call]; simp only [List.map_cons, List.map_nil, V.val, Env.at_, bp]; rfl
    have a := back Kc (seeded_ok T (s := ⟨cl.cells, [], cl.given⟩) Hc h0 R eb c5 c6 call)
    have Km := T.tidy sysFindPda _ [(3, 32), (4, 1)] gc 0 mc Hc.flat rfl call
    have old : ∀ {o : Nat} {x : UInt64}, wd ε.g0 (A k + o) = some x → (V.old .b8 r o).val ε = x := fun h => by
      show (ε.g0.load _ (.ofNat (ε.base r + _))).getD 0 = _; rw [hk, show ε.g0.load .b8 (.ofNat (A k + _)) = _ from h]; rfl
    refine ⟨?_, .inl fun j hj => ?_⟩
    · rwa [key fun j hj => ?_] at a
      obtain ⟨x, hx⟩ := rd (A k + (aKey + 8 * j)) (by omega) (by omega)
      refine ⟨x, hx, ?_⟩
      have f := H.fact (c7 j hj)
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
      rw [old hx] at f
      have cp : pdaAt = 12884902904 := rfl
      have ch : heap = 12884901888 := rfl
      obtain ⟨y, hy⟩ := ((R.keeps Kc).keeps Km).word Km.flat (p := pdaAt + 8 * j) (by omega) (by omega)
      have z := gave j 0 (pdaAt - heap + 8 * j) (by rw [c4, List.getElem?_map, List.getElem?_range hj]; rfl)
      rw [wAt_load Km.flat hy, f]
      show y = ε.gave (cl.given + j)
      rw [z, show ε.at_ 0 (pdaAt - heap + 8 * j) = .ofNat (pdaAt + 8 * j) by show UInt64.ofNat (ε.base 0 + _) = _; rw [Hc.lay.heap]; exact congrArg _ (by omega), show mc.load .b8 _ = _ from hy]; rfl
    · obtain ⟨x, hx⟩ := rd (A k + (aOwner + 8 * j)) (by omega) (by omega)
      obtain ⟨y, hy⟩ := rd (D + l + 8 * j) (by omega) (by omega)
      have f := H.fact fo
      simp only [Fact.holds, evalJcc64] at f
      have oldp : ∀ {o : Nat} {x : UInt64}, wd ε.g0 (D + l + o) = some x → (V.old .b8 rProg o).val ε = x := fun h => by
        show (ε.g0.load _ (.ofNat (ε.base rProg + _))).getD 0 = _; rw [bp, show ε.g0.load .b8 (.ofNat (D + l + _)) = _ from h]; rfl
      have f := Life.zero_or (a := (V.old .b8 r (aOwner + 8 * 0)).val ε) (b := (V.old .b8 r (aOwner + 8 * 1)).val ε) (c := (V.old .b8 r (aOwner + 8 * 2)).val ε) (d := (V.old .b8 r (aOwner + 8 * 3)).val ε)
        (x := (V.old .b8 rProg (8 * 0)).val ε) (y := (V.old .b8 rProg (8 * 1)).val ε) (z := (V.old .b8 rProg (8 * 2)).val ε) (w := (V.old .b8 rProg (8 * 3)).val ε) (by simpa [V.val, Bop.val] using f)
      have f : (V.old .b8 r (aOwner + 8 * j)).val ε = (V.old .b8 rProg (8 * j)).val ε := by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · exact f.1
        · exact f.2.1
        · exact f.2.2.1
        · exact f.2.2.2
      rw [old hx, oldp hy] at f
      exact ⟨x, hx, by rw [f]; exact hy⟩

/-- What a part that writes a record begins with and leaves: the notes, the words that are counted, and the instruction's tag. -/
structure Noted (who : Nat → Nat) (g m m' : GuestMem) (A : Nat → Nat) (D l : Nat) (ps : List Nat) : Prop where
  notes : ∀ x ∈ noteWs who, wd m' x.1 = some (x.2.val ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩)
  words : ∀ p ∈ ps, wd m' p = wd m p
  tag : TagSame m m'

theorem begin_of (h : ∀ x ∈ noteWs who, wd m x.1 = some (x.2.val ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩)) :
    ∀ x ∈ noteWs who, heap ≤ x.1 ∧ x.2.before 0 = true ∧ wd m x.1 = some (x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩) := fun x hx =>
  ⟨(note_low x hx).1, (note_low x hx).2, (h x hx).trans (congrArg some (note_val (ε := ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩) (ε' := ⟨baseOf A D l, extOf L, fun _ => 0, m⟩) rfl x hx))⟩

/-- **The account's place was not paid**: its bit in the record of the places around it was not set, or there was no such record. -/
theorem place_ok (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (W : Walked g c A L D l) (c7 : 7 ≤ c) (Fm : Flat m) (R : Roomy 32768 m) (hw : who = id ∨ who = keyToo) (q : SameOf Ks0 A id)
    (len : ∀ i ∈ Ks0, aData + ((wd m (A i + aLen)).getD 0).toNat ≤ extOf L (i + 1)) (rd : ∀ p, input ≤ p → p + 8 ≤ D + l + 32 → ∃ x, wd m p = some x)
    (N : ∀ x ∈ noteWs who, wd m x.1 = some (x.2.val ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩)) {pl : UInt64} (hp : wd m zPlaceOut = some pl) (r : Runs S statements [leavePlace] m m') :
    Keeps (recW (A 2) (A 0)) m m' ∧ Noted who g m m' A D l (counted_ ++ tableAt) ∧ Recorded S m "SSQESCAP" (A 1) (D + l) (A 2) (.ofNat (pl.toNat / 2048)) ∧
      (OwnedAt m (A 2) (D + l) → bitOf m (A 2 + (aData + 8)) (pl.toNat % 2048) = false ∨ ∀ j, j < 4 → wd m (A 2 + (aOwner + 8 * j)) = some 0) := by
  have lt : ∀ i ∈ Ks0, i < c := fun i hi => by have : ∀ i ∈ Ks0, i < 3 := by decide
                                               have := this i hi; omega
  obtain ⟨o, ε, k, eb, -, e0, H, log, ev⟩ := part_ok T Y F W Fm lt q len (begin_of N)
    (show partRuns (regionsOf Ks0 id) [placeJ] (noteWs who) [leavePlace] (placeSays who) = true by rcases hw with rfl | rfl; exact place_runs.1; exact place_runs.2) r
  have m0 : 0 ∈ regionsOf Ks0 id := by decide
  have hb : ε.base 0 = heap := H.lay.heap
  have R' : Roomy 32768 ε.g0 := by rw [e0]; exact R
  have b3 : ε.base 3 = A 2 := by rw [eb]; exact base_acct (i := 2) (by decide)
  have b1 : ε.base 1 = A 0 := by rw [eb]; exact base_acct (i := 0) (by decide)
  have i1 := acct_in W (i := 1) (by omega); have i2 := acct_in W (i := 2) (by omega)
  have i0 : input = 17179869184 := rfl
  unfold placeSays at k
  simp only [Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := k
  have K := onlyAt_ok H b3 b1 k1
  have pz : (V.bin .rsh (heapV zPlaceOut) (.lit 11)).val ε = .ofNat (pl.toNat / 2048) := by
    show (heapV zPlaceOut).val ε >>> ((11 : UInt64) &&& 63) = _
    rw [heapV_val hb (by decide), e0, hp, Option.getD_some]
    apply UInt64.toNat_inj.mp
    have := pl.toNat_lt
    rw [UInt64.toNat_shiftRight, show ((11 : UInt64) &&& 63).toNat % 64 = 11 from by decide, lit_toNat (by omega), Nat.shiftRight_eq_div_pow]
  have rec_ := recorded_ok T (k := 2) m0 R' eb b3 H ⟨i1.1, i1.2.1, i1.2.2⟩ ⟨i2.1, i2.2.1⟩ (by rw [e0]; exact rd) log ev (name := "SSQESCAP") (p := zPlace) (len := 264) (pv := .bin .rsh (heapV zPlaceOut) (.lit 11))
    ((Bool.or_eq_true_iff.1 k5).imp id fun h => (Bool.and_eq_true_iff.1 h).1)
  rw [e0, pz] at rec_
  rw [e0] at K
  refine ⟨K, ⟨fun x hx => by rw [says_ok H m0 R' k2 x hx, note_val (ε' := ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩) eb x hx], fun p hp => by rw [← e0]; exact still_ok H m0 R' k3 p hp, tag_run H m0 e0 k4⟩, rec_, fun _ => ?_⟩
  rcases Bool.or_eq_true_iff.1 k5 with h | h
  · -- It is made: nobody had it.
    obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨a1, a2⟩, -⟩, -⟩ := h
    obtain ⟨gc, mc, Hc, did, -⟩ := ev e he
    rw [a1] at did
    have did : Created S (ε.base 1) (ε.base 3) (ε.base rProg) 3 264 gc mc := did
    rw [b3] at did
    have Kc := Hc.only_heap a2
    rw [e0] at Kc
    exact .inr fun j hj => by rw [← Kc.wd Fm (by simp only [aOwner]; omega) (heap_far (by omega))]; exact did.nobody j hj
  · obtain ⟨e, he, h⟩ := List.any_eq_true.1 (Bool.and_eq_true_iff.1 h).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨a1, a2⟩, a3⟩ := h
    obtain ⟨gc, mc, Hc, did, -⟩ := ev e he
    rw [a1] at did
    obtain ⟨n, d, did⟩ := did
    have Kc := Hc.only_heap a2
    rw [e0] at Kc
    have w := says_ok (s := ⟨e.cells, [], e.given⟩) Hc m0 R' a3
    have zv : (at_ zPlaceOut).val gc = some pl := by
      rw [at_val, w (zPlaceOut, heapV zPlaceOut) (by simp), heapV_val hb (by decide), e0, hp]; rfl
    have rv : (at_ xRecord).val gc = some (.ofNat (A 2)) := by
      rw [at_val, w (xRecord, .ptr 3 0) (by simp)]; show some (UInt64.ofNat (ε.base 3 + 0)) = _; rw [b3]; rfl
    obtain ⟨u, e1, e2⟩ := Res.bind_ok did
    have e1 : (must 352 (Kit.eq (.bin .and (.bin .rsh (w1 (at_ xRecord + .bin .rsh (.bin .and (at_ zPlaceOut) 0x7ff) 3) (aData + 8)) (.bin .and (.bin .and (at_ zPlaceOut) 0x7ff) 7)) 1) 0)).eval S statements (n + 1) d gc = .ok u := e1
    have eu := (must_ok e1).2
    rw [eu] at e1 e2
    have pm : (pl &&& 0x7ff).toNat = pl.toNat % 2048 := by rw [UInt64.toNat_and, show (0x7ff : UInt64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    obtain ⟨-, b0, -⟩ := set_ok (a := A 2) (j := pl.toNat % 2048) (o := aData + 8) (v := pl &&& 0x7ff &&& 7) Hc.flat (by simp only [aData]; omega) (by decide)
      (by
        show ((at_ xRecord).val gc).bind (fun x => ((((at_ zPlaceOut).val gc).bind fun a => some (a &&& 0x7ff)).bind fun a => some (a >>> ((3 : UInt64) &&& 63))).map (x + ·)) = _
        rw [rv, zv]
        have : (pl &&& 0x7ff) >>> ((3 : UInt64) &&& 63) = .ofNat (pl.toNat % 2048 / 8) := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_shiftRight, show ((3 : UInt64) &&& 63).toNat % 64 = 3 from by decide, pm, lit_toNat (by omega), Nat.shiftRight_eq_div_pow]
        simp only [Option.bind_some, Option.map_some, this, ofNat_add])
      (by show (((at_ zPlaceOut).val gc).bind fun a => some (a &&& 0x7ff)).bind (fun a => some (a &&& 7)) = _; rw [zv]; rfl)
      (by rw [UInt64.toNat_and, pm, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]) e1 e2
    refine .inl ?_
    rw [← b0]; unfold bitOf
    have : ¬ In [(heap, 32768)] (UInt64.ofNat (A 2 + (aData + 8) + pl.toNat % 2048 / 8)).toNat := fun ⟨w, hw', p1, p2⟩ => by
      have h0 : heap = 12884901888 := rfl
      cases List.mem_singleton.1 hw'; rw [lit_toNat (by simp only [aData]; omega)] at p1 p2; dsimp only at p1 p2; omega
    rw [Kc.byte _ this]

/-- **What leaves an instance** is within what is held for it, together with all that left it before, as its record says. -/
theorem port_ok (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (W : Walked g c A L D l) {i : Nat} (hi : i = 0 ∨ i = 1) (c8 : 8 + i ≤ c) (Fm : Flat m) (R : Roomy 32768 m) (hw : who = id ∨ who = keyToo) (q : SameOf [0, 1, 7 + i] A id)
    (len : ∀ j ∈ [0, 1, 7 + i], aData + ((wd m (A j + aLen)).getD 0).toNat ≤ extOf L (j + 1)) (rd : ∀ p, input ≤ p → p + 8 ≤ D + l + 32 → ∃ x, wd m p = some x)
    (N : ∀ x ∈ noteWs who, wd m x.1 = some (x.2.val ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩)) (ht : wd m (table + 56 + 8 * i) = some (.ofNat (A (7 + i)))) {pl am held : UInt64} (hp : i = 0 → wd m zBelow = some pl)
    (hm : i = 0 → wd m (zBelow + 40) = some am) (hh : i = 0 → wd m (zBelow + 32) = some held) (r : Runs S statements [port i] m m') :
    Keeps (recW (A (7 + i)) (A 0)) m m' ∧ Noted who g m m' A D l (counted_ ++ (if i = 0 then [table + 64] else [])) ∧
      (i = 0 → Recorded S m "SSQWENT1" (A 1) (D + l) (A 7) pl ∧ am ≤ held ∧ ((∀ j, j < 4 → wd m (A 7 + (aOwner + 8 * j)) = some 0) ∨ ∃ x, wd m (A 7 + wPaid) = some x ∧ x.toNat + am.toNat ≤ held.toNat)) := by
  have lt : ∀ j ∈ [0, 1, 7 + i], j < c := fun j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  have run : partRuns (regionsOf [0, 1, 7 + i] id) [] (portWs who i) [port i] (portSays who i) = true := by
    rcases hw with rfl | rfl <;> rcases hi with rfl | rfl
    · exact port_runs_0.1
    · exact port_runs_1.1
    · exact port_runs_0.2
    · exact port_runs_1.2
  obtain ⟨o, ε, k, eb, -, e0, H, log, ev⟩ := part_ok T Y F W Fm lt q len (fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨Nat.le_trans (show heap ≤ table + 56 by decide) (Nat.le_add_right _ _), rfl, ht.trans (congrArg some ?_)⟩
      show _ = UInt64.ofNat (baseOf A D l (8 + i) + 0)
      rw [show 8 + i = 7 + i + 1 by omega, base_acct (by omega)]; rfl
    · exact begin_of N x hx) run r
  have m0 : 0 ∈ regionsOf [0, 1, 7 + i] id := List.mem_cons_self
  have hb : ε.base 0 = heap := H.lay.heap
  have R' : Roomy 32768 ε.g0 := by rw [e0]; exact R
  have b8 : ε.base (8 + i) = A (7 + i) := by rw [eb, show 8 + i = 7 + i + 1 by omega]; exact base_acct (by omega)
  have b1 : ε.base 1 = A 0 := by rw [eb]; exact base_acct (i := 0) (by decide)
  have i1 := acct_in W (i := 1) (by omega); have i7 := acct_in W (i := 7) (by omega)
  have i0 : input = 17179869184 := rfl
  unfold portSays at k
  simp only [Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := k
  have K := onlyAt_ok H b8 b1 k1
  rw [e0] at K
  refine ⟨K, ⟨fun x hx => by rw [says_ok H m0 R' k2 x hx, note_val (ε' := ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩) eb x hx], fun p hp => by rw [← e0]; exact still_ok H m0 R' k3 p hp, tag_run H m0 e0 k4⟩, fun ei => ?_⟩
  subst ei
  have hp := hp rfl; have hm := hm rfl; have hh := hh rfl
  have k5 : ([⟨.le, heapV (zBelow + 40), heapV (zBelow + 32), true⟩] ∈ o.at_.sym.facts) ∧ (madeSays 8 "SSQWENT1" zBelow 4 64 (heapV zBelow) o = true ∨ (thereSays_ 8 "SSQWENT1" zBelow 4 (heapV zBelow) o = true ∧ paidSays 8 o = true)) := by
    simpa only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using k5
  have vp : (heapV zBelow).val ε = pl := by rw [heapV_val hb (by decide), e0, hp]; rfl
  have vm : (heapV (zBelow + 40)).val ε = am := by rw [heapV_val hb (by decide), e0, hm]; rfl
  have vh : (heapV (zBelow + 32)).val ε = held := by rw [heapV_val hb (by decide), e0, hh]; rfl
  have rec_ := recorded_ok T (k := 7) m0 R' eb b8 H ⟨i1.1, i1.2.1, i1.2.2⟩ ⟨i7.1, i7.2.1⟩ (by rw [e0]; exact rd) log ev (name := "SSQWENT1") (p := zBelow) (len := 64) (pv := heapV zBelow) (k5.2.imp id (·.1))
  rw [e0, vp] at rec_
  have f0 := H.fact k5.1
  simp only [Fact.holds, evalJcc64, decide_eq_true_eq] at f0
  rw [vm, vh] at f0
  refine ⟨rec_, f0, ?_⟩
  rcases k5.2 with h | ⟨-, h⟩
  · obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨a1, a2⟩, -⟩, -⟩ := h
    obtain ⟨gc, mc, Hc, did, -⟩ := ev e he
    rw [a1] at did
    have did : Created S (ε.base 1) (ε.base 8) (ε.base rProg) 3 64 gc mc := did
    rw [show ε.base 8 = A 7 from b8] at did
    have Kc := Hc.only_heap a2
    rw [e0] at Kc
    exact .inl fun j hj => by rw [← Kc.wd Fm (by simp only [aOwner]; omega) (heap_far (by omega))]; exact did.nobody j hj
  · simp only [paidSays, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨x, hx⟩ := rd (A 7 + wPaid) (by omega) (by have : wPaid = 96 := rfl; omega)
    have vx : (V.old .b8 8 wPaid).val ε = x := by
      show (ε.g0.load _ (.ofNat (ε.base 8 + _))).getD 0 = _; rw [show ε.base 8 = A 7 from b8, e0, show m.load .b8 (.ofNat (A 7 + _)) = _ from hx]; rfl
    have f1 := H.fact h.1; have f2 := H.fact h.2
    simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at f1 f2
    have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
    have := am.toNat_lt; have := x.toNat_lt
    rw [vx, show (V.bin .sub most (heapV (zBelow + 40))).val ε = 0xffffffffffffffff - am by show _ - V.val ε _ = _; rw [vm]; rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at f2
    rw [show (V.bin .add (.old .b8 8 wPaid) (heapV (zBelow + 40))).val ε = x + am by show V.val ε _ + V.val ε _ = _; rw [vx, vm], vh, UInt64.toNat_add] at f1
    exact .inr ⟨x, hx, by omega⟩
end
end SolanaLift.Vault.Crossing
