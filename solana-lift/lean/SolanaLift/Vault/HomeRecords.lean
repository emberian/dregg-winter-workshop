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
variable {S : Runtime} {g m m' u : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat} {ε : Env} {U : List Nat}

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

/-- This program was found to own the account in place `r`: no word of the two is another. -/
def ownX (r : Nat) (o : Trail) : Bool :=
  let xr (j : Nat) : V := .bin .xor (.old .b8 r (aOwner + 8 * j)) (.old .b8 rProg (8 * j))
  ([⟨.ne, .bin .or (.bin .or (xr 0) (xr 1)) (.bin .or (xr 2) (xr 3)), .lit 0, false⟩] : List Fact) ∈ o.at_.sym.facts

theorem ownX_ok {o : Trail} (H : Holds ε U o.at_.sym m) {r a pr : Nat} (hr : ε.base r = a) (hp : ε.base rProg = pr) (h : ownX r o = true) {j : Nat} (hj : j < 4) {x y : UInt64} (hx : wd ε.g0 (a + (aOwner + 8 * j)) = some x)
    (hy : wd ε.g0 (pr + 8 * j) = some y) : x = y := by
  have f := H.fact (of_decide_eq_true h)
  simp only [Fact.holds, evalJcc64] at f
  have old : (V.old .b8 r (aOwner + 8 * j)).val ε = x := by show (ε.g0.load _ (.ofNat (ε.base r + _))).getD 0 = _; rw [hr, show ε.g0.load .b8 _ = _ from hx]; rfl
  have oldp : (V.old .b8 rProg (8 * j)).val ε = y := by show (ε.g0.load _ (.ofNat (ε.base rProg + _))).getD 0 = _; rw [hp, show ε.g0.load .b8 _ = _ from hy]; rfl
  have f := Life.zero_or (a := (V.old .b8 r (aOwner + 8 * 0)).val ε) (b := (V.old .b8 r (aOwner + 8 * 1)).val ε) (c := (V.old .b8 r (aOwner + 8 * 2)).val ε) (d := (V.old .b8 r (aOwner + 8 * 3)).val ε)
    (x := (V.old .b8 rProg (8 * 0)).val ε) (y := (V.old .b8 rProg (8 * 1)).val ε) (z := (V.old .b8 rProg (8 * 2)).val ε) (w := (V.old .b8 rProg (8 * 3)).val ε) (by simpa [V.val, Bop.val] using f)
  rw [← old, ← oldp]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · exact f.1
  · exact f.2.1
  · exact f.2.2.1
  · exact f.2.2.2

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
      exact ⟨x, hx, by rw [ownX_ok H hk bp (decide_eq_true fo) hj hx hy]; exact hy⟩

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

/-! ## What the record is afterwards -/

theorem must_runs {r : Nat} {t : Test} (h : t.val m = some true) : Runs S statements [must r t] m m := by
  refine ⟨1, 0, m, ?_, rfl⟩
  show (match t.val m with | none => Res.no | some true => .ok m | some false => (Stm.refuse r).evalWith S statements _ 0 m) = _
  rw [h]
theorem not_ne {a b : E} (h : (Kit.ne a b).val m = some false) : (Kit.eq a b).val m = some true := by
  simp only [Kit.ne, Kit.eq, Test.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, hx, y, hy, by simpa [evalJcc64] using h⟩

theorem word_zero (F : Flat m) {p : Nat} (hp : p < 2 ^ 63) (there : ∃ x, wd m p = some x) (z : ∀ i, i < 8 → (memOf m).byte (.ofNat (p + i)) = 0) : wd m p = some 0 := by
  obtain ⟨x, hx⟩ := there
  rw [hx]; refine congrArg some (UInt64.toNat_inj.mp ?_)
  rw [(load_some F hx).2, word_nat]
  have z' : ∀ i : Nat, i < 8 → (memOf m).byte (UInt64.ofNat p + .ofNat i) = 0 := fun i hi => by rw [ofNat_add]; exact z i hi
  have z0 : (memOf m).byte (UInt64.ofNat p) = 0 := z 0 (by decide)
  rw [z0, show (memOf m).byte (UInt64.ofNat p + 1) = 0 from z' 1 (by decide), show (memOf m).byte (UInt64.ofNat p + 2) = 0 from z' 2 (by decide), show (memOf m).byte (UInt64.ofNat p + 3) = 0 from z' 3 (by decide),
    show (memOf m).byte (UInt64.ofNat p + 4) = 0 from z' 4 (by decide), show (memOf m).byte (UInt64.ofNat p + 5) = 0 from z' 5 (by decide), show (memOf m).byte (UInt64.ofNat p + 6) = 0 from z' 6 (by decide),
    show (memOf m).byte (UInt64.ofNat p + 7) = 0 from z' 7 (by decide)]
  rfl

/-- Words of the heap that making an account leaves. -/
def farNew (p : Nat) : Bool := decide (heap + 32 ≤ p ∧ p + 8 ≤ heap + 304 ∨ heap + 1832 ≤ p ∧ p + 8 ≤ heap + 32768)
/-- What `ifOwned` runs before it says which way it goes. -/
def asksOwner (p : E) : List Stm := (ifOwned p .skip .skip).list.take 2
def newSays (r len x : Nat) (ps : List Nat) (o : Trail) : Bool := let cs := o.at_.sym.cells
  cs.all Cell.inHeap && says [(x, .ptr r 0)] cs && still_ ps cs && says [(cPayer, .ptr 1 0), (cTarget, .ptr r 0), (cSeeds, .lit 3), (cLen, .lit (.ofNat len)), (idAt, .ptr rProg 0)] cs
def oldSays (r x : Nat) (ps : List Nat) (o : Trail) : Bool := let cs := o.at_.sym.cells; cs.all Cell.inHeap && says [(x, .ptr r 0)] cs && still_ ps cs && ownX r o

/-- **A record that was found or made**: it was this program's and nothing but the heap is written, or it was nobody's and after its name there are zeros. The word `x`, which says where it is, and the words `ps` of the heap are what they were. -/
theorem own_or_new (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (W : Walked g c A L D l) (Fm : Flat m) (R : Roomy 32768 m) {Ks : List Nat} (lt : ∀ i ∈ Ks, i < c) (q : SameOf Ks A who)
    (ln : ∀ i ∈ Ks, aData + ((wd m (A i + aLen)).getD 0).toNat ≤ extOf L (i + 1)) (rd : ∀ p, input ≤ p → p + 8 ≤ D + l + 32 → ∃ x, wd m p = some x) {ws : List (Nat × V)}
    (hw : ∀ x ∈ ws, heap ≤ x.1 ∧ x.2.before 0 = true ∧ wd m x.1 = some (x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩)) {k x len : Nat} {ps : List Nat} (hps : (x :: ps).all farNew = true) (hk : k < c) (wx : wd m x = some (.ofNat (A k)))
    (m0 : 0 ∈ Ks) (w0 : who 0 = 0) (mk : k ∈ Ks) (wk : who k = k) (k0 : k ≠ 0) (big : 16 ≤ len ∧ len ≤ growth) {pre : List Stm} {a : Stm} {seeds : List (E × E)} {name : String}
    (e1 : partRuns (regionsOf Ks who) [] ws (pre ++ (asksOwner (at_ x) ++ ([.unless (Kit.ne (at_ zOne) 1) a] ++ [must 0 (Kit.ne (at_ zOne) 0)]))) (oldSays (k + 1) x ps) = true)
    (e2 : partRuns (regionsOf Ks who) [] ws (pre ++ (asksOwner (at_ x) ++ ([.unless (Kit.ne (at_ zOne) 1) a] ++ ([must 0 (Kit.eq (at_ zOne) 0)] ++ (create (at_ xLander) (at_ x) seeds (lit len)).list.take 5)))) (newSays (k + 1) len x ps) = true)
    (cr : createRuns 1 (k + 1) 3 (.lit (.ofNat len)) = true) (r : Runs S statements (pre ++ [ifOwned (at_ x) a (.all [create (at_ xLander) (at_ x) seeds (lit len), .st .b8 (at_ x) aData (.lit (word name))])]) m u) :
    (∀ p ∈ x :: ps, wd u p = wd m p) ∧ ((OwnedAt m (A k) (D + l) ∧ Keeps [(heap, 32768)] m u) ∨
      ((∀ j, j < 4 → wd m (A k + (aOwner + 8 * j)) = some 0) ∧ Keeps (recW (A k) (A 0)) m u ∧ ∀ i, 8 ≤ i → i < len → (memOf u).byte (.ofNat (A k + aData + i)) = 0)) := by
  have few := W.few
  have U0 : 0 ∈ regionsOf Ks who := mem_regionsOf.2 (.inl rfl)
  have U1 : 1 ∈ regionsOf Ks who := mem_regionsOf.2 (.inr (.inr (.inr ⟨0, m0, w0, rfl⟩)))
  have Uk : k + 1 ∈ regionsOf Ks who := mem_regionsOf.2 (.inr (.inr (.inr ⟨k, mk, wk, rfl⟩)))
  have Up : rProg ∈ regionsOf Ks who := mem_regionsOf.2 (.inr (.inr (.inl rfl)))
  have i0 := acct_in W (i := 0) (by omega); have ik := acct_in W hk
  have ap : A 0 + 10328 ≤ A k ∨ A k + 10328 ≤ A 0 := by
    have := q.apart k mk 0 m0 wk w0 k0
    have := W.walk.apart k 0 hk (by omega)
    simp only [span, aData, growth] at this; omega
  have ci : input = 17179869184 := rfl
  have ch : heap = 12884901888 := rfl
  have cl : aLamports = 72 := rfl
  have co : aOwner = 40 := rfl
  have cd : aData = 88 := rfl
  have ck : aKey = 8 := rfl
  have ce : aLen = 80 := rfl
  have cg : growth = 10240 := rfl
  obtain ⟨m1, r1, r2⟩ := Runs.cut r
  obtain ⟨m2, r3, r4⟩ := Runs.cut (a := asksOwner (at_ x)) (b := [.unless (Kit.ne (at_ zOne) 1) a, .unless (Kit.ne (at_ zOne) 0) (.all [create (at_ xLander) (at_ x) seeds (lit len), .st .b8 (at_ x) aData (.lit (word name))])]) r2.list
  obtain ⟨m3, r5, r6⟩ := Runs.cut (a := [.unless (Kit.ne (at_ zOne) 1) a]) r4
  obtain ⟨n, d, e⟩ := r6.single
  have hb : ∀ {ε : Env} {s : Sym} {v : GuestMem}, Holds ε (regionsOf Ks who) s v → ε.base 0 = heap := fun H => H.lay.heap
  have at_x : ∀ {ε : Env} {v : GuestMem}, ε.base = baseOf A D l → wd v x = some ((V.ptr (k + 1) 0).val ε) → (∀ p ∈ ps, wd v p = wd m p) → ∀ p ∈ x :: ps, wd v p = wd m p := fun {ε v} eb h st p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [h, wx]; show some (UInt64.ofNat (ε.base (k + 1) + 0)) = _; rw [eb, base_acct (by omega)]; rfl
    · exact st p hp
  rcases unless_ok e with ⟨t, e⟩ | ⟨t, e⟩
  · -- It was there.
    subst e
    obtain ⟨o, ε, k1, eb, -, e0, H, -, -⟩ := part_ok T Y F W Fm lt q ln hw e1 (r1.join (r3.join (r5.join (must_runs t))))
    simp only [oldSays, Bool.and_eq_true] at k1
    obtain ⟨⟨⟨k1, k4⟩, k2⟩, k3⟩ := k1
    have K := H.only_heap k1
    have st := still_ok H U0 (by rw [e0]; exact R) k2
    rw [e0] at K st
    have st := at_x eb (says_ok H U0 (by rw [e0]; exact R) k4 (x, .ptr (k + 1) 0) (by simp)) st
    refine ⟨st, .inl ⟨fun j hj => ?_, K⟩⟩
    obtain ⟨y, hy⟩ := rd (A k + (aOwner + 8 * j)) (by omega) (by omega)
    obtain ⟨z, hz⟩ := rd (D + l + 8 * j) (by omega) (by omega)
    have := ownX_ok H (r := k + 1) (a := A k) (pr := D + l) (by rw [eb]; exact base_acct (by omega)) (by rw [eb]; rfl) k3 hj (by rw [e0]; exact hy) (by rw [e0]; exact hz)
    exact ⟨y, hy, by rw [this]; exact hz⟩
  · -- It is made.
    obtain ⟨m4, r7, r8⟩ := Runs.cut (a := [create (at_ xLander) (at_ x) seeds (lit len)]) (b := [.st .b8 (at_ x) aData (.lit (word name))]) (Runs.one e).list
    obtain ⟨m5, r9, r10⟩ := Runs.cut (a := (create (at_ xLander) (at_ x) seeds (lit len)).list.take 5) (b := [.call 4]) r7.list
    obtain ⟨o, ε, k1, eb, ex, e0, H, -, -⟩ := part_ok T Y F W Fm lt q ln hw e2 (r1.join (r3.join (r5.join ((must_runs (not_ne t)).join r9))))
    simp only [newSays, Bool.and_eq_true] at k1
    obtain ⟨⟨⟨k1, k4⟩, k2⟩, k3⟩ := k1
    have K := H.only_heap k1
    have st := still_ok H U0 (by rw [e0]; exact R) k2
    have sy := says_ok H U0 (by rw [e0]; exact R) k3
    rw [e0] at K st
    have st := at_x eb (says_ok H U0 (by rw [e0]; exact R) k4 (x, .ptr (k + 1) 0) (by simp)) st
    have b1 : ε.base 1 = A 0 := by rw [eb]; exact base_acct (i := 0) (by decide)
    have bk : ε.base (k + 1) = A k := by rw [eb]; exact base_acct (by omega)
    have sw : ∀ {p : Nat} {y z : UInt64}, wd m5 p = some y → y = z → Says m5 .b8 p z := fun h e w hw => by
      have hw : wd m5 _ = some w := hw
      rw [h] at hw; cases hw; exact e
    obtain ⟨n1, d1, e4⟩ := r10.called_claim (b := createF) rfl
    obtain ⟨made, Kc, -⟩ := create_ok (p := 1) (t := k + 1) (k := 3) (len := len) T Y K.flat H.lay U1 Uk U0 Up (by decide) (by omega) (by omega) (by rw [b1]; omega) (by rw [bk]; omega) big.2
      (sw (sy (idAt, .ptr rProg 0) (by simp)) rfl) (sw (sy (cPayer, .ptr 1 0) (by simp)) rfl) (sw (sy (cTarget, .ptr (k + 1) 0) (by simp)) rfl) (sw (sy (cSeeds, .lit 3) (by simp)) rfl)
      (sw (sy (cLen, .lit (.ofNat len)) (by simp)) rfl) (by rw [b1, K.wd Fm (by omega) (heap_far (by omega)), ex]; exact ln 0 m0) (.inl rfl) cr e4
    rw [b1, bk] at made
    have outs : ∀ w ∈ (createOuts 1 (k + 1) len).map (·.range ε.base ε.ext), w = (heap + 24, 8) ∨ w = (heap + 304, 848) ∨ w = (heap + 1784, 48) ∨ w = (A 0 + 72, 8) ∨ w = (A k + 40, 48 + len) := fun w hw => by
      simp only [createOuts, List.map_cons, List.map_nil, Span.range, Span.cell, Cell.range, b1, bk, hb H, List.mem_cons, List.not_mem_nil, or_false] at hw
      exact hw
    have far : ∀ p ∈ x :: ps, heap + 32 ≤ p ∧ p + 8 ≤ heap + 304 ∨ heap + 1832 ≤ p ∧ p + 8 ≤ heap + 32768 := fun p hp => of_decide_eq_true (List.all_eq_true.mp hps p hp)
    have st4 : ∀ p ∈ x :: ps, wd m4 p = wd m p := fun p hp => by
      have := far p hp
      rw [Kc.wd K.flat (by omega) fun w hw => ?_, st p hp]
      rcases outs w hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    obtain ⟨n2, d2, e5⟩ := r8.single
    have Kt : Keeps [(A k + 88, 8)] m4 u := by
      have e' := Res.of_ok e5
      simp only [Option.bind_eq_some_iff] at e'
      obtain ⟨y, hy, z, hz, e'⟩ := e'
      rw [at_val, st4 x (by simp), wx] at hy
      cases hy
      rw [off_nat (by decide), ofNat_add] at e'
      have := store_keeps Kc.flat e'
      rwa [lit_toNat (by omega)] at this
    refine ⟨fun p hp => ?_, .inr ⟨fun j hj => ?_, ?_, fun i h1 h2 => ?_⟩⟩
    · have := far p hp
      rw [Kt.wd Kc.flat (by omega) fun w hw => ?_, st4 p hp]
      cases List.mem_singleton.1 hw; dsimp only; omega
    · rw [← K.wd Fm (by omega) (heap_far (by omega))]; exact made.nobody j hj
    · refine ((K.widen fun w hw => ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩).trans (Kc.widen fun w hw => ?_)).trans (Kt.widen fun w hw => ?_)
      · cases List.mem_singleton.1 hw; exact List.mem_cons_self
      · rcases outs w hw with rfl | rfl | rfl | rfl | rfl
        · exact ⟨(heap, 32768), by simp [recW], by dsimp only; omega⟩
        · exact ⟨(heap, 32768), by simp [recW], by dsimp only; omega⟩
        · exact ⟨(heap, 32768), by simp [recW], by dsimp only; omega⟩
        · exact ⟨(A 0 + aLamports, 8), by simp [recW], by dsimp only; omega⟩
        · exact ⟨(A k + 40, 10288), by simp [recW], by dsimp only; omega⟩
      · cases List.mem_singleton.1 hw; exact ⟨(A k + 40, 10288), by simp [recW], by dsimp only; omega⟩
    · have : ¬ In [(A k + 88, 8)] (UInt64.ofNat (A k + aData + i)).toNat := fun ⟨w, hw', p1, p2⟩ => by
        cases List.mem_singleton.1 hw'; rw [lit_toNat (by omega)] at p1 p2; dsimp only at p1 p2; omega
      rw [Kt.byte _ this]
      exact made.now.zero i (by rw [lit_toNat (by omega)]; exact h2)
theorem st_at {n d x o a : Nat} {v : E} (F : Flat m) (ho : o < 32768) (ha : a + o < 2 ^ 64) (hx : wd m x = some (.ofNat a)) (e : (Stm.st .b8 (at_ x) o v).eval S statements (n + 1) d m = .ok m') :
    ∃ y, v.val m = some y ∧ wd m' (a + o) = some y ∧ Keeps [(a + o, 8)] m m' := by
  have e' := Res.of_ok e
  simp only [Option.bind_eq_some_iff] at e'
  obtain ⟨p, hp, y, hy, e'⟩ := e'
  rw [at_val, hx] at hp
  cases hp
  rw [off_nat ho, ofNat_add] at e'
  have K := store_keeps F e'
  rw [lit_toNat ha] at K
  exact ⟨y, hy, store_load F e', K⟩

def placePre : List Stm := leavePlace.list.take 2
def placeSeeds : List (E × E) := [(lit (nameAt 0), 8), (vault + lit aKey, 32), (lit zPlace, 4)]
def placeThere : Stm := .all [findPda placeSeeds, isPda 351 (at_ xRecord), must 357 (Kit.lt (8 + .bin .rsh (.bin .and (at_ zPlaceOut) 0x7ff) 3) (w8 (at_ xRecord) aLen))]
theorem place_text : leavePlace.list = (placePre ++ [ifOwned (at_ xRecord) placeThere (.all [create (at_ xLander) (at_ xRecord) placeSeeds (lit 264), .st .b8 (at_ xRecord) aData (.lit (word "SSQESCAP"))])]) ++ leavePlace.list.drop 3 := rfl
def placeOld : List Stm := placePre ++ (asksOwner (at_ xRecord) ++ ([.unless (Kit.ne (at_ zOne) 1) placeThere] ++ [must 0 (Kit.ne (at_ zOne) 0)]))
def placeNew : List Stm := placePre ++ (asksOwner (at_ xRecord) ++ ([.unless (Kit.ne (at_ zOne) 1) placeThere] ++ ([must 0 (Kit.eq (at_ zOne) 0)] ++ (create (at_ xLander) (at_ xRecord) placeSeeds (lit 264)).list.take 5)))
theorem place_two : (partRuns (regionsOf Ks0 id) [] (noteWs id) placeOld (oldSays 3 xRecord [zPlaceOut]) = true ∧ partRuns (regionsOf Ks0 id) [] (noteWs keyToo) placeOld (oldSays 3 xRecord [zPlaceOut]) = true) ∧
    (partRuns (regionsOf Ks0 id) [] (noteWs id) placeNew (newSays 3 264 xRecord [zPlaceOut]) = true ∧ partRuns (regionsOf Ks0 id) [] (noteWs keyToo) placeNew (newSays 3 264 xRecord [zPlaceOut]) = true) ∧ createRuns 1 3 3 (.lit (.ofNat 264)) = true := by decide +kernel

/-- **The place's bit is set**, and no other of the record's: as they were in a record that was there, and none in one that is made. -/
theorem place_after (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (W : Walked g c A L D l) (c7 : 7 ≤ c) (Fm : Flat m) (R : Roomy 32768 m) (hw : who = id ∨ who = keyToo) (q : SameOf Ks0 A id)
    (len : ∀ i ∈ Ks0, aData + ((wd m (A i + aLen)).getD 0).toNat ≤ extOf L (i + 1)) (rd : ∀ p, input ≤ p → p + 8 ≤ D + l + 32 → ∃ x, wd m p = some x)
    (N : ∀ x ∈ noteWs who, wd m x.1 = some (x.2.val ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩)) {pl : UInt64} (hp : wd m zPlaceOut = some pl) (r : Runs S statements [leavePlace] m m') :
    (OwnedAt m (A 2) (D + l) ∧ ∀ j, j < 2048 → bitOf m' (A 2 + (aData + 8)) j = (bitOf m (A 2 + (aData + 8)) j || decide (j = pl.toNat % 2048))) ∨
      ((∀ j, j < 4 → wd m (A 2 + (aOwner + 8 * j)) = some 0) ∧ ∀ j, j < 2048 → bitOf m' (A 2 + (aData + 8)) j = decide (j = pl.toNat % 2048)) := by
  have lt : ∀ i ∈ Ks0, i < c := fun i hi => by have : ∀ i ∈ Ks0, i < 3 := by decide
                                               have := this i hi; omega
  have i2 := acct_in W (i := 2) (by omega)
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have cd : aData = 88 := rfl
  have wr : wd m xRecord = some (.ofNat (A 2)) := by
    rw [N (xRecord, .ptr 3 0) (by simp [noteWs])]; show some (UInt64.ofNat (baseOf A D l 3 + 0)) = _; rw [base_acct (i := 2) (by decide)]; rfl
  have r := r.list
  rw [place_text] at r
  obtain ⟨u, r1, r2⟩ := Runs.cut r
  obtain ⟨st, h⟩ := own_or_new T Y F W Fm R lt q len rd (begin_of N) (k := 2) (x := xRecord) (len := 264) (ps := [zPlaceOut]) (by decide) (by omega) wr (by decide) rfl (by decide) rfl (by decide) (by decide) (name := "SSQESCAP")
    (show partRuns (regionsOf Ks0 id) [] (noteWs who) placeOld _ = true by rcases hw with rfl | rfl; exact place_two.1.1; exact place_two.1.2)
    (show partRuns (regionsOf Ks0 id) [] (noteWs who) placeNew _ = true by rcases hw with rfl | rfl; exact place_two.2.1.1; exact place_two.2.1.2) place_two.2.2 r1
  have Fu : Flat u := by rcases h with ⟨-, K⟩ | ⟨-, K, -⟩ <;> exact K.flat
  have zv : (at_ zPlaceOut).val u = some pl := by rw [at_val, st zPlaceOut (by simp), hp]
  have rv : (at_ xRecord).val u = some (.ofNat (A 2)) := by rw [at_val, st xRecord (by simp), wr]
  obtain ⟨n1, d1, u1, e1, r3⟩ := Runs.cons (k := leavePlace.list.drop 4) (b := must 352 (Kit.eq (.bin .and (.bin .rsh (w1 (at_ xRecord + .bin .rsh (.bin .and (at_ zPlaceOut) 0x7ff) 3) (aData + 8)) (.bin .and (.bin .and (at_ zPlaceOut) 0x7ff) 7)) 1) 0)) r2
  have eu := (must_ok e1).2
  rw [eu] at e1 r3
  obtain ⟨n2, d2, e2⟩ := r3.single
  have pm : (pl &&& 0x7ff).toNat = pl.toNat % 2048 := by rw [UInt64.toNat_and, show (0x7ff : UInt64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨-, -, b1⟩ := set_ok (a := A 2) (j := pl.toNat % 2048) (o := aData + 8) (v := pl &&& 0x7ff &&& 7) Fu (by omega) (by decide)
    (by
      show ((at_ xRecord).val u).bind (fun x => ((((at_ zPlaceOut).val u).bind fun a => some (a &&& 0x7ff)).bind fun a => some (a >>> ((3 : UInt64) &&& 63))).map (x + ·)) = _
      rw [rv, zv]
      have : (pl &&& 0x7ff) >>> ((3 : UInt64) &&& 63) = .ofNat (pl.toNat % 2048 / 8) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_shiftRight, show ((3 : UInt64) &&& 63).toNat % 64 = 3 from by decide, pm, lit_toNat (by omega), Nat.shiftRight_eq_div_pow]
      simp only [Option.bind_some, Option.map_some, this, ofNat_add])
    (by show (((at_ zPlaceOut).val u).bind fun a => some (a &&& 0x7ff)).bind (fun a => some (a &&& 7)) = _; rw [zv]; rfl)
    (by rw [UInt64.toNat_and, pm, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]) e1 e2
  rcases h with ⟨own, K⟩ | ⟨no, -, z⟩
  · refine .inl ⟨own, fun j hj => ?_⟩
    rw [b1 j (by omega)]
    unfold bitOf
    have : ¬ In [(heap, 32768)] (UInt64.ofNat (A 2 + (aData + 8) + j / 8)).toNat := fun ⟨w, hw', p1, p2⟩ => by
      cases List.mem_singleton.1 hw'; rw [lit_toNat (by omega)] at p1 p2; dsimp only at p1 p2; omega
    rw [K.byte _ this]
  · refine .inr ⟨no, fun j hj => ?_⟩
    rw [b1 j (by omega)]
    have := z (8 + j / 8) (by omega) (by omega)
    rw [show A 2 + aData + (8 + j / 8) = A 2 + (aData + 8) + j / 8 by omega] at this
    unfold bitOf
    rw [this, show (0 : UInt8).toNat = 0 from rfl, Nat.zero_testBit, Bool.false_or]

def wentPre : List Stm := (port 0).list.take 2
def wentSeeds : List (E × E) := [(lit (nameAt 0), 8), (vault + lit aKey, 32), (lit zBelow, 4)]
def wentThere : Stm := .all [findPda wentSeeds, isPda 353 (at_ (table + 56)), must 358 (Kit.eq (w8 (at_ (table + 56)) aLen) (lit wentLen)), must 356 (Kit.eq (w8 (at_ (table + 56)) aData) (.lit (word "SSQWENT1")))]
theorem went_text : (port 0).list = (wentPre ++ [ifOwned (at_ (table + 56)) wentThere (.all [create (at_ xLander) (at_ (table + 56)) wentSeeds (lit 64), .st .b8 (at_ (table + 56)) aData (.lit (word "SSQWENT1"))])]) ++ (port 0).list.drop 3 := rfl
def wentOld : List Stm := wentPre ++ (asksOwner (at_ (table + 56)) ++ ([.unless (Kit.ne (at_ zOne) 1) wentThere] ++ [must 0 (Kit.ne (at_ zOne) 0)]))
def wentNew : List Stm := wentPre ++ (asksOwner (at_ (table + 56)) ++ ([.unless (Kit.ne (at_ zOne) 1) wentThere] ++ ([must 0 (Kit.eq (at_ zOne) 0)] ++ (create (at_ xLander) (at_ (table + 56)) wentSeeds (lit 64)).list.take 5)))
theorem went_two : (partRuns (regionsOf [0, 1, 7] id) [] (portWs id 0) wentOld (oldSays 8 (table + 56) [zBelow + 40]) = true ∧ partRuns (regionsOf [0, 1, 7] id) [] (portWs keyToo 0) wentOld (oldSays 8 (table + 56) [zBelow + 40]) = true) ∧
    (partRuns (regionsOf [0, 1, 7] id) [] (portWs id 0) wentNew (newSays 8 64 (table + 56) [zBelow + 40]) = true ∧ partRuns (regionsOf [0, 1, 7] id) [] (portWs keyToo 0) wentNew (newSays 8 64 (table + 56) [zBelow + 40]) = true) ∧ createRuns 1 8 3 (.lit (.ofNat 64)) = true := by decide +kernel

/-- **What left an instance is counted** in its record: so much more than there was, and where proofs left it stays; or from nothing. -/
theorem port_after (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (W : Walked g c A L D l) (c8 : 8 ≤ c) (Fm : Flat m) (R : Roomy 32768 m) (hw : who = id ∨ who = keyToo) (q : SameOf [0, 1, 7] A id)
    (len : ∀ j ∈ [0, 1, 7], aData + ((wd m (A j + aLen)).getD 0).toNat ≤ extOf L (j + 1)) (rd : ∀ p, input ≤ p → p + 8 ≤ D + l + 32 → ∃ x, wd m p = some x)
    (N : ∀ x ∈ noteWs who, wd m x.1 = some (x.2.val ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩)) (ht : wd m (table + 56) = some (.ofNat (A 7))) {am : UInt64} (hm : wd m (zBelow + 40) = some am) (r : Runs S statements [port 0] m m') :
    (OwnedAt m (A 7) (D + l) ∧ (∃ x, wd m (A 7 + wPaid) = some x ∧ wd m' (A 7 + wPaid) = some (x + am)) ∧ ∀ o, wLegs ≤ o → o + 8 ≤ wShown → wd m' (A 7 + o) = wd m (A 7 + o)) ∨
      ((∀ j, j < 4 → wd m (A 7 + (aOwner + 8 * j)) = some 0) ∧ wd m' (A 7 + wPaid) = some am ∧ wd m' (A 7 + wLegs) = some 0) := by
  have lt : ∀ j ∈ [0, 1, 7], j < c := fun j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  have i7 := acct_in W (i := 7) (by omega)
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have cd : aData = 88 := rfl
  have cw : wPaid = 96 := rfl
  have cg : wLegs = 104 := rfl
  have cs : wShown = 144 := rfl
  have zb : zBelow = 12884904792 := rfl
  have r := r.list
  rw [went_text] at r
  obtain ⟨u, r1, r2⟩ := Runs.cut r
  obtain ⟨st, h⟩ := own_or_new T Y F W Fm R lt q len rd (ws := portWs who 0) (fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · refine ⟨by decide, rfl, ht.trans (congrArg some ?_)⟩
        show _ = UInt64.ofNat (baseOf A D l 8 + 0)
        rw [base_acct (i := 7) (by decide)]; rfl
      · exact begin_of N x hx) (k := 7) (x := table + 56) (len := 64) (ps := [zBelow + 40]) (by decide) (by omega) ht (by decide) rfl (by decide) rfl (by decide) (by decide) (name := "SSQWENT1")
    (show partRuns (regionsOf [0, 1, 7] id) [] (portWs who 0) wentOld _ = true by rcases hw with rfl | rfl; exact went_two.1.1; exact went_two.1.2)
    (show partRuns (regionsOf [0, 1, 7] id) [] (portWs who 0) wentNew _ = true by rcases hw with rfl | rfl; exact went_two.2.1.1; exact went_two.2.1.2) went_two.2.2 r1
  have Fu : Flat u := by rcases h with ⟨-, K⟩ | ⟨-, K, -⟩ <;> exact K.flat
  have tu := (st (table + 56) (by simp)).trans ht
  have mu := (st (zBelow + 40) (by simp)).trans hm
  obtain ⟨n1, d1, u1, e1, r3⟩ := Runs.cons (b := must 354 (Kit.le (w8 (at_ (table + 56)) (aData + 8)) (.lit 0xffffffffffffffff - at_ (zBelow + 40)))) (k := (port 0).list.drop 4) r2
  rw [(must_ok e1).2] at r3
  obtain ⟨n2, d2, u2, e2, r4⟩ := Runs.cons (b := must 355 (Kit.le (w8 (at_ (table + 56)) (aData + 8) + at_ (zBelow + 40)) (at_ (zBelow + 32)))) (k := (port 0).list.drop 5) r3
  rw [(must_ok e2).2] at r4
  obtain ⟨n3, d3, u3, e3, r5⟩ := Runs.cons (b := .st .b8 (at_ (table + 56)) (aData + 8) (w8 (at_ (table + 56)) (aData + 8) + at_ (zBelow + 40))) (k := [.st .b8 (at_ (table + 56)) wShown (w8 (at_ (table + 56)) wShown + 1)]) r4
  obtain ⟨y, v1, w1, k1⟩ := st_at Fu (by omega) (by omega) tu e3
  obtain ⟨n4, d4, e4⟩ := r5.single
  obtain ⟨-, -, -, k2⟩ := st_at k1.flat (by omega) (by omega) ((k1.wd Fu (by decide) fun w hw => by
    cases List.mem_singleton.1 hw; have : table = 12884901920 := rfl; dsimp only; omega).trans tu) e4
  have fin : ∀ o, wPaid ≤ o → o + 8 ≤ wShown → wd m' (A 7 + o) = wd u3 (A 7 + o) := fun o a b => k2.wd k1.flat (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
  have fin2 : ∀ o, wLegs ≤ o → o + 8 ≤ wShown → wd m' (A 7 + o) = wd u (A 7 + o) := fun o a b => (fin o (by omega) b).trans (k1.wd Fu (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega)
  have paid : ∀ z, wd u (A 7 + wPaid) = some z → wd m' (A 7 + wPaid) = some (z + am) := fun z hz => by
    rw [fin wPaid (Nat.le_refl _) (by decide)]
    refine w1.trans ?_
    rw [← v1]
    show ((w8 (at_ (table + 56)) (aData + 8)).val u).bind (fun a => ((at_ (zBelow + 40)).val u).map (a + ·)) = _
    have : (w8 (at_ (table + 56)) (aData + 8)).val u = some z := by
      show ((at_ (table + 56)).val u).bind (fun a => u.load .b8 (a + off (.ofNat (aData + 8)))) = _
      rw [at_val, tu]; show u.load .b8 _ = _; rw [off_nat (by decide), ofNat_add]; exact hz
    rw [this, at_val, mu]; rfl
  rcases h with ⟨own, K⟩ | ⟨no, K, z⟩
  · have same : ∀ o, o + 8 ≤ 10328 → wd u (A 7 + o) = wd m (A 7 + o) := fun o h => K.wd Fm (by omega) (heap_far (by omega))
    obtain ⟨x, hx⟩ := rd (A 7 + wPaid) (by omega) (by omega)
    exact .inl ⟨own, ⟨x, hx, paid x ((same _ (by decide)).trans hx)⟩, fun o a b => (fin2 o a b).trans (same o (by omega))⟩
  · have zero : ∀ o, 8 ≤ o → o + 8 ≤ 64 → wd u (A 7 + aData + o) = some 0 := fun o a b => word_zero Fu (by omega) (K.there Fm (w := .b8) (rd _ (by omega) (by omega))) fun i hi => by
      have := z (o + i) (by omega) (by omega)
      rwa [← Nat.add_assoc] at this
    refine .inr ⟨no, ?_, (fin2 wLegs (Nat.le_refl _) (by decide)).trans (zero 16 (by decide) (by decide))⟩
    rw [paid 0 (zero 8 (by decide) (by decide)), UInt64.zero_add]

/-! ## What the lamports' part leaves -/

/-- Each write stays in its region. -/
def inRooms (U : List Nat) (cs : List Cell) : Bool := cs.all fun c => match c with
  | .word w q o _ => U.contains q && decide (o + size w ≤ room q)
  | .gone q o n => U.contains q && decide (o + n ≤ room q)
  | .tail q o => U.contains q && decide (o ≤ room q)
theorem draw_rooms : partRuns (regionsOf Ks4 id) rentsJ (noteWs id) drawS (fun o => inRooms (regionsOf Ks4 id) o.at_.sym.cells) = true ∧
    partRuns (regionsOf Ks4 keyToo) rentsJ (noteWs keyToo) drawS (fun o => inRooms (regionsOf Ks4 keyToo) o.at_.sym.cells) = true := by decide +kernel

theorem room_span (n : Nat) : 10328 ≤ span n := by simp only [span, aData, growth]; omega

/-- An account that is none of those four is left alone. -/
theorem draw_frame (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (W : Walked g c A L D l) (c7 : 7 ≤ c) (Fm : Flat m) (hw : who = id ∨ who = keyToo) (q : SameOf Ks4 A who)
    (len : ∀ i ∈ Ks4, aData + ((wd m (A i + aLen)).getD 0).toNat ≤ extOf L (i + 1)) (N : ∀ x ∈ noteWs who, wd m x.1 = some (x.2.val ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩)) (r : Runs S statements drawS m m') :
    ∃ W', Keeps W' m m' ∧ ∀ i, i < c → (∀ k ∈ Ks4, A i ≠ A k) → ∀ p n, A i ≤ p → p + n ≤ A i + 10328 → Off W' p n := by
  have lt : ∀ i ∈ Ks4, i < c := fun i hi => by have : ∀ i ∈ Ks4, i < 5 := by decide
                                               have := this i hi; omega
  obtain ⟨o, ε, k, eb, ex, e0, H, -, -⟩ := part_ok T Y F W Fm lt q len (begin_of N)
    (show partRuns (regionsOf Ks4 who) rentsJ (noteWs who) drawS (fun o => inRooms (regionsOf Ks4 who) o.at_.sym.cells) = true by rcases hw with rfl | rfl; exact draw_rooms.1; exact draw_rooms.2) r
  have K := H.frame
  rw [e0] at K
  refine ⟨_, K, fun i hi ne p n h1 h2 w hw' => ?_⟩
  obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hw'
  have ok := List.all_eq_true.mp k cl hc
  have ai := acct_in W hi
  have few := W.few
  have hh : heap + 32768 ≤ input := by decide
  have far : ∀ {r : Nat}, (regionsOf Ks4 who).contains r = true → room r ≤ ε.ext r ∧ (ε.base r + ε.ext r ≤ A i ∨ A i + 10328 ≤ ε.base r) := fun {r} hr => by
    have hr := List.contains_iff_mem.1 hr
    refine ⟨H.lay.wide _ hr, ?_⟩
    rw [eb, ex]
    rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨j, hj, -, rfl⟩
    · left; show heap + 32768 ≤ A i; omega
    · right; show _ ≤ D; omega
    · right; show _ ≤ D + l; omega
    · have cj := lt j hj
      have rd : rData = 33 := rfl
      have rp : rProg = 34 := rfl
      rw [base_acct (by omega), show extOf L (j + 1) = span (L j) by unfold extOf; rw [ite_eq_right (by omega)]; rfl]
      rcases W.walk.apart i j hi cj with x | x | x
      · exact absurd x.1 (ne j hj)
      · right; exact Nat.le_trans (Nat.add_le_add_left (room_span (L i)) _) x
      · left; exact x
  cases cl with
  | word w r o v => simp only [Bool.and_eq_true, decide_eq_true_eq] at ok; have := far ok.1; simp only [Cell.range]; omega
  | gone r o k => simp only [Bool.and_eq_true, decide_eq_true_eq] at ok; have := far ok.1; simp only [Cell.range]; omega
  | tail r o => simp only [Bool.and_eq_true, decide_eq_true_eq] at ok; have := far ok.1; simp only [Cell.range]; omega

theorem bit_off {W' : List (Nat × Nat)} (K : Keeps W' m m') {a j : Nat} (ha : a + j < 2 ^ 63) (o : Off W' (a + j / 8) 1) : bitOf m' a j = bitOf m a j := by
  unfold bitOf
  have : ¬ In W' (UInt64.ofNat (a + j / 8)).toNat := fun ⟨w, hw, p1, p2⟩ => by
    rw [lit_toNat (by omega)] at p1 p2
    have := o w hw; omega
  rw [K.byte _ this]

theorem dg4At_words {p q : Nat} (h : ∀ j, j < 4 → wd m' (p + 8 * j) = wd m (q + 8 * j)) : dgAt4 m' (.ofNat p) = dgAt4 m (.ofNat q) := by
  have e : ∀ (g : GuestMem) (p : Nat), dgAt4 g (.ofNat p) = ⟨((wd g p).getD 0).toBitVec, ((wd g (p + 8)).getD 0).toBitVec, ((wd g (p + 16)).getD 0).toBitVec, ((wd g (p + 24)).getD 0).toBitVec⟩ := fun g p => by
    unfold dgAt4 wd
    rw [UInt64.ofNat_add, UInt64.ofNat_add, UInt64.ofNat_add]; rfl
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at h0 h1 h2 h3
  rw [e, e, h0, h1, h2, h3]
end
end SolanaLift.Vault.Crossing
