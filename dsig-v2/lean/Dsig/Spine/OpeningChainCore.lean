-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningCompletedReplay

/-!
# Chronological permutation chains and combined collision/preimage budget

Connect `Lazy.hit test = false` on a strategy run to the chronological query log
`(B.run p pinv).2`. Define `badTest db`, which charges:
* capacity coincidences on both forward and inverse queries (`capHit`),
* forward output digest collisions against prior replies,
* forward preimages of the two child digests of any prior `0x1B` Merkle node call, and
* forward preimages of the first or last `db` bytes of any prior `0x30` duplex call
  (covering stage roots and the aligned statement commitment root).

Because `0x1B ≠ 0x30`, each prior edge contributes at most three `db`-byte targets.
Together with `charged_bound`'s terminal refill term, the union of `charged` and
`Lazy.hit (badTest db)` fits inside `fsBound`'s single `4 T^2 / 2^(8 db)` collision term.

Under `¬ Lazy.hit (badTest db)` on a permutation world:
* every capacity-linked chain starting from `zeroCapacity` is introduced strictly
  chronologically by fresh forward queries (never inverse queries);
* earliest-first `List.find?` on capacity or `db`-byte output digest returns the unique
  forward-born call;
* no fresh forward call can hit a target already committed in a prior node or duplex block.
-/

namespace Dsig.Spine.OpeningFs.Query.Unrecovered

open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.BinPcsVerify (Bytes le64)
open Dsig.Spine.OpeningFs Dsig.Spine.OpeningFs.Query
open Dsig.Spine.OpeningExtract (capacity zeroCapacity nodeTail xorBytes chainBack)
open Dsig.Spine.OpeningExtractHonest
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000

open scoped Classical

/-! ## Chronological steps and `Lazy.hit` -/

/-- Chronological trace of `(isInv, arg, reply)` steps of `B` against `(p, pinv)`. -/
def steps {α : Type} (p pinv : S → S) : Strategy α → List (Bool × S × S)
  | .done _ => []
  | .fwd x k => (false, x, p x) :: steps p pinv (k (p x))
  | .inv y k => (true, y, pinv y) :: steps p pinv (k (pinv y))

/-- Evaluate `Lazy.hit` along an explicit chronological step list from initial log `l`. -/
noncomputable def hitSteps (test : Test) : Log → List (Bool × S × S) → Bool
  | _, [] => false
  | l, (b, x, y) :: ts => charge test l b x y || hitSteps test (edge b x y :: l) ts

theorem run_eq_steps_map {α : Type} (p pinv : S → S) (B : Strategy α) :
    (B.run p pinv).2 = (steps p pinv B).map fun t => edge t.1 t.2.1 t.2.2 := by
  induction B with
  | done => rfl
  | fwd x k ih => simp only [Strategy.run, steps, List.map_cons, edge, Bool.false_eq_true, ↓reduceIte, ih]
  | inv y k ih => simp only [Strategy.run, steps, List.map_cons, edge, ↓reduceIte, ih]

theorem steps_length {α : Type} (p pinv : S → S) (B : Strategy α) :
    (steps p pinv B).length = (B.run p pinv).2.length := by
  rw [run_eq_steps_map, List.length_map]

theorem hit_eq_hitSteps {α : Type} (test : Test) (p pinv : S → S) (B : Strategy α) (l : Log) :
    Lazy.hit test p pinv B l = hitSteps test l (steps p pinv B) := by
  induction B generalizing l with
  | done => rfl
  | fwd x k ih => simp only [Lazy.hit, steps, hitSteps, edge, Bool.false_eq_true, ↓reduceIte, ih]
  | inv y k ih => simp only [Lazy.hit, steps, hitSteps, edge, ↓reduceIte, ih]

theorem hitSteps_false_getElem (test : Test) :
    ∀ (k : Nat) (l : Log) (ts : List (Bool × S × S)) (hk : k < ts.length),
      hitSteps test l ts = false →
      let t := ts[k]'hk
      let lk := ((ts.take k).map fun u => edge u.1 u.2.1 u.2.2).reverse ++ l
      ¬ Seen lk t.1 t.2.1 → test lk t.1 t.2.1 t.2.2 = false
  | 0, l, [], hk, _, _ => by simp at hk
  | 0, l, (b, x, y) :: ts, _, h, hfresh => by
    simp only [hitSteps, Bool.or_eq_false_iff] at h
    have hc := h.1
    simp only [charge, List.take_zero, List.map_nil, List.reverse_nil, List.nil_append,
      List.getElem_cons_zero] at hc hfresh ⊢
    rw [ite_eq_right hfresh] at hc
    exact hc
  | k + 1, l, [], hk, _, _ => by simp at hk
  | k + 1, l, (b0, x0, y0) :: ts, hk, h, hfresh => by
    simp only [hitSteps, Bool.or_eq_false_iff] at h
    have hk' : k < ts.length := by simp at hk; omega
    have heq : (((((b0, x0, y0) :: ts).take (k + 1)).map fun u => edge u.1 u.2.1 u.2.2).reverse ++ l) =
        ((ts.take k).map fun u => edge u.1 u.2.1 u.2.2).reverse ++ (edge b0 x0 y0 :: l) := by
      simp [List.take_succ_cons, List.map_cons, List.reverse_cons, List.append_assoc]
    have hstep := hitSteps_false_getElem test k (edge b0 x0 y0 :: l) ts hk' h.2
    simp only [List.getElem_cons_succ] at hfresh ⊢
    rw [heq] at hfresh ⊢
    exact hstep hfresh

theorem hit_false_step {α : Type} (test : Test) (p pinv : S → S) (B : Strategy α)
    (h : Lazy.hit test p pinv B [] = false) (k : Nat) (hk : k < (steps p pinv B).length) :
    let t := (steps p pinv B)[k]'hk
    let lk := ((B.run p pinv).2.take k).reverse
    ¬ Seen lk t.1 t.2.1 → test lk t.1 t.2.1 t.2.2 = false := by
  have hs : hitSteps test [] (steps p pinv B) = false := by rw [← hit_eq_hitSteps]; exact h
  have h1 := hitSteps_false_getElem test k [] (steps p pinv B) hk hs
  simp only [List.append_nil] at h1
  have htake : ((B.run p pinv).2.take k) =
      ((steps p pinv B).take k).map (fun u => edge u.1 u.2.1 u.2.2) := by
    rw [run_eq_steps_map, List.map_take]
  rw [htake]
  exact h1

theorem run_edges_valid {α : Type} (p pinv : S → S) (hright : ∀ y, p (pinv y) = y)
    (B : Strategy α) : ∀ e ∈ (B.run p pinv).2, e.2 = p e.1 := by
  induction B with
  | done => intro e he; cases he
  | fwd x k ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact ih (p x) e he
  | inv y k ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact (hright y).symm
    · exact ih (pinv y) e he

/-- The first chronological index in `L` whose input state is `u`. -/
noncomputable def birth (L : Log) (u : S) : Nat :=
  L.findIdx fun e => decide (e.1 = u)

theorem birth_lt {L : Log} {u : S} (h : ∃ e ∈ L, e.1 = u) : birth L u < L.length := by
  unfold birth
  exact List.findIdx_lt_length_of_exists (by
    obtain ⟨e, he, hu⟩ := h
    exact ⟨e, he, decide_eq_true hu⟩)

theorem birth_fst {L : Log} {u : S} (h : ∃ e ∈ L, e.1 = u) :
    (L[birth L u]'(birth_lt h)).1 = u := by
  have hg := List.findIdx_getElem (xs := L) (p := fun e : S × S => decide (e.1 = u)) (w := birth_lt h)
  exact of_decide_eq_true hg

private theorem findIdx_le_of_getElem {β : Type} (P : β → Bool) :
    ∀ (xs : List β) (j : Nat) (hj : j < xs.length), P (xs[j]'hj) = true → xs.findIdx P ≤ j
  | [], _, hj, _ => by simp at hj
  | a :: xs, 0, _, hP => by simp only [List.getElem_cons_zero] at hP; simp [List.findIdx_cons, hP]
  | a :: xs, j + 1, hj, hP => by
    rw [List.findIdx_cons]
    cases ha : P a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.succ_le_succ (findIdx_le_of_getElem P xs j (by simp at hj; omega) hP)
    · simp

theorem birth_min {L : Log} {u : S} {j : Nat} (hj : j < birth L u) (hjl : j < L.length) :
    (L[j]'hjl).1 ≠ u := by
  intro heq
  have hle : birth L u ≤ j :=
    findIdx_le_of_getElem (fun e : S × S => decide (e.1 = u)) L j hjl (decide_eq_true heq)
  omega

theorem birth_le_of_getElem {L : Log} {u : S} {j : Nat} (hj : j < L.length) (heq : (L[j]'hj).1 = u) :
    birth L u ≤ j :=
  findIdx_le_of_getElem (fun e : S × S => decide (e.1 = u)) L j hj (decide_eq_true heq)

/-- At the birth index of `u`, the step is fresh in its direction and therefore passes `test`. -/
theorem birth_fresh {α : Type} (test : Test) (p pinv : S → S)
    (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (B : Strategy α) (h : Lazy.hit test p pinv B [] = false)
    {u : S} (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u) :
    let L := (B.run p pinv).2
    let ts := steps p pinv B
    let k := birth L u
    have hkL : k < L.length := birth_lt hu
    have hk : k < ts.length := by rw [steps_length]; exact hkL
    let t := ts[k]'hk
    let lk := (L.take k).reverse
    edge t.1 t.2.1 t.2.2 = (u, p u) ∧ ¬ Seen lk t.1 t.2.1 ∧ test lk t.1 t.2.1 t.2.2 = false := by
  intro L ts k hkL hk t lk
  have hedge : edge t.1 t.2.1 t.2.2 = (u, p u) := by
    have hL : L[k]'hkL = edge t.1 t.2.1 t.2.2 := by
      simp only [L, run_eq_steps_map, List.getElem_map, ts, t]
    have hfst : (L[k]'hkL).1 = u := birth_fst hu
    have hsnd : (L[k]'hkL).2 = p (L[k]'hkL).1 := run_edges_valid p pinv hright B _ (List.getElem_mem hkL)
    rw [← hL]
    exact Prod.ext hfst (hsnd.trans (congrArg p hfst))
  have hfresh : ¬ Seen lk t.1 t.2.1 := by
    intro hseen
    obtain ⟨e, he, hkey⟩ := List.mem_map.mp hseen
    have he' : e ∈ L.take k := List.mem_reverse.mp he
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he'
    rw [List.length_take] at hj
    have hjk : j < k := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
    have hjL : j < L.length := Nat.lt_trans hjk hkL
    have heL : L[j]'hjL = e := by rw [← hje, List.getElem_take]
    have hvalid : e.2 = p e.1 := run_edges_valid p pinv hright B e (heL ▸ List.getElem_mem hjL)
    have hne : e.1 ≠ u := heL ▸ birth_min hjk hjL
    cases hb : t.1
    · simp only [edge, hb, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hedge
      simp only [key, hb, Bool.false_eq_true, ↓reduceIte] at hkey
      exact hne (hkey.trans hedge.1)
    · simp only [edge, hb, ↓reduceIte, Prod.mk.injEq] at hedge
      simp only [key, hb, ↓reduceIte] at hkey
      have hp : p e.1 = p u := hvalid.symm.trans (hkey.trans hedge.2)
      exact hne ((hleft e.1).symm.trans ((congrArg pinv hp).trans (hleft u)))
  exact ⟨hedge, hfresh, hit_false_step test p pinv B h k hk hfresh⟩

/-! ## Disjoint block decoder (`0x1B` Merkle node vs `0x30` duplex call) -/

/-- Index and value of the last nonzero byte in `bs`, offset by `idx`. -/
def lastNonzeroAux : Nat → List UInt8 → Option (Nat × UInt8)
  | _, [] => none
  | idx, b :: bs =>
    match lastNonzeroAux (idx + 1) bs with
    | some r => some r
    | none => if b == 0 then none else some (idx, b)

/-- Index and value of the last nonzero byte in `bs.take 135`. -/
def lastNonzero135 (bs : Bytes) : Option (Nat × UInt8) :=
  lastNonzeroAux 0 (bs.take 135)

theorem lastNonzeroAux_replicate_zero : ∀ (m idx : Nat), lastNonzeroAux idx (List.replicate m 0) = none
  | 0, _ => rfl
  | m + 1, idx => by simp [List.replicate_succ, lastNonzeroAux, lastNonzeroAux_replicate_zero m]

theorem lastNonzeroAux_append : ∀ (xs ys : List UInt8) (idx : Nat),
    lastNonzeroAux idx (xs ++ ys) =
      match lastNonzeroAux (idx + xs.length) ys with
      | some r => some r
      | none => lastNonzeroAux idx xs
  | [], ys, idx => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero, lastNonzeroAux]
    cases lastNonzeroAux idx ys <;> rfl
  | b :: xs, ys, idx => by
    simp only [List.cons_append, lastNonzeroAux, List.length_cons]
    rw [lastNonzeroAux_append xs ys (idx + 1), show idx + 1 + xs.length = idx + (xs.length + 1) by omega]
    cases lastNonzeroAux (idx + (xs.length + 1)) ys with
    | some r => rfl
    | none => rfl

theorem lastNonzeroAux_pad (pref : Bytes) (d : UInt8) (hd : d ≠ 0) (m idx : Nat) :
    lastNonzeroAux idx (pref ++ [d] ++ List.replicate m 0) = some (idx + pref.length, d) := by
  rw [List.append_assoc, lastNonzeroAux_append]
  simp only [List.singleton_append, lastNonzeroAux, lastNonzeroAux_replicate_zero]
  rw [ite_eq_right (by simp [hd])]

theorem lastNonzero135_nodeIn (db tree lvl idx : Nat) (hdb : db ≤ 48) (a b : Bytes)
    (ha : a.length = db) (hb : b.length = db) :
    (output (nodeIn tree lvl idx a b))[135]? = some 0x80 ∧
    lastNonzero135 (output (nodeIn tree lvl idx a b)) = some (2 * db + 24, 0x1B) := by
  rw [output_nodeIn db tree lvl idx hdb a b ha hb]
  unfold nodeTail
  have hpref : (a ++ b ++ le64 tree ++ le64 lvl ++ le64 idx).length = 2 * db + 24 :=
    length_nodeMsg db tree lvl idx a b ha hb
  have h135 : ((a ++ b ++ le64 tree ++ le64 lvl ++ le64 idx) ++ [0x1B] ++
      List.replicate (110 - 2 * db) 0).length = 135 := by
    simp only [List.length_append, List.length_singleton, List.length_replicate, hpref]; omega
  have hshape : a ++ b ++ (le64 tree ++ le64 lvl ++ le64 idx ++ [0x1B] ++
      List.replicate (110 - 2 * db) 0 ++ [0x80]) =
      ((a ++ b ++ le64 tree ++ le64 lvl ++ le64 idx) ++ [0x1B] ++
        List.replicate (110 - 2 * db) 0) ++ [0x80] := by
    simp [List.append_assoc]
  rw [hshape]
  constructor
  · rw [List.getElem?_append_right (by omega), h135, Nat.sub_self]; rfl
  · unfold lastNonzero135
    rw [List.take_left' h135, lastNonzeroAux_pad _ 0x1B (by decide), Nat.zero_add, hpref]

theorem lastNonzero135_padBlock (sigma : List UInt64) (hs : sigma.length ≤ blockWords) :
    (padBlock sigma)[135]? = some 0x80 ∧
    lastNonzero135 (padBlock sigma) = some (8 * sigma.length, 0x30) := by
  unfold blockWords at hs
  unfold padBlock
  have hw := wordsBytes_length sigma
  have h135 : (wordsBytes sigma ++ [domain] ++ List.replicate (keccakRate - 2 - 8 * sigma.length) 0).length = 135 := by
    simp [hw, keccakRate]; omega
  constructor
  · rw [List.getElem?_append_right (by omega), h135, Nat.sub_self]; rfl
  · unfold lastNonzero135
    rw [List.take_left' h135, lastNonzeroAux_pad _ domain (by decide), Nat.zero_add, hw]
    rfl

theorem padBlock_inj {s1 s2 : List UInt64} (h1 : s1.length ≤ blockWords) (h2 : s2.length ≤ blockWords)
    (heq : padBlock s1 = padBlock s2) : s1 = s2 := by
  have hl1 := (lastNonzero135_padBlock s1 h1).2
  have hl2 := (lastNonzero135_padBlock s2 h2).2
  rw [heq] at hl1
  have hlen : s1.length = s2.length := by
    have := (Prod.mk.inj (Option.some.inj (hl1.symm.trans hl2))).1
    omega
  have hwb : wordsBytes s1 = wordsBytes s2 := by
    have ht := congrArg (List.take (8 * s1.length)) heq
    unfold padBlock at ht
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      List.take_left' (wordsBytes_length s1), hlen, List.take_left' (wordsBytes_length s2)] at ht
    exact ht
  have wordBytes_inj : ∀ a b : UInt64, wordBytes a = wordBytes b → a = b := by
    intro a b hab
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 64
    · have hbi : k / 8 < 8 := by omega
      have hget := congrArg (fun xs : Bytes => xs[k / 8]?) hab
      have get_wb : ∀ w : UInt64, (wordBytes w)[k / 8]? = some ((w >>> ((k / 8) * 8).toUInt64).toUInt8) := by
        intro w
        have : k / 8 = 0 ∨ k / 8 = 1 ∨ k / 8 = 2 ∨ k / 8 = 3 ∨
               k / 8 = 4 ∨ k / 8 = 5 ∨ k / 8 = 6 ∨ k / 8 = 7 := by omega
        rcases this with h|h|h|h|h|h|h|h <;> simp [wordBytes, h]
      rw [get_wb a, get_wb b, Option.some.injEq] at hget
      have htb := congrArg (fun v : UInt8 => v.toNat.testBit (k % 8)) hget
      simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, show k % 8 < 8 by omega, decide_true, Bool.true_and] at htb
      have hsh : (((k / 8) * 8).toUInt64).toNat % 64 = (k / 8) * 8 := by
        rw [UInt64.toNat_ofNat']; omega
      rw [hsh, show (k / 8) * 8 + k % 8 = k by omega] at htb
      exact htb
    · have hi (w : UInt64) : w.toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hi, hi]
  let rec aux : ∀ xs ys : List UInt64, wordsBytes xs = wordsBytes ys → xs = ys
    | [], [], _ => rfl
    | [], _ :: _, h => by simp [wordsBytes, wordBytes] at h
    | _ :: _, [], h => by simp [wordsBytes, wordBytes] at h
    | a :: xs, b :: ys, h => by
      simp only [wordsBytes] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp [wordBytes])
      rw [wordBytes_inj a b h1, aux xs ys h2]
  exact aux s1 s2 hwb

/-- Duplex input state `input { init with st := st, pending := sigma }` equals `finalIn` when
`sigma.length ≤ blockWords`. -/
theorem duplex_input_eq_finalIn (st : S) (sigma : List UInt64) (hs : sigma.length ≤ blockWords) :
    input { init with st := st, pending := sigma } = finalIn st (wordsBytes sigma) domain := by
  have hw : (wordsBytes sigma).length < keccakRate := by
    rw [wordsBytes_length]; unfold blockWords at hs; unfold keccakRate; omega
  unfold input finalIn
  simp only
  rw [← absorbWith_keccakP12, absorbWith_short keccakP12 (wordsBytes sigma) st 0 (by omega), Nat.zero_add]

theorem capacity_duplex_input (st : S) (sigma : List UInt64) (hs : sigma.length ≤ blockWords) :
    capacity (input { init with st := st, pending := sigma }) = capacity st := by
  rw [duplex_input_eq_finalIn st sigma hs]
  exact capacity_finalIn st (wordsBytes sigma) domain (by
    rw [wordsBytes_length]; unfold blockWords at hs; omega)

theorem output_duplex_input (st : S) (sigma : List UInt64) (hs : sigma.length ≤ blockWords) :
    output (input { init with st := st, pending := sigma }) =
      List.zipWith (· ^^^ ·) (output st) (padBlock sigma) := by
  rw [duplex_input_eq_finalIn st sigma hs]
  have hw := wordsBytes_length sigma
  have hlt : (wordsBytes sigma).length < 136 := by rw [hw]; unfold blockWords at hs; omega
  rw [output_finalIn st (wordsBytes sigma) domain hlt]
  congr 1
  unfold padBlock padBytes
  have hne : (wordsBytes sigma).length ≠ 135 := by rw [hw]; omega
  rw [ite_eq_right hne, hw]
  simp [keccakRate, List.append_assoc]

theorem xorBytes_duplex_input (st : S) (sigma : List UInt64) (hs : sigma.length ≤ blockWords) :
    xorBytes (output (input { init with st := st, pending := sigma })) (output st) = padBlock sigma := by
  rw [output_duplex_input st sigma hs]
  have hlen : (padBlock sigma).length = 136 := by
    unfold padBlock; simp [wordsBytes_length, keccakRate]; unfold blockWords at hs; omega
  exact xorBytes_zipWith (output st) (padBlock sigma) (by rw [length_output, hlen])

/-! ## Target extraction per prior edge (at most 3 `db`-byte targets per edge) -/

/-- Recover the raw block bytes absorbed into `x`, using the earliest matching output capacity in
`l.reverse` (chronological order) when `capacity x ≠ zeroCapacity`. -/
def rawBlockOf (l : Log) (x : S) : Option (Bytes × Option (S × S)) :=
  if capacity x == zeroCapacity then some (output x, none)
  else match l.reverse.find? (fun e => capacity e.2 == capacity x) with
    | some e' => some (xorBytes (output x) (output e'.2), some e')
    | none => none

/-- If `bs` is a `0x30`-padded duplex block, return its absorbed payload bytes `bs.take pos`. -/
def duplexPayloadBytes (bs : Bytes) : Option Bytes :=
  if bs[135]? == some 0x80 then
    match lastNonzero135 bs with
    | some (pos, d) => if d == domain && pos % 8 == 0 && pos ≤ 128 then some (bs.take pos) else none
    | none => none
  else none

theorem duplexPayloadBytes_padBlock (sigma : List UInt64) (hs : sigma.length ≤ blockWords) :
    duplexPayloadBytes (padBlock sigma) = some (wordsBytes sigma) := by
  obtain ⟨h80, hlast⟩ := lastNonzero135_padBlock sigma hs
  unfold duplexPayloadBytes
  rw [h80, hlast]
  have h128 : 8 * sigma.length ≤ 128 := by unfold blockWords at hs; omega
  have hmod : (8 * sigma.length) % 8 = 0 := by omega
  simp only [beq_self_eq_true, domain, hmod, h128, decide_true, Bool.and_self, ↓reduceIte]
  unfold padBlock
  rw [List.append_assoc, List.append_assoc, List.take_left' (wordsBytes_length sigma)]

/-- At most two `db`-byte preimage targets associated with a prior edge `e`:
* if `e.1` is a `0x1B` Merkle node input (`capacity = 0`, `lastNonzero135 = (2*db+24, 0x1B)`),
  its two `db`-byte children;
* else if `e.1` decodes as a `0x30` duplex block against `l`, its first `db` bytes (stage roots)
  and the last `db` bytes of `prevPayload ++ curPayload` (the aligned statement root). -/
def extraTargets (db : Nat) (l : Log) (e : S × S) : List Bytes :=
  let bx := output e.1
  if capacity e.1 == zeroCapacity && bx[135]? == some 0x80 &&
      lastNonzero135 bx == some (2 * db + 24, 0x1B) then
    [bx.take db, (bx.drop db).take db]
  else
    match rawBlockOf l e.1 with
    | none => []
    | some (bs, prev?) =>
      match duplexPayloadBytes bs with
      | none => []
      | some cur =>
        let prevBytes := match prev? with
          | none => []
          | some ep =>
            match rawBlockOf l ep.1 with
            | some (pbs, _) => (duplexPayloadBytes pbs).getD []
            | none => []
        let combined := prevBytes ++ cur
        [cur.take db, combined.drop (combined.length - db)]

theorem extraTargets_length_le (db : Nat) (l : Log) (e : S × S) :
    (extraTargets db l e).length ≤ 2 := by
  unfold extraTargets
  dsimp only
  split
  · simp
  · split
    · simp
    · split
      · simp
      · simp

/-- All `db`-byte targets drawn from prior log `l` and current forward input `x`: each prior edge's
output digest plus at most two preimage targets, plus at most two targets from `x` itself
(`≤ 3 * l.length + 2` total, so `≤ 3 * T` whenever `l.length < T`). -/
def digestTargets (db : Nat) (l : Log) (x : S) : List Bytes :=
  extraTargets db l (x, x) ++ l.flatMap fun e => (output e.2).take db :: extraTargets db l e

theorem digestTargets_length_le (db : Nat) (l : Log) (x : S) :
    (digestTargets db l x).length ≤ 3 * l.length + 2 := by
  unfold digestTargets
  rw [List.length_append]
  have hx := extraTargets_length_le db l (x, x)
  have hmap : ∀ l' : Log, ∀ ys : Log,
      (ys.flatMap fun a => (output a.2).take db :: extraTargets db l' a).length ≤ 3 * ys.length := by
    intro l' ys
    induction ys with
    | nil => simp
    | cons a ys ih' =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have he := extraTargets_length_le db l' a
      omega
  have hl := hmap l l
  omega

/-- Forward digest collision or preimage hit against `digestTargets db l x`. -/
def digestPreimageHit (db : Nat) (l : Log) (b : Bool) (x s : S) : Bool :=
  if b then false else (digestTargets db l x).any fun d => (output s).take db == d

/-- Combined local bad test on a fresh permutation query: capacity coincidence (either direction)
or forward digest/preimage hit against prior edges and current input. -/
def badTest (db : Nat) : Lazy.Test :=
  fun l b x y => capHit l x y || digestPreimageHit db l b x y

/-! ## Local and adaptive counts for `badTest`, and union with `charged_bound` -/

private theorem union_count' {α : Type} (xs : List α) (f g : α → Bool) :
    xs.countP (fun x => f x || g x) ≤ xs.countP f + xs.countP g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    cases f x <;> cases g x <;> simp <;> omega

private theorem any_count' {α : Type} (xs : List α) (f : α → S → Bool) (d : Nat)
    (h : ∀ a, allStates.countP (f a) ≤ d) :
    allStates.countP (fun s => xs.any (fun a => f a s)) ≤ xs.length * d := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.any_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length * d)]
    exact Nat.le_trans (union_count' allStates (f a) _) (Nat.add_le_add (h a) ih)

theorem badTest_count (db T : Nat) (hdb : db ≤ 48) (l : Log) (b : Bool) (x : S) (hl : l.length < T) :
    allStates.countP (badTest db l b x) ≤
      3 * T * 2 ^ (8 * (200 - db)) + 2 * T * 2 ^ 1088 := by
  have hc : allStates.countP (capHit l x) ≤ 2 * T * 2 ^ 1088 := by
    apply Nat.le_trans (any_count' (capTargets l x) (fun c s => capacity s == c) _ capacity_count)
    exact Nat.mul_le_mul_right _ (by simp [capTargets]; omega)
  have hd : allStates.countP (digestPreimageHit db l b x) ≤ 3 * T * 2 ^ (8 * (200 - db)) := by
    cases b
    · unfold digestPreimageHit
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Nat.le_trans (any_count' (digestTargets db l x)
        (fun dig s => (output s).take db == dig) (2 ^ (8 * (200 - db)))
        (fun dig => digest_count db (by omega) dig))
      exact Nat.mul_le_mul_right _ (Nat.le_trans (digestTargets_length_le db l x) (by omega))
    · unfold digestPreimageHit
      simp
  unfold badTest
  exact Nat.le_trans (union_count' allStates (capHit l x) (digestPreimageHit db l b x))
    (by rw [Nat.add_comm]; exact Nat.add_le_add hd hc)

/-- Combined local bad test with an optional fixed list of extra `db`-byte targets (e.g. `[o.root]`
during the verifier continuation after `A` outputs `o`). When `extra.length ≤ 1` and `l.length < T`,
the total target count is `≤ 3 * l.length + 3 ≤ 3 * T`. -/
def badTestWith (db : Nat) (extra : List Bytes) : Lazy.Test :=
  fun l b x y => capHit l x y ||
    (if b then false else (extra ++ digestTargets db l x).any fun d => (output y).take db == d)

theorem badTestWith_nil (db : Nat) : badTestWith db [] = badTest db := rfl

theorem badTestWith_count (db T : Nat) (hdb : db ≤ 48) (extra : List Bytes) (hex : extra.length ≤ 1)
    (l : Log) (b : Bool) (x : S) (hl : l.length < T) :
    allStates.countP (badTestWith db extra l b x) ≤
      3 * T * 2 ^ (8 * (200 - db)) + 2 * T * 2 ^ 1088 := by
  have hc : allStates.countP (capHit l x) ≤ 2 * T * 2 ^ 1088 := by
    apply Nat.le_trans (any_count' (capTargets l x) (fun c s => capacity s == c) _ capacity_count)
    exact Nat.mul_le_mul_right _ (by simp [capTargets]; omega)
  have hd : allStates.countP (fun y =>
      if b then false else (extra ++ digestTargets db l x).any fun d => (output y).take db == d) ≤
      3 * T * 2 ^ (8 * (200 - db)) := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply Nat.le_trans (any_count' (extra ++ digestTargets db l x)
        (fun dig s => (output s).take db == dig) (2 ^ (8 * (200 - db)))
        (fun dig => digest_count db (by omega) dig))
      have hlen : (extra ++ digestTargets db l x).length ≤ 3 * T := by
        rw [List.length_append]
        have := digestTargets_length_le db l x
        omega
      exact Nat.mul_le_mul_right _ hlen
    · simp
  unfold badTestWith
  exact Nat.le_trans (union_count' allStates (capHit l x) _)
    (by rw [Nat.add_comm]; exact Nat.add_le_add hd hc)

/-- Run `testA` on the strategy `A`'s queries, then `testC o` on the continuation `C o`'s queries
starting from the accumulated log. -/
noncomputable def hitAfter (testA : Test) (testC : Output → Test) (p pinv : S → S)
    (C : Continuation) : Strategy Output → Log → Bool
  | .done o, l => Lazy.hit (testC o) p pinv (C o) l
  | .fwd x k, l => charge testA l false x (p x) || hitAfter testA testC p pinv C (k (p x)) ((x, p x) :: l)
  | .inv y k, l => charge testA l true y (pinv y) || hitAfter testA testC p pinv C (k (pinv y)) ((pinv y, y) :: l)

private theorem count_union' {β : Type} (xs : List β) (f g : β → Bool) :
    xs.countP (fun a => f a || g a) ≤ xs.countP f + xs.countP g := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    cases f a <;> cases g a <;> simp <;> omega

theorem adaptive_hitAfter (testA : Test) (testC : Output → Test) (d T : Nat)
    (hA : ∀ (l : Log) b x, l.length < T → ¬ Seen l b x → allStates.countP (testA l b x) ≤ d)
    (hC : ∀ o (l : Log) b x, l.length < T → ¬ Seen l b x → allStates.countP (testC o l b x) ≤ d)
    (C : Continuation) (v : Nat) (hc : ∀ o, (C o).Within v)
    (q : Nat) (A : Strategy Output) (l : Log) (ha : A.Within q) (hl : l.length + (q + v) ≤ T) :
    (worlds l).countP (fun σ => hitAfter testA testC (ofOrdering σ) (ofOrderingInv σ) C A l) *
      allStates.length ≤ (q + v) * (d + T) * (worlds l).length := by
  induction q generalizing A l with
  | zero =>
    cases A with
    | done o =>
      rw [Nat.zero_add]
      exact Lazy.adaptive_count (testC o) d T (hC o) v (C o) l (hc o) (by omega)
    | fwd => exact False.elim ha
    | inv => exact False.elim ha
  | succ q ih =>
    have step (b : Bool) (x : S) (k : S → Strategy Output) (hk : ∀ y, (k y).Within q) :
        (worlds l).countP (fun σ =>
          charge testA l b x (answer b σ x) ||
          hitAfter testA testC (ofOrdering σ) (ofOrderingInv σ) C (k (answer b σ x))
            (edge b x (answer b σ x) :: l)) * allStates.length ≤
          (q + 1 + v) * (d + T) * (worlds l).length := by
      let now := fun σ => charge testA l b x (answer b σ x)
      let later := fun σ => hitAfter testA testC (ofOrdering σ) (ofOrderingInv σ) C
        (k (answer b σ x)) (edge b x (answer b σ x) :: l)
      apply Nat.le_trans (Nat.mul_le_mul_right _ (count_union' (worlds l) now later))
      rw [Nat.add_mul, show q + 1 + v = (q + v) + 1 by omega, Nat.succ_mul, Nat.add_mul,
        Nat.add_comm ((q + v) * (d + T) * _)]
      apply Nat.add_le_add
      · by_cases seen : Seen l b x
        · simp [now, charge, seen]
        · simp only [now, charge, seen, ↓reduceIte]
          exact Nat.le_trans (fresh_count l b x seen (testA l b x)) (Nat.mul_le_mul_right _
            (Nat.add_le_add (hA l b x (by omega) seen) (by omega)))
      · apply continuations l b x later
        intro y
        have eq : (worlds (edge b x y :: l)).countP later =
            (worlds (edge b x y :: l)).countP fun σ =>
              hitAfter testA testC (ofOrdering σ) (ofOrderingInv σ) C (k y) (edge b x y :: l) := by
          apply List.countP_congr
          intro σ hσ
          have h := (edge_iff (mem_worlds.mp hσ).1 b x y).mp ((mem_worlds.mp hσ).2 _ List.mem_cons_self)
          simp only [later, h]
        rw [eq]
        exact ih (k y) _ (hk y) (by rw [List.length_cons]; omega)
    cases A with
    | done o =>
      have h0 := Lazy.adaptive_count (testC o) d T (hC o) v (C o) l (hc o) (by omega)
      exact Nat.le_trans h0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    | fwd x k => exact step false x k ha
    | inv x k => exact step true x k ha

/-- The combined bad event over `finish C A`, checking `badTest db` during `A` and additionally
forbidding fresh forward preimages of `o.root` during `C o`. -/
noncomputable def badAfter (db : Nat) (p pinv : S → S) (C : Continuation) (A : Strategy Output) : Bool :=
  hitAfter (badTest db) (fun o => badTestWith db [o.root]) p pinv C A []

theorem permFrac_badAfter (db Q V : Nat) (hdb : db ≤ 48) (C : Continuation) (A : Strategy Output)
    (ha : A.Within Q) (hc : ∀ o, (C o).Within V) :
    let T := Q + V
    permFrac (fun p pinv => badAfter db p pinv C A = true) ≤
      Frac.ofDiv (T * (3 * T * 2 ^ (8 * (200 - db)) + 2 * T * 2 ^ 1088 + T)) (2 ^ 1600) := by
  intro T
  have h := adaptive_hitAfter (badTest db) (fun o => badTestWith db [o.root])
    (3 * T * 2 ^ (8 * (200 - db)) + 2 * T * 2 ^ 1088) T
    (fun l b x hl _ => badTest_count db T hdb l b x hl)
    (fun o l b x hl _ => badTestWith_count db T hdb [o.root] (by simp) l b x hl)
    C V hc Q A [] ha (by simp [T])
  rw [worlds_nil, allStates_length] at h
  have lift (ws : List World) (hw : 0 < ws.length) (f g : World → Bool)
      (eq : ∀ σ, f σ = true ↔ g σ = true)
      (bound : ws.countP g * 2 ^ 1600 ≤
        T * (3 * T * 2 ^ (8 * (200 - db)) + 2 * T * 2 ^ 1088 + T) * ws.length) :
      Frac.ofDiv (ws.countP f) ws.length ≤
        Frac.ofDiv (T * (3 * T * 2 ^ (8 * (200 - db)) + 2 * T * 2 ^ 1088 + T)) (2 ^ 1600) := by
    rw [List.countP_congr (fun σ _ => eq σ), Frac.ofDiv, Frac.ofDiv,
      dite_eq_left hw, dite_eq_left (Nat.two_pow_pos 1600)]
    exact bound
  unfold permFrac
  exact lift _ (orderings_pos allStates) _
    (fun σ => hitAfter (badTest db) (fun o => badTestWith db [o.root])
      (ofOrdering σ) (ofOrderingInv σ) C A [])
    (fun _ => iff_of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))) h

/-- `badAfter = false` implies both `Lazy.hit (badTest db)` is false on the whole `finish C A`
AND `Lazy.hit (badTestWith db [o.root])` is false on `C o` starting from `A`'s log! -/
theorem hit_badTest_of_badAfter_aux (db : Nat) (p pinv : S → S) (C : Continuation) :
    ∀ (A : Strategy Output) (l : Log),
      hitAfter (badTest db) (fun o => badTestWith db [o.root]) p pinv C A l = false →
      Lazy.hit (badTest db) p pinv (finish C A) l = false ∧
      Lazy.hit (badTestWith db [(A.run p pinv).1.root]) p pinv (C (A.run p pinv).1)
        ((A.run p pinv).2.reverse ++ l) = false
  | .done o, l, h => by
    simp only [hitAfter, finish, Strategy.run, List.reverse_nil, List.nil_append] at h ⊢
    refine ⟨?_, h⟩
    have mono : ∀ (D : Strategy Output) (m : Log),
        Lazy.hit (badTestWith db [o.root]) p pinv D m = false →
        Lazy.hit (badTest db) p pinv D m = false := by
      intro D
      induction D with
      | done => intro _ _; rfl
      | fwd x k ih =>
        intro m hm
        simp only [Lazy.hit, Bool.or_eq_false_iff] at hm ⊢
        refine ⟨?_, ih _ _ hm.2⟩
        have h1 := hm.1
        unfold charge at h1 ⊢
        split at h1
        · rename_i hs; rw [ite_eq_left hs]
        · rename_i hs
          rw [ite_eq_right hs]
          simp only [badTestWith, badTest, digestPreimageHit, Bool.or_eq_false_iff,
            Bool.false_eq_true, ↓reduceIte, List.any_append] at h1 ⊢
          exact ⟨h1.1, h1.2.2⟩
      | inv y k ih =>
        intro m hm
        simp only [Lazy.hit, Bool.or_eq_false_iff] at hm ⊢
        refine ⟨?_, ih _ _ hm.2⟩
        have h1 := hm.1
        unfold charge at h1 ⊢
        split at h1
        · rename_i hs; rw [ite_eq_left hs]
        · rename_i hs
          rw [ite_eq_right hs]
          simp only [badTestWith, badTest, digestPreimageHit, Bool.or_eq_false_iff,
            ↓reduceIte] at h1 ⊢
          exact h1
    exact mono (C o) l h
  | .fwd x k, l, h => by
    simp only [hitAfter, finish, Strategy.run, Lazy.hit, Bool.or_eq_false_iff] at h ⊢
    have ih := hit_badTest_of_badAfter_aux db p pinv C (k (p x)) ((x, p x) :: l) h.2
    refine ⟨⟨h.1, ih.1⟩, ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using ih.2
  | .inv y k, l, h => by
    simp only [hitAfter, finish, Strategy.run, Lazy.hit, Bool.or_eq_false_iff] at h ⊢
    have ih := hit_badTest_of_badAfter_aux db p pinv C (k (pinv y)) ((pinv y, y) :: l) h.2
    refine ⟨⟨h.1, ih.1⟩, ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using ih.2

theorem hit_badTest_of_badAfter (db : Nat) (p pinv : S → S) (C : Continuation) (A : Strategy Output)
    (h : badAfter db p pinv C A = false) :
    Lazy.hit (badTest db) p pinv (finish C A) [] = false ∧
    Lazy.hit (badTestWith db [(A.run p pinv).1.root]) p pinv (C (A.run p pinv).1)
      (A.run p pinv).2.reverse = false := by
  have h0 := hit_badTest_of_badAfter_aux db p pinv C A [] h
  simp only [List.append_nil] at h0
  exact h0

/-- Adaptive probability bound on `Lazy.hit (badTest db)` for any `T`-query strategy. -/
theorem permFrac_badTest {α : Type} (db T : Nat) (hdb : db ≤ 48) (B : Strategy α) (hB : B.Within T) :
    permFrac (fun p pinv => Lazy.hit (badTest db) p pinv B [] = true) ≤
      Frac.ofDiv (T * (3 * T * 2 ^ (8 * (200 - db)) + 2 * T * 2 ^ 1088 + T)) (2 ^ 1600) :=
  Lazy.permFrac_hit (badTest db) _ T (fun l b x hl _ => badTest_count db T hdb l b x hl) B hB

private theorem combined_cost_fits (a k T db : Nat) (hdb : db ≤ 48)
    (ha : a ≤ T) (hk : k ≤ T) (ht : T < 2 ^ (8 * db)) :
    (a * (2 * k * (T + k)) + T * (3 * T * 2 ^ (8 * (200 - db)) + 2 * T * 2 ^ 1088 + T)) *
      2 ^ (8 * db) ≤ 4 * T ^ 2 * 2 ^ 1600 := by
  let H := 2 ^ (8 * db)
  have hH_le : H ≤ 2 ^ 384 := Nat.pow_le_pow_right (by decide) (by omega)
  have hH_mul : 2 ^ (8 * (200 - db)) * H = 2 ^ 1600 := by
    show 2 ^ (8 * (200 - db)) * 2 ^ (8 * db) = 2 ^ 1600
    rw [← Nat.pow_add, show 8 * (200 - db) + 8 * db = 1600 by omega]
  have h1 : a * (2 * k * (T + k)) * H ≤ 4 * T ^ 2 * 2 ^ 768 := by
    have hle1 : a * (2 * k * (T + k)) * H ≤ T * (2 * k * (T + T)) * H :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul ha (Nat.mul_le_mul_left _ (Nat.add_le_add_left hk _)))
    have hrew : T * (2 * k * (T + T)) * H = 4 * T ^ 2 * (k * H) := by
      rw [← Nat.two_mul, Nat.pow_two, show 4 = 2 * 2 by decide]; ac_rfl
    have hkH : k * H ≤ 2 ^ 768 := by
      have hk_lt : k ≤ H := Nat.le_trans hk (Nat.le_of_lt ht)
      exact Nat.le_trans (Nat.mul_le_mul hk_lt (Nat.le_refl H))
        (Nat.le_trans (Nat.mul_le_mul hH_le hH_le) (by rw [← Nat.pow_add]; exact Nat.le_refl _))
    exact Nat.le_trans hle1 (hrew ▸ Nat.mul_le_mul_left _ hkH)
  have h2 : T * (3 * T * 2 ^ (8 * (200 - db))) * H = 3 * T ^ 2 * 2 ^ 1600 := by
    rw [Nat.pow_two]
    calc
      T * (3 * T * 2 ^ (8 * (200 - db))) * H = 3 * (T * T) * (2 ^ (8 * (200 - db)) * H) := by ac_rfl
      _ = 3 * (T * T) * 2 ^ 1600 := by rw [hH_mul]
  have h3 : T * (2 * T * 2 ^ 1088) * H ≤ 2 * T ^ 2 * 2 ^ 1472 := by
    rw [Nat.pow_two]
    calc
      T * (2 * T * 2 ^ 1088) * H = 2 * (T * T) * (2 ^ 1088 * H) := by ac_rfl
      _ ≤ 2 * (T * T) * (2 ^ 1088 * 2 ^ 384) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hH_le)
      _ = 2 * (T * T) * 2 ^ 1472 := by rw [← Nat.pow_add]
  have h4 : T * T * H ≤ T ^ 2 * 2 ^ 384 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ hH_le
  have hsmall : 4 * 2 ^ 768 + 2 * 2 ^ 1472 + 2 ^ 384 ≤ 2 ^ 1600 := by
    have ha' : 4 * 2 ^ 768 ≤ 2 ^ 1472 := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    have hb' : 2 ^ 384 ≤ 2 ^ 1472 := Nat.pow_le_pow_right (by decide) (by decide)
    have hc' : 4 * 2 ^ 1472 ≤ 2 ^ 1600 := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have hsplit : (a * (2 * k * (T + k)) + T * (3 * T * 2 ^ (8 * (200 - db)) + 2 * T * 2 ^ 1088 + T)) * H =
      T * (3 * T * 2 ^ (8 * (200 - db))) * H +
      (a * (2 * k * (T + k)) * H + (T * (2 * T * 2 ^ 1088) * H + T * T * H)) := by
    simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
  change (a * (2 * k * (T + k)) + T * (3 * T * 2 ^ (8 * (200 - db)) + 2 * T * 2 ^ 1088 + T)) * H ≤ _
  rw [hsplit, h2]
  have htail : a * (2 * k * (T + k)) * H + (T * (2 * T * 2 ^ 1088) * H + T * T * H) ≤
      T ^ 2 * 2 ^ 1600 := by
    calc
      _ ≤ 4 * T ^ 2 * 2 ^ 768 + (2 * T ^ 2 * 2 ^ 1472 + T ^ 2 * 2 ^ 384) :=
        Nat.add_le_add h1 (Nat.add_le_add h3 h4)
      _ = T ^ 2 * (4 * 2 ^ 768 + 2 * 2 ^ 1472 + 2 ^ 384) := by
        simp only [Nat.mul_add]; ac_rfl
      _ ≤ T ^ 2 * 2 ^ 1600 := Nat.mul_le_mul_left _ hsmall
  have h4eq : 4 * T ^ 2 * 2 ^ 1600 = 3 * T ^ 2 * 2 ^ 1600 + T ^ 2 * 2 ^ 1600 := by
    rw [show (4 : Nat) = 3 + 1 by decide, Nat.add_mul, Nat.one_mul, Nat.add_mul]
  rw [h4eq]
  exact Nat.add_le_add_left htail _

private theorem combine_charged_and_bad (a m C T N H : Nat) (e : Frac) (hN : 0 < N) (hH : 0 < H)
    (h : (a * m + C) * H ≤ 4 * T ^ 2 * N) :
    (⟨a * (e.num * N + m * e.den), e.den * N, Nat.mul_pos e.pos hN⟩ : Frac) +
      Frac.ofDiv C N ≤
      (⟨a, 1, Nat.one_pos⟩ : Frac) * e + ⟨4 * T ^ 2, H, hH⟩ := by
  rw [Frac.ofDiv, dite_eq_left hN]
  change (a * (e.num * N + m * e.den) * N + C * (e.den * N)) * (1 * e.den * H) ≤
    (a * e.num * H + 4 * T ^ 2 * (1 * e.den)) * (e.den * N * N)
  rw [Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have hleft : a * (e.num * N) * N * (e.den * H) = a * e.num * H * (e.den * N * N) := by ac_rfl
  rw [hleft, Nat.add_assoc]
  apply Nat.add_le_add_left
  calc
    a * (m * e.den) * N * (e.den * H) + C * (e.den * N) * (e.den * H) =
        (a * m + C) * H * (e.den * e.den * N) := by
      simp only [Nat.add_mul]; ac_rfl
    _ ≤ 4 * T ^ 2 * N * (e.den * e.den * N) := Nat.mul_le_mul_right _ h
    _ = 4 * T ^ 2 * e.den * (e.den * N * N) := by ac_rfl

/-- General union bound charging both `charged` (with `a` routed attempts) and `Lazy.hit (badTest db)`
(over `T` total calls), fitting inside `a * maxErr + 4 T^2 / 2^(8 db)` whenever `a ≤ T` and
`blocks r.queries ≤ T`. -/
theorem charged_or_bad_bound (r : Row) (shape : r.shapeOk = true) (St : StateFn)
    (err : Nat → Frac) (hr : RbrPremises r St err) (route : Route)
    (T a : Nat) (B : Strategy Output)
    (within : B.Within T) (fit : Fits route B [] a)
    (ha : a ≤ T) (hk : blocks r.queries ≤ T) :
    permFrac (fun p pinv =>
      charged r St route p pinv B [] = true ∨
      Lazy.hit (badTest r.target.digestBytes) p pinv B [] = true) ≤
    ⟨a, 1, Nat.one_pos⟩ * maxErr err (OpeningIop.openRounds r) +
      ⟨4 * T ^ 2, 2 ^ (8 * r.target.digestBytes), Nat.two_pow_pos _⟩ := by
  let db := r.target.digestBytes
  have hdb : db ≤ 48 := by unfold db; cases r.target <;> decide
  by_cases small : T < 2 ^ (8 * db)
  · have hunion : permFrac (fun p pinv =>
        charged r St route p pinv B [] = true ∨
        Lazy.hit (badTest db) p pinv B [] = true) ≤
        permFrac (fun p pinv => charged r St route p pinv B [] = true) +
        permFrac (fun p pinv => Lazy.hit (badTest db) p pinv B [] = true) := by
      unfold permFrac
      apply fraction_union _ (orderings_pos _)
      intro σ h
      have dec (P : Prop) : (@decide P (Classical.propDecidable P) = true) = P :=
        @decide_eq_true_eq _ (Classical.propDecidable _)
      rw [dec] at h
      rw [Bool.or_eq_true, dec, dec]
      exact h
    refine Frac.le_trans hunion (Frac.le_trans (Frac.add_le_add
      (charged_bound r (bits_le r shape) St err hr route T a B within fit)
      (permFrac_badTest db T hdb B within)) ?_)
    exact combine_charged_and_bad a (refillCost r T) _ T (2 ^ 1600) (2 ^ (8 * db))
      (maxErr err (OpeningIop.openRounds r)) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      (combined_cost_fits a (blocks r.queries) T db hdb ha hk small)
  · apply Frac.le_trans (b := (1 : Frac)) (by unfold permFrac; exact ofDiv_le_one _ _ List.countP_le_length)
    apply Frac.le_trans _ (Dsig.Spine.frac_le_add_right _ _)
    change 1 * 2 ^ (8 * db) ≤ 4 * T ^ 2 * 1
    have ht : 0 < T := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_of_not_lt small)
    have hsq : T ≤ T ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ ht
    omega

/-- Exact `fsBound` version charging both `charged` and `Lazy.hit (badTest db)` together,
with zero extra collision loss beyond `fsBound r Q err pre`. -/
theorem charged_or_bad_fsBound (r : Row) (shape : r.shapeOk = true) (St : StateFn)
    (err : Nat → Frac) (hr : RbrPremises r St err) (route : Route)
    (Q pre : Nat) (B : Strategy Output)
    (within : B.Within (Q + verifierCalls r + pre))
    (fit : Fits route B [] (Q + OpeningIop.openRounds r)) :
    permFrac (fun p pinv =>
      charged r St route p pinv B [] = true ∨
      Lazy.hit (badTest r.target.digestBytes) p pinv B [] = true) ≤
    fsBound r Q err pre := by
  have ha : Q + OpeningIop.openRounds r ≤ Q + verifierCalls r + pre := by
    have hl : Dsig.Spine.BinPcsVerify.wordVars r = r.bitVars - 6 := rfl
    unfold Row.shapeOk at shape
    simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
    unfold OpeningIop.openRounds verifierCalls
    omega
  have hk : blocks r.queries ≤ Q + verifierCalls r + pre := by unfold blocks verifierCalls; omega
  exact charged_or_bad_bound r shape St err hr route (Q + verifierCalls r + pre)
    (Q + OpeningIop.openRounds r) B within fit ha hk

/-- Exact `fsBound` version charging both `charged` (on `finish C A`) and `badAfter` (including
the direct `o.root` preimage guard during `C o`), with zero extra collision loss! -/
theorem charged_or_badAfter_fsBound (r : Row) (shape : r.shapeOk = true) (St : StateFn)
    (err : Nat → Frac) (hr : RbrPremises r St err) (route : Route)
    (Q pre : Nat) (A : Strategy Output) (C : Continuation)
    (ha : A.Within Q) (hc : ∀ o, (C o).Within (verifierCalls r + pre))
    (fit : Fits route (finish C A) [] (Q + OpeningIop.openRounds r)) :
    permFrac (fun p pinv =>
      charged r St route p pinv (finish C A) [] = true ∨
      badAfter r.target.digestBytes p pinv C A = true) ≤
    fsBound r Q err pre := by
  let db := r.target.digestBytes
  let T := Q + (verifierCalls r + pre)
  have hT : T = Q + verifierCalls r + pre := by omega
  have hdb : db ≤ 48 := by unfold db; cases r.target <;> decide
  have within : (finish C A).Within T := finish_within C A Q (verifierCalls r + pre) ha hc
  by_cases small : T < 2 ^ (8 * db)
  · have hunion : permFrac (fun p pinv =>
        charged r St route p pinv (finish C A) [] = true ∨
        badAfter db p pinv C A = true) ≤
        permFrac (fun p pinv => charged r St route p pinv (finish C A) [] = true) +
        permFrac (fun p pinv => badAfter db p pinv C A = true) := by
      unfold permFrac
      apply fraction_union _ (orderings_pos _)
      intro σ h
      have dec (P : Prop) : (@decide P (Classical.propDecidable P) = true) = P :=
        @decide_eq_true_eq _ (Classical.propDecidable _)
      rw [dec] at h
      rw [Bool.or_eq_true, dec, dec]
      exact h
    have ha_le : Q + OpeningIop.openRounds r ≤ T := by
      have hl : Dsig.Spine.BinPcsVerify.wordVars r = r.bitVars - 6 := rfl
      unfold Row.shapeOk at shape
      simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
      unfold T OpeningIop.openRounds verifierCalls
      omega
    have hk_le : blocks r.queries ≤ T := by unfold T blocks verifierCalls; omega
    refine Frac.le_trans hunion (Frac.le_trans (Frac.add_le_add
      (charged_bound r (bits_le r shape) St err hr route T (Q + OpeningIop.openRounds r) (finish C A) within fit)
      (permFrac_badAfter db Q (verifierCalls r + pre) hdb C A ha hc)) ?_)
    have hfin := combine_charged_and_bad (Q + OpeningIop.openRounds r) (refillCost r T) _ T (2 ^ 1600) (2 ^ (8 * db))
      (maxErr err (OpeningIop.openRounds r)) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      (combined_cost_fits (Q + OpeningIop.openRounds r) (blocks r.queries) T db hdb ha_le hk_le small)
    refine Frac.le_trans hfin ?_
    unfold fsBound
    rw [hT]
    exact Frac.le_refl _
  · apply Frac.le_trans (b := (1 : Frac)) (by unfold permFrac; exact ofDiv_le_one _ _ List.countP_le_length)
    apply Frac.le_trans _ (Dsig.Spine.frac_le_add_right _ _)
    change 1 * 2 ^ (8 * db) ≤ 4 * (Q + verifierCalls r + pre) ^ 2 * 1
    rw [← hT]
    have ht : 0 < T := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_of_not_lt small)
    have hsq : T ≤ T ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ ht
    omega

/-! ## Deterministic consequences of `¬ Lazy.hit (badTest db)` on a permutation world -/

section NoBad

variable {α : Type} (db : Nat) (p pinv : S → S) (B : Strategy α)

/-- Helper: `capHit l x y = false` implies `capacity y` differs from `zeroCapacity`, `capacity x`,
and both endpoint capacities of every entry in `l`. -/
theorem not_capHit_facts {l : Log} {x y : S} (h : capHit l x y = false) :
    capacity y ≠ zeroCapacity ∧ capacity y ≠ capacity x ∧
    (∀ e ∈ l, capacity y ≠ capacity e.1 ∧ capacity y ≠ capacity e.2) := by
  simp only [capHit, capTargets, List.any_eq_false, List.mem_cons, List.mem_append, List.mem_map,
    beq_eq_false_iff_ne, Bool.not_eq_true] at h
  refine ⟨h zeroCapacity (.inl rfl), h (capacity x) (.inr (.inl rfl)), fun e he => ⟨?_, ?_⟩⟩
  · exact h (capacity e.1) (.inr (.inr (.inl ⟨e, he, rfl⟩)))
  · exact h (capacity e.2) (.inr (.inr (.inr ⟨e, he, rfl⟩)))

/-- Helper: `digestPreimageHit db l false x y = false` implies `(output y).take db` differs from
every target in `digestTargets db l x` (both current input `x` and prior edges in `l`). -/
theorem not_digestPreimageHit_facts {l : Log} {x y : S}
    (h : digestPreimageHit db l false x y = false) :
    (∀ d ∈ extraTargets db l (x, x), (output y).take db ≠ d) ∧
    (∀ e ∈ l, (output y).take db ≠ (output e.2).take db ∧
      ∀ d ∈ extraTargets db l e, (output y).take db ≠ d) := by
  simp only [digestPreimageHit, Bool.false_eq_true, ↓reduceIte, List.any_eq_false,
    beq_eq_false_iff_ne, Bool.not_eq_true, digestTargets, List.mem_append,
    List.mem_flatMap, List.mem_cons] at h
  refine ⟨fun d hd => h d (.inl hd), fun e he => ⟨?_, ?_⟩⟩
  · exact h ((output e.2).take db) (.inr ⟨e, he, .inl rfl⟩)
  · intro d hd
    exact h d (.inr ⟨e, he, .inr hd⟩)

/-- Convenience: unpack `badTest` at the birth of `u`. -/
theorem birth_no_cap_digest (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    {u : S} (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u) :
    let L := (B.run p pinv).2
    let ts := steps p pinv B
    let k := birth L u
    have hkL : k < L.length := birth_lt hu
    have hk : k < ts.length := by rw [steps_length]; exact hkL
    let t := ts[k]'hk
    let lk := (L.take k).reverse
    edge t.1 t.2.1 t.2.2 = (u, p u) ∧ ¬ Seen lk t.1 t.2.1 ∧
    capHit lk t.2.1 t.2.2 = false ∧ digestPreimageHit db lk t.1 t.2.1 t.2.2 = false := by
  intro L ts k hkL hk t lk
  obtain ⟨hedge, hfresh, hbt⟩ := birth_fresh (badTest db) p pinv hleft hright B hnobad hu
  simp only [badTest, Bool.or_eq_false_iff] at hbt
  exact ⟨hedge, hfresh, hbt.1, hbt.2⟩

/-- **Base of any chain:** an entry whose input has `zeroCapacity` MUST be forward-born. -/
theorem zeroCap_fwd_born (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    {u : S} (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u)
    (hzero : capacity u = zeroCapacity) :
    let k := birth (B.run p pinv).2 u
    ((steps p pinv B)[k]'(by rw [steps_length]; exact birth_lt hu)).1 = false := by
  intro k
  obtain ⟨hedge, _, hcap, _⟩ := birth_no_cap_digest db p pinv B hleft hright hnobad hu
  have hnc := (not_capHit_facts hcap).1
  cases hb : ((steps p pinv B)[k]'(by rw [steps_length]; exact birth_lt hu)).1
  · rfl
  · change edge ((steps p pinv B)[k]'(by rw [steps_length]; exact birth_lt hu)).1 _ _ = (u, p u) at hedge
    rw [hb] at hedge
    simp only [edge, ↓reduceIte, Prod.mk.injEq] at hedge
    exact absurd (hedge.1.symm ▸ hzero) hnc

private theorem birth_eq_imp_eq {L : Log} {u v : S}
    (hu : ∃ e ∈ L, e.1 = u) (hv : ∃ e ∈ L, e.1 = v) (heq : birth L u = birth L v) : u = v := by
  have h1 := birth_fst hu
  have h2 := birth_fst hv
  have hget : ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i = j → L[i]'hi = L[j]'hj := by
    intro i j hi hj h; subst h; rfl
  rw [← h1, ← h2]
  exact congrArg Prod.fst (hget _ _ (birth_lt hu) (birth_lt hv) heq)

/-- **Step of any chain:** if `u` is forward-born and `v` in `L` has `capacity v = capacity (p u)`,
then `v` is born strictly AFTER `u` and is ALSO forward-born! -/
theorem chain_step_fwd (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    {u v : S}
    (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u) (hv : ∃ e ∈ (B.run p pinv).2, e.1 = v)
    (hufwd : ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false)
    (hlink : capacity v = capacity (p u)) :
    birth (B.run p pinv).2 u < birth (B.run p pinv).2 v ∧
    ((steps p pinv B)[birth (B.run p pinv).2 v]'(by rw [steps_length]; exact birth_lt hv)).1 = false := by
  obtain ⟨hedgeU, _, hcapU, _⟩ := birth_no_cap_digest db p pinv B hleft hright hnobad hu
  obtain ⟨hedgeV, _, hcapV, _⟩ := birth_no_cap_digest db p pinv B hleft hright hnobad hv
  simp only [edge, hufwd, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hedgeU
  have hncU := not_capHit_facts hcapU
  have hlt : birth (B.run p pinv).2 u < birth (B.run p pinv).2 v := by
    apply Classical.byContradiction
    intro hge
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt' | heq
    · have hmem : (B.run p pinv).2[birth (B.run p pinv).2 v]'(birth_lt hv) ∈
          ((B.run p pinv).2.take (birth (B.run p pinv).2 u)).reverse := by
        rw [List.mem_reverse]
        exact List.mem_iff_getElem.mpr ⟨birth (B.run p pinv).2 v,
          by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hlt', birth_lt hv⟩,
          by rw [List.getElem_take]⟩
      have hbad := (hncU.2.2 _ hmem).1
      rw [birth_fst hv, hedgeU.2, hlink] at hbad
      exact hbad rfl
    · have huv : u = v := birth_eq_imp_eq hu hv heq.symm
      have hbad := hncU.2.1
      rw [hedgeU.1, hedgeU.2, ← hlink, ← huv] at hbad
      exact hbad rfl
  refine ⟨hlt, ?_⟩
  cases hbv : ((steps p pinv B)[birth (B.run p pinv).2 v]'(by rw [steps_length]; exact birth_lt hv)).1
  · rfl
  · change edge ((steps p pinv B)[birth (B.run p pinv).2 v]'(by rw [steps_length]; exact birth_lt hv)).1 _ _ = (v, p v) at hedgeV
    rw [hbv] at hedgeV
    simp only [edge, ↓reduceIte, Prod.mk.injEq] at hedgeV
    have hmemU : (u, p u) ∈ ((B.run p pinv).2.take (birth (B.run p pinv).2 v)).reverse := by
      rw [List.mem_reverse]
      have hLu : (B.run p pinv).2[birth (B.run p pinv).2 u]'(birth_lt hu) = (u, p u) :=
        Prod.ext (birth_fst hu) ((run_edges_valid p pinv hright B _ (List.getElem_mem _)).trans
          (congrArg p (birth_fst hu)))
      exact List.mem_iff_getElem.mpr ⟨birth (B.run p pinv).2 u,
        by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hlt, birth_lt hu⟩,
        by rw [List.getElem_take, hLu]⟩
    have hbad := ((not_capHit_facts hcapV).2.2 _ hmemU).2
    rw [hedgeV.1, hlink] at hbad
    exact absurd rfl hbad

/-- No edge in `L` strictly before `birth L u` (for forward-born `u`) can share `capacity (p u)`. -/
theorem no_earlier_cap (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    {u : S} (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u)
    (hufwd : ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false)
    {j : Nat} (hj : j < birth (B.run p pinv).2 u) (hjL : j < (B.run p pinv).2.length) :
    capacity ((B.run p pinv).2[j]'hjL).2 ≠ capacity (p u) := by
  obtain ⟨hedgeU, _, hcapU, _⟩ := birth_no_cap_digest db p pinv B hleft hright hnobad hu
  simp only [edge, hufwd, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hedgeU
  have hmem : (B.run p pinv).2[j]'hjL ∈ ((B.run p pinv).2.take (birth (B.run p pinv).2 u)).reverse := by
    rw [List.mem_reverse]
    exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  have hbad := ((not_capHit_facts hcapU).2.2 _ hmem).2
  rw [hedgeU.2] at hbad
  exact fun heq => hbad heq.symm

/-- A forward-born entry's output capacity is never `zeroCapacity`. -/
theorem fwd_output_cap_ne_zero (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    {u : S} (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u)
    (hufwd : ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false) :
    capacity (p u) ≠ zeroCapacity := by
  obtain ⟨hedgeU, _, hcapU, _⟩ := birth_no_cap_digest db p pinv B hleft hright hnobad hu
  simp only [edge, hufwd, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hedgeU
  have hbad := (not_capHit_facts hcapU).1
  rw [hedgeU.2] at hbad
  exact hbad

/-- No edge in `L` strictly before `birth L u` (for forward-born `u`) can share `(output (p u)).take db`. -/
theorem no_earlier_digest (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    {u : S} (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u)
    (hufwd : ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false)
    {j : Nat} (hj : j < birth (B.run p pinv).2 u) (hjL : j < (B.run p pinv).2.length) :
    (output ((B.run p pinv).2[j]'hjL).2).take db ≠ (output (p u)).take db := by
  obtain ⟨hedgeU, _, _, hdigU⟩ := birth_no_cap_digest db p pinv B hleft hright hnobad hu
  simp only [edge, hufwd, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hedgeU
  rw [hufwd] at hdigU
  have hmem : (B.run p pinv).2[j]'hjL ∈ ((B.run p pinv).2.take (birth (B.run p pinv).2 u)).reverse := by
    rw [List.mem_reverse]
    exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  have hbad := ((not_digestPreimageHit_facts db hdigU).2 _ hmem).1
  rw [hedgeU.2] at hbad
  exact fun heq => hbad heq.symm

/-- For any forward-born `u`, `(output (p u)).take db` cannot equal any `extraTargets` of any edge
born strictly earlier than `u`. -/
theorem no_earlier_preimage (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    {u : S} (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u)
    (hufwd : ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false)
    {e : S × S} (he : e ∈ ((B.run p pinv).2.take (birth (B.run p pinv).2 u)).reverse)
    {d : Bytes} (hd : d ∈ extraTargets db ((B.run p pinv).2.take (birth (B.run p pinv).2 u)).reverse e) :
    (output (p u)).take db ≠ d := by
  obtain ⟨hedgeU, _, _, hdigU⟩ := birth_no_cap_digest db p pinv B hleft hright hnobad hu
  simp only [edge, hufwd, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hedgeU
  rw [hufwd] at hdigU
  have hbad := ((not_digestPreimageHit_facts db hdigU).2 e he).2 d hd
  rw [hedgeU.2] at hbad
  exact hbad

/-- For any forward-born `u`, `(output (p u)).take db` cannot equal any `extraTargets` of `u` itself. -/
theorem no_self_preimage (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    {u : S} (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u)
    (hufwd : ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false)
    {d : Bytes} (hd : d ∈ extraTargets db ((B.run p pinv).2.take (birth (B.run p pinv).2 u)).reverse (u, u)) :
    (output (p u)).take db ≠ d := by
  obtain ⟨hedgeU, _, _, hdigU⟩ := birth_no_cap_digest db p pinv B hleft hright hnobad hu
  simp only [edge, hufwd, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hedgeU
  rw [hufwd, hedgeU.1] at hdigU
  have hbad := (not_digestPreimageHit_facts db hdigU).1 d hd
  rw [hedgeU.2] at hbad
  exact hbad

/-- Generic `List.find?` characterization: if `P (xs[k]) = true` and `P (xs[j]) = false` for all
`j < k`, then `xs.find? P = some (xs[k])`. -/
theorem find?_eq_getElem_of_first {β : Type} (P : β → Bool) :
    ∀ (xs : List β) (k : Nat) (hk : k < xs.length),
      P (xs[k]'hk) = true →
      (∀ j (hj : j < k), P (xs[j]'(Nat.lt_trans hj hk)) = false) →
      xs.find? P = some (xs[k]'hk)
  | [], _, hk, _, _ => by simp at hk
  | a :: xs, 0, _, hP, _ => by
    simp only [List.getElem_cons_zero] at hP ⊢
    exact List.find?_cons_of_pos hP
  | a :: xs, k + 1, hk, hP, hlt => by
    have ha : P a = false := hlt 0 (Nat.zero_lt_succ k)
    rw [List.find?_cons_of_neg (by simp [ha])]
    exact find?_eq_getElem_of_first P xs k (by simp at hk; omega) hP
      (fun j hj => hlt (j + 1) (Nat.succ_lt_succ hj))

/-- In any chronological prefix `L.take n` containing `birth L u`, `find?` by output capacity
returns `some (u, p u)` for forward-born `u`. -/
theorem find?_cap_prefix (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    {u : S} (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u)
    (hufwd : ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false)
    (n : Nat) (hn : birth (B.run p pinv).2 u < n) :
    ((B.run p pinv).2.take n).find? (fun e => capacity e.2 == capacity (p u)) = some (u, p u) := by
  let L := (B.run p pinv).2
  let k := birth L u
  have hkL : k < L.length := birth_lt hu
  have hkn : k < (L.take n).length := by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hn, hkL⟩
  have hget : (L.take n)[k]'hkn = (u, p u) := by
    rw [List.getElem_take]
    exact Prod.ext (birth_fst hu) ((run_edges_valid p pinv hright B _ (List.getElem_mem hkL)).trans
      (congrArg p (birth_fst hu)))
  have hf := find?_eq_getElem_of_first (fun e : S × S => capacity e.2 == capacity (p u))
    (L.take n) k hkn (by rw [hget]; simp) (fun j hj => by
      rw [List.getElem_take, beq_eq_false_iff_ne]
      exact no_earlier_cap db p pinv B hleft hright hnobad hu hufwd hj (Nat.lt_trans hj hkL))
  rw [hget] at hf
  exact hf

/-- In any chronological prefix `L.take n` containing `birth L u`, `find?` by `db`-byte output
digest returns `some (u, p u)` for forward-born `u`. -/
theorem find?_digest_prefix (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    {u : S} (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u)
    (hufwd : ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false)
    (n : Nat) (hn : birth (B.run p pinv).2 u < n) :
    ((B.run p pinv).2.take n).find? (fun e => (output e.2).take db == (output (p u)).take db) =
      some (u, p u) := by
  let L := (B.run p pinv).2
  let k := birth L u
  have hkL : k < L.length := birth_lt hu
  have hkn : k < (L.take n).length := by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hn, hkL⟩
  have hget : (L.take n)[k]'hkn = (u, p u) := by
    rw [List.getElem_take]
    exact Prod.ext (birth_fst hu) ((run_edges_valid p pinv hright B _ (List.getElem_mem hkL)).trans
      (congrArg p (birth_fst hu)))
  have hf := find?_eq_getElem_of_first
    (fun e : S × S => (output e.2).take db == (output (p u)).take db)
    (L.take n) k hkn (by rw [hget]; simp) (fun j hj => by
      rw [List.getElem_take, beq_eq_false_iff_ne]
      exact no_earlier_digest db p pinv B hleft hright hnobad hu hufwd hj (Nat.lt_trans hj hkL))
  rw [hget] at hf
  exact hf

/-- Two forward-born entries in `L` with the same `db`-byte output digest must be equal. -/
theorem fwd_digest_inj (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    {u v : S}
    (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u) (hv : ∃ e ∈ (B.run p pinv).2, e.1 = v)
    (hufwd : ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false)
    (hvfwd : ((steps p pinv B)[birth (B.run p pinv).2 v]'(by rw [steps_length]; exact birth_lt hv)).1 = false)
    (hdig : (output (p u)).take db = (output (p v)).take db) : u = v := by
  rcases Nat.lt_trichotomy (birth (B.run p pinv).2 u) (birth (B.run p pinv).2 v) with hlt | heq | hgt
  · have h := no_earlier_digest db p pinv B hleft hright hnobad hv hvfwd hlt (birth_lt hu)
    have hsnd : ((B.run p pinv).2[birth (B.run p pinv).2 u]'(birth_lt hu)).2 = p u :=
      (run_edges_valid p pinv hright B _ (List.getElem_mem _)).trans (congrArg p (birth_fst hu))
    rw [hsnd] at h
    exact absurd hdig h
  · exact birth_eq_imp_eq hu hv heq
  · have h := no_earlier_digest db p pinv B hleft hright hnobad hu hufwd hgt (birth_lt hv)
    have hsnd : ((B.run p pinv).2[birth (B.run p pinv).2 v]'(birth_lt hv)).2 = p v :=
      (run_edges_valid p pinv hright B _ (List.getElem_mem _)).trans (congrArg p (birth_fst hv))
    rw [hsnd] at h
    exact absurd hdig.symm h

/-- No inverse-born entry can have a `chainBack` to `zeroCapacity` in any chronological prefix of `L`! -/
theorem chainBack_fwd_born (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false) :
    ∀ (n stepsBack : Nat) (x : S) (bs : List Bytes) (hx : ∃ e ∈ (B.run p pinv).2, e.1 = x),
      chainBack ((B.run p pinv).2.take n) stepsBack x = some bs →
      ((steps p pinv B)[birth (B.run p pinv).2 x]'(by rw [steps_length]; exact birth_lt hx)).1 = false
  | n, 0, x, bs, hx, hcb => by
    unfold chainBack at hcb
    split at hcb
    · rename_i hz
      exact zeroCap_fwd_born db p pinv B hleft hright hnobad hx (beq_iff_eq.mp hz)
    · cases hcb
  | n, stepsBack + 1, x, bs, hx, hcb => by
    unfold chainBack at hcb
    cases hf : ((B.run p pinv).2.take n).find? (fun e => capacity e.2 == capacity x) with
    | none => rw [hf] at hcb; cases hcb
    | some ep =>
      rw [hf] at hcb
      dsimp only at hcb
      cases hprev : chainBack ((B.run p pinv).2.take n) stepsBack ep.1 with
      | none => rw [hprev] at hcb; cases hcb
      | some bs' =>
        have hmem := List.mem_of_find?_eq_some hf
        have hmemL : ep ∈ (B.run p pinv).2 := List.mem_of_mem_take hmem
        have hep : ∃ e ∈ (B.run p pinv).2, e.1 = ep.1 := ⟨ep, hmemL, rfl⟩
        have hpfwd := chainBack_fwd_born hleft hright hnobad n stepsBack ep.1 bs' hep hprev
        have hcap : capacity x = capacity (p ep.1) := by
          have hp := of_decide_eq_true (by simpa using List.find?_some hf)
          have hvalid := run_edges_valid p pinv hright B ep hmemL
          rw [hvalid] at hp
          exact hp.symm
        exact (chain_step_fwd db p pinv B hleft hright hnobad hep hx hpfwd hcap).2

/-- `extraTargets` on any `0x1B` node call extracts its exact two `db`-byte children `[a, b]`. -/
theorem extraTargets_nodeIn (hdb : db ≤ 48) (l : Log) {tree lvl idx : Nat} {a b : Bytes}
    (ha : a.length = db) (hb : b.length = db) (y : S) :
    extraTargets db l (nodeIn tree lvl idx a b, y) = [a, b] := by
  obtain ⟨h80, hlast⟩ := lastNonzero135_nodeIn db tree lvl idx hdb a b ha hb
  have hcap := capacity_nodeIn db tree lvl idx hdb a b ha hb
  have hout := output_nodeIn db tree lvl idx hdb a b ha hb
  unfold extraTargets
  simp only [hcap, h80, hlast, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [hout, List.append_assoc, List.take_left' ha, List.drop_left' ha, List.take_left' hb]

/-- **Key prefix-closure lemma for node children:** if a `0x1B` node call `x` with `db`-byte
children `a, b` is in `L`, and a forward-born call `u` produces digest `a` or `b`,
then `u` MUST be born strictly BEFORE `x` (`birth L u < birth L x`)! -/
theorem node_child_birth_lt (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    (hdb : db ≤ 48) {tree lvl idx : Nat} {a b : Bytes}
    (ha : a.length = db) (hb : b.length = db)
    (hnode : ∃ e ∈ (B.run p pinv).2, e.1 = nodeIn tree lvl idx a b)
    {u : S} (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u)
    (hufwd : ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false)
    (hmatch : (output (p u)).take db = a ∨ (output (p u)).take db = b) :
    birth (B.run p pinv).2 u < birth (B.run p pinv).2 (nodeIn tree lvl idx a b) := by
  let x := nodeIn tree lvl idx a b
  apply Classical.byContradiction
  intro hge
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt | heq
  · have hmem : (x, p x) ∈ ((B.run p pinv).2.take (birth (B.run p pinv).2 u)).reverse := by
      rw [List.mem_reverse]
      have hLx : (B.run p pinv).2[birth (B.run p pinv).2 x]'(birth_lt hnode) = (x, p x) :=
        Prod.ext (birth_fst hnode) ((run_edges_valid p pinv hright B _ (List.getElem_mem _)).trans
          (congrArg p (birth_fst hnode)))
      exact List.mem_iff_getElem.mpr ⟨birth (B.run p pinv).2 x,
        by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hlt, birth_lt hnode⟩,
        by rw [List.getElem_take, hLx]⟩
    rcases hmatch with hma | hmb
    · exact no_earlier_preimage db p pinv B hleft hright hnobad hu hufwd hmem
        (by rw [extraTargets_nodeIn db hdb _ ha hb]; simp) hma
    · exact no_earlier_preimage db p pinv B hleft hright hnobad hu hufwd hmem
        (by rw [extraTargets_nodeIn db hdb _ ha hb]; simp) hmb
  · have hux : u = x := birth_eq_imp_eq hu hnode heq.symm
    rcases hmatch with hma | hmb
    · exact no_self_preimage db p pinv B hleft hright hnobad hu hufwd
        (by rw [hux, extraTargets_nodeIn db hdb _ ha hb]; simp) hma
    · exact no_self_preimage db p pinv B hleft hright hnobad hu hufwd
        (by rw [hux, extraTargets_nodeIn db hdb _ ha hb]; simp) hmb

/-- **Key prefix-closure lemma for duplex-committed roots:** if a forward-born call `u` produces
a `db`-byte digest `d` that appears in `extraTargets db l e_dup` for an edge `e_dup` born at `k_dup`,
then `birth L u < k_dup`. -/
theorem extraTarget_birth_lt (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    {e : S × S}
    (he : ∃ j, ∃ hj : j < (B.run p pinv).2.length, (B.run p pinv).2[j]'hj = e)
    {u : S} (hu : ∃ e' ∈ (B.run p pinv).2, e'.1 = u)
    (hufwd : ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false)
    {d : Bytes} (hmatch : (output (p u)).take db = d)
    (htarget : ∀ n, birth (B.run p pinv).2 e.1 < n → d ∈ extraTargets db ((B.run p pinv).2.take n).reverse e)
    (hself_t : d ∈ extraTargets db ((B.run p pinv).2.take (birth (B.run p pinv).2 e.1)).reverse (e.1, e.1)) :
    birth (B.run p pinv).2 u < birth (B.run p pinv).2 e.1 := by
  have hemem : ∃ e' ∈ (B.run p pinv).2, e'.1 = e.1 := by
    obtain ⟨j, hj, hje⟩ := he
    exact ⟨e, hje ▸ List.getElem_mem hj, rfl⟩
  have hevalid : e.2 = p e.1 := by
    obtain ⟨j, hj, hje⟩ := he
    exact run_edges_valid p pinv hright B e (hje ▸ List.getElem_mem hj)
  apply Classical.byContradiction
  intro hge
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt | heq
  · have hmem : e ∈ ((B.run p pinv).2.take (birth (B.run p pinv).2 u)).reverse := by
      rw [List.mem_reverse]
      have hLe : (B.run p pinv).2[birth (B.run p pinv).2 e.1]'(birth_lt hemem) = e := by
        have h1 : ((B.run p pinv).2[birth (B.run p pinv).2 e.1]'(birth_lt hemem)).1 = e.1 := birth_fst hemem
        have h2 : ((B.run p pinv).2[birth (B.run p pinv).2 e.1]'(birth_lt hemem)).2 = p e.1 :=
          (run_edges_valid p pinv hright B _ (List.getElem_mem _)).trans (congrArg p h1)
        exact Prod.ext h1 (h2.trans hevalid.symm)
      exact List.mem_iff_getElem.mpr ⟨birth (B.run p pinv).2 e.1,
        by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hlt, birth_lt hemem⟩,
        by rw [List.getElem_take, hLe]⟩
    exact no_earlier_preimage db p pinv B hleft hright hnobad hu hufwd hmem (htarget _ hlt) hmatch
  · have hue : u = e.1 := birth_eq_imp_eq hu hemem heq.symm
    exact no_self_preimage db p pinv B hleft hright hnobad hu hufwd (hue ▸ hself_t) hmatch

/-- **Direct root guard:** under `badAfter db p pinv C A = false`, ANY forward-born call `u` in
`finish C A` whose `db`-byte output digest equals `(A.run p pinv).1.root` MUST have been born
strictly inside `A`'s original log (`birth < (A.run p pinv).2.length`)! -/
theorem root_born_in_A (db : Nat) (p pinv : S → S)
    (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (C : Continuation) (A : Strategy Output)
    (hnobad : badAfter db p pinv C A = false)
    {u : S} (hu : ∃ e ∈ ((finish C A).run p pinv).2, e.1 = u)
    (hufwd : ((steps p pinv (finish C A))[birth ((finish C A).run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false)
    (hroot : (output (p u)).take db = (A.run p pinv).1.root) :
    birth ((finish C A).run p pinv).2 u < (A.run p pinv).2.length := by
  obtain ⟨hfull, hC⟩ := hit_badTest_of_badAfter db p pinv C A hnobad
  have hrun := finish_run C A p pinv
  have hsteps : steps p pinv (finish C A) =
      steps p pinv A ++ steps p pinv (C (A.run p pinv).1) := by
    clear hfull hC hnobad hu hufwd hroot hrun
    induction A with
    | done o => rfl
    | fwd x k ih => simp only [finish, steps, Strategy.run, ih, List.cons_append]
    | inv y k ih => simp only [finish, steps, Strategy.run, ih, List.cons_append]
  obtain ⟨hedge, hfresh, _, _⟩ := birth_no_cap_digest db p pinv (finish C A) hleft hright hfull hu
  simp only [edge, hufwd, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hedge
  apply Classical.byContradiction
  intro hge
  have hk_ge : (A.run p pinv).2.length ≤ birth ((finish C A).run p pinv).2 u := Nat.le_of_not_lt hge
  let k := birth ((finish C A).run p pinv).2 u
  let k' := k - (A.run p pinv).2.length
  have hkL : k < ((finish C A).run p pinv).2.length := birth_lt hu
  have hLA_len : (steps p pinv A).length = (A.run p pinv).2.length := steps_length p pinv A
  have hk'_lt : k' < (steps p pinv (C (A.run p pinv).1)).length := by
    have : ((finish C A).run p pinv).2.length =
        (A.run p pinv).2.length + ((C (A.run p pinv).1).run p pinv).2.length := by
      rw [hrun, List.length_append]
    rw [steps_length]
    omega
  have hstep_eq : (steps p pinv (finish C A))[k]'(by rw [steps_length]; exact hkL) =
      (steps p pinv (C (A.run p pinv).1))[k']'hk'_lt := by
    have : (steps p pinv A ++ steps p pinv (C (A.run p pinv).1))[k]'(by rw [← hsteps, steps_length]; exact hkL) =
        (steps p pinv (C (A.run p pinv).1))[k']'hk'_lt := by
      rw [List.getElem_append_right (by rw [hLA_len]; exact hk_ge)]
      congr 1; omega
    simpa [hsteps] using this
  have hlog_eq : (((steps p pinv (C (A.run p pinv).1)).take k').map (fun t => edge t.1 t.2.1 t.2.2)).reverse ++
      (A.run p pinv).2.reverse = (((finish C A).run p pinv).2.take k).reverse := by
    rw [List.map_take, ← run_eq_steps_map, hrun]
    dsimp only
    rw [List.take_append, List.take_of_length_le hk_ge, List.reverse_append]
  have hhs : hitSteps (badTestWith db [(A.run p pinv).1.root]) (A.run p pinv).2.reverse
      (steps p pinv (C (A.run p pinv).1)) = false := by
    rw [← hit_eq_hitSteps]; exact hC
  have htest := hitSteps_false_getElem (badTestWith db [(A.run p pinv).1.root]) k'
    (A.run p pinv).2.reverse (steps p pinv (C (A.run p pinv).1)) hk'_lt hhs
  rw [hlog_eq] at htest
  have ht0 := htest (by simpa [← hstep_eq] using hfresh)
  rw [← hstep_eq] at ht0
  dsimp only [k] at ht0
  simp only [badTestWith, hufwd, Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte,
    List.any_eq_false, beq_eq_false_iff_ne, Bool.not_eq_true] at ht0
  have hbad := ht0.2 (A.run p pinv).1.root (by simp)
  rw [hedge.2] at hbad
  exact hbad hroot

#assert_std_axioms run_eq_steps_map hit_eq_hitSteps birth_fresh lastNonzero135_nodeIn
  lastNonzero135_padBlock padBlock_inj duplex_input_eq_finalIn badTest_count badTestWith_count
  permFrac_badTest permFrac_badAfter hit_badTest_of_badAfter
  charged_or_bad_bound charged_or_bad_fsBound charged_or_badAfter_fsBound
  zeroCap_fwd_born chain_step_fwd find?_cap_prefix find?_digest_prefix fwd_digest_inj
  chainBack_fwd_born extraTargets_nodeIn node_child_birth_lt extraTarget_birth_lt root_born_in_A
end NoBad

end Dsig.Spine.OpeningFs.Query.Unrecovered
