-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldReplay

/-! A finite first hit in a periodic candidate stream. No bound on the number of loop iterations is assumed. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


def period : Nat := 16*2^32
def packet (seed nonce b : Nat) :=
  asciiBytes "dsig/c80/v1" ++ word seed ++ leBytes 1 nonce ++ leBytes 4 b
def tagSigns (seed nonce : Nat) :=
  asciiBytes "dsig/c80/signs/v1" ++ word seed ++ leBytes 1 nonce

def limit (i : Nat) := 65535/(256-i)*(256-i)

theorem le_congr {n x y : Nat} (e : x % 2^(8*n) = y % 2^(8*n)) :
    leBytes n x = leBytes n y := by
  unfold leBytes
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofNat',UInt8.toNat_ofNat']
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : j < 8
  · have q := congrArg (fun v : Nat => v.testBit (8*i+j)) e
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true (show 8*i+j < 8*n by omega),
      Bool.true_and,decide_eq_true h] using q
  · simp [h]

theorem packet_mod (s t b : Nat) : packet s t (b%2^256) = packet s t b := by
  unfold packet
  rw [le_congr (n := 4) (x := b%2^256) (y := b) (by omega)]

theorem periodic (s t j : Nat) : c80Candidate s t (j + period) = c80Candidate s t j := by
  change (hashLE (packet s t ((j+period)/16)) >>> (16*((j+period)%16))) % 2^16 =
    (hashLE (packet s t (j/16)) >>> (16*(j%16))) % 2^16
  have e : packet s t ((j+period)/16) = packet s t (j/16) := by
    unfold packet
    rw [le_congr (n := 4) (x := (j+period)/16) (y := j/16) (by unfold period; omega)]
  rw [e, show (j+period)%16 = j%16 by unfold period; omega]

/-- Rejection before the current cursor, with the first acceptable draw at it. -/
structure Hit (src : Nat → Nat) (bound start j : Nat) : Prop where
  le : start ≤ j
  before : ∀ i, start ≤ i → i < j → bound ≤ src i
  found : src j < bound

theorem Hit.search {src : Nat → Nat} {bound start j : Nat} (h : Hit src bound start j)
    (fuel : Nat) (hf : j < start + fuel) :
    firstBelow src bound start fuel = some (src j, j+1) := by
  induction fuel generalizing start with
  | zero => have := h.le; omega
  | succ n ih =>
    simp only [firstBelow]
    by_cases e : start = j
    · subst start; rw [ite_eq_left h.found]
    · have hl : start < j := Nat.lt_of_le_of_ne h.le e
      rw [ite_eq_right (Nat.not_lt_of_ge (h.before _ (Nat.le_refl _) hl))]
      exact ih ⟨hl,fun i hi => h.before _ (by omega),h.found⟩ (by omega)

theorem first_hit {s t bound start j : Nat} (h : Hit (c80Candidate s t) bound start j) :
    firstBelow (c80Candidate s t) bound start period = some (c80Candidate s t j, j+1) := by
  apply h.search
  by_cases e : j < start + period
  · exact e
  · have p : 0 < period := by decide
    have prev := h.before (j-period) (by omega) (by omega)
    have eq := periodic s t (j-period)
    rw [Nat.sub_add_cancel (by omega : period ≤ j)] at eq
    exact False.elim ((Nat.not_lt_of_ge prev) (eq ▸ h.found))

def swap (a : Array Nat) (i j : Nat) :=
  (a.set! i (get a j)).set! j (get a i)

theorem get_swap (a : Array Nat) (i j l : Nat) (hi : i < a.size) (hj : j < a.size) :
    get (swap a i j) l = if l = j then get a i else if l = i then get a j else get a l := by
  unfold swap
  by_cases el : l = j
  · subst l
    rw [ite_eq_left rfl]
    unfold get
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt (by simpa using hj)]
    rfl
  · rw [ite_eq_right el]
    unfold get
    rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (Ne.symm el),
        Array.set!_eq_setIfInBounds]
    by_cases e : l = i
    · subst l; simp [hi]
    · rw [ite_eq_right e,Array.getElem?_setIfInBounds_ne (Ne.symm e)]

theorem tab_get (n i : Nat) (f : Nat → Nat) (h : i < n) : get (tab n f) i = f i := by
  simp [get,tab,h]

abbrev State := Array Nat × Nat

def update (k : Nat) (st : State) (r : Nat × Nat) : State :=
  (swap st.1 k (k+r.1%(256-k)), r.2)

def fetch (s t k : Nat) (st : State) :=
  firstBelow (c80Candidate s t) (limit k) st.2 period

def path (s t n : Nat) := (List.range n).foldlM
  (fun st k => update k st <$> fetch s t k st) (tab 256 id,0)

theorem path_succ {s t n : Nat} {a : State} {r : Nat × Nat}
    (h : path s t n = some a) (he : fetch s t n a = some r) :
    path s t (n+1) = some (update n a r) := by
  unfold path at *
  rw [List.range_succ,List.foldlM_append,h]
  simp [he]

def signed (s t : Nat) (a : Array Nat) :=
  tab 80 fun k => get a k + (if (hashLE (tagSigns s t)).testBit k then 0 else 256)

theorem finish_path (s t : Nat) (a : State) (h : path s t 80 = some a) :
    sample s t = some (signed s t a.1) := by
  have loop : (forIn ([:80] : Std.Legacy.Range) (tab 256 id,0)
      (fun k st => (fun r => ForInStep.yield (update k st r)) <$> fetch s t k st)) = some a := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_yield_eq_foldlM]
    unfold path at h
    rw [List.range_eq_range'] at h
    exact h
  have mapYield (k : Nat) (st : State) :
      (do
        let (x,y) ← fetch s t k st
        pure (ForInStep.yield (update k st (x,y))) : Option (ForInStep State)) =
        (fun r => ForInStep.yield (update k st r)) <$> fetch s t k st := by
    cases fetch s t k st with
    | none => rfl
    | some r => cases r; rfl
  have e : sample s t = (do
      let st ← forIn ([:80] : Std.Legacy.Range) (tab 256 id,0) (fun k st => do
        let (x,y) ← fetch s t k st
        pure (ForInStep.yield (update k st (x,y))))
      pure (signed s t st.1)) := by rfl
  have eq := funext (fun k => funext (mapYield k))
  rw [e,eq,loop]
  rfl

end Dreggference.Evm.PikkuFoldSeam.Reference.C80

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.first_hit
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.get_swap
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.finish_path
