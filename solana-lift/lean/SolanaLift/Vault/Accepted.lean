-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Progress
import SolanaLift.Vault.Foot
import SolanaLift.Vault.Table

/-!
# What the program does not refuse

The theorems of the handlers say what a run did that went through. These say that it goes through: for whoever sends the instruction with the accounts that the records name, and where the premise is one that they can
read off the chain before they send it. Nobody else has to do anything, or to sign.

* `freeze_accepted`: a vault whose time is over can be frozen, by anybody.
* `reclaim_accepted`: an entry of a frozen vault that no batch took goes back, to the account that it names. And its lamports are there afterwards; that this is the model's step is `reclaim_acts`, of the same run.
* `claim_accepted`: an exit of a settled batch that was not claimed is paid to whom it is, whoever shows it.
* `deposit_accepted`: a deposit goes through, for whoever has the lamports and what the entry's record costs. That somebody sent lamports to the record's address before does not stop it.
* `escape_accepted`: an account of the last state of a frozen vault is paid at its own address, with nobody's help: the account may itself send it, and make the record of the places if that is not there.

Each ends in `Thru`: with enough rounds the evaluation is `ok`. `Carried` makes a transaction of it, and one more step of the program's life. What the instruction did is said of the same run by `freeze_acts`, `reclaim_acts`, `claim_acts`, `deposit_acts` and `escape_acts`.

The runtime has two more questions than the program: the accounts that are written have to be given as writable, and one that holds lamports at the end has to hold what its size costs. Both are asked after the run,
of the transaction.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

/-- The account is a vault of the program `I`. -/
structure OurVault (I : Dg) (x : Acc) : Prop where
  own : x.own I
  size : x.hw aLen = some (.ofNat vaultLen)
  tag : x.w 0 = some vaultTag_

/-! ## Facts -/

section
variable {ε : Env} {a b : V}
theorem eq_fact (h : a.val ε = b.val ε) : (⟨.eq, a, b, true⟩ : Fact).holds ε := by show (_ == _) = true; rw [beq_iff_eq]; exact h
theorem ne_fact (h : a.val ε ≠ b.val ε) : (⟨.ne, a, b, true⟩ : Fact).holds ε := by show (_ != _) = true; rw [bne_iff_ne]; exact h
theorem le_fact (h : (a.val ε).toNat ≤ (b.val ε).toNat) : (⟨.le, a, b, true⟩ : Fact).holds ε := decide_eq_true (UInt64.le_iff_toNat_le.2 h)
theorem ge_fact (h : (b.val ε).toNat ≤ (a.val ε).toNat) : (⟨.ge, a, b, true⟩ : Fact).holds ε := decide_eq_true (UInt64.le_iff_toNat_le.2 h)
theorem lt_fact (h : (a.val ε).toNat < (b.val ε).toNat) : (⟨.lt, a, b, true⟩ : Fact).holds ε := decide_eq_true (UInt64.lt_iff_toNat_lt.2 h)
theorem and_facts {l m : List (List Fact)} (h : ∀ c ∈ l, ∃ f ∈ c, f.holds ε) (k : ∀ c ∈ m, ∃ f ∈ c, f.holds ε) : ∀ c ∈ l ++ m, ∃ f ∈ c, f.holds ε := fun c hc => (List.mem_append.1 hc).elim (h c) (k c)
theorem most_sub (x : UInt64) : (0xffffffffffffffff - x).toNat = 2 ^ 64 - 1 - x.toNat := by
  have := x.toNat_lt; have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big]
end

theorem dg_differ {g : GuestMem} {a b : UInt64} (h : dgOf g a ≠ dgOf g b) : ∃ j, j < 4 ∧ wAt g (a + .ofNat (8 * j)) ≠ wAt g (b + .ofNat (8 * j)) :=
  Classical.byContradiction fun n => h (dg4_congr fun j hj => Classical.byContradiction fun e => n ⟨j, hj, e⟩)

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g : GuestMem} {c D l : Nat} {A L : Nat → Nat} {ε : Env} {P : Port} {Bs : List (List Exit)} {rent : Nat}

theorem old_word (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) {w : MemWidth} {i o : Nat} {x : UInt64} (hi : i < 32) (h : g.load w (.ofNat (A i + o)) = some x) : (V.old w (i + 1) o).val ε = x := by
  show (ε.g0.load w (.ofNat (ε.base (i + 1) + o))).getD 0 = x
  rw [eb, base_acct hi, e0, h]; rfl
theorem old_prog (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) {o : Nat} {x : UInt64} (h : wd g (D + l + o) = some x) : (V.old .b8 rProg o).val ε = x := by
  show (ε.g0.load .b8 (.ofNat (ε.base rProg + o))).getD 0 = x
  rw [eb, e0, show g.load .b8 (.ofNat (baseOf A D l rProg + o)) = some x from h]; rfl
theorem old_heap (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) {p : Nat} {x : UInt64} (hp : heap ≤ p) (h : wd g p = some x) : (V.old .b8 0 (p - heap)).val ε = x := by
  show (ε.g0.load .b8 (.ofNat (ε.base 0 + (p - heap)))).getD 0 = x
  rw [eb, e0, show baseOf A D l 0 = heap from rfl, show heap + (p - heap) = p by omega, show g.load .b8 (.ofNat p) = some x from h]; rfl

/-- The program owns the account in place `i`. -/
theorem owner_facts (W : Whole g D l) (B : Began g0 g c A L D l) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) {i : Nat} (hi : i < c) (h : (Acc.mk g (A i)).own (progOf g D l)) :
    ∀ f ∈ eqs (i + 1) aOwner rProg 0, ∃ x ∈ f, x.holds ε := eqs_hold fun j hj => by
  have few := B.walked.few
  have big : aOwner + 32 ≤ aData + growth := by decide
  obtain ⟨x, hx⟩ := W.there B hi (o := aOwner + 8 * j) (by omega)
  obtain ⟨y, hy⟩ := W.prog B hj
  rw [old_word eb e0 (by omega) hx, old_prog eb e0 (o := 0 + 8 * j) (by rw [Nat.zero_add]; exact hy)]
  exact (own_iff W B hi).1 h j hj x hx y hy

/-- A word that the handler began with, as digests have it. -/
theorem old_wAt (W : Whole g D l) (B : Began g0 g c A L D l) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) {i o j : Nat} (hi : i < c) (ho : o + 8 * j + 8 ≤ aData + growth) :
    (V.old .b8 (i + 1) (o + 8 * j)).val ε = wAt g (.ofNat (A i + o) + .ofNat (8 * j)) := by
  have few := B.walked.few
  obtain ⟨x, hx⟩ := W.there B hi ho
  rw [old_word eb e0 (by omega) hx, ofNat_add, Nat.add_assoc]; exact (wAt_load B.flat hx).symm

/-- Two accounts of different keys. -/
theorem keys_differ (W : Whole g D l) (B : Began g0 g c A L D l) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) {i k : Nat} (hi : i < c) (hk : k < c) (h : keyOf_ g A i ≠ keyOf_ g A k) :
    ∀ f ∈ nes (i + 1) aKey (k + 1) aKey, ∃ x ∈ f, x.holds ε := by
  obtain ⟨j, hj, ne⟩ := dg_differ h
  have big : aKey + 32 ≤ aData + growth := by decide
  exact nes_hold ⟨j, hj, by rw [old_wAt W B eb e0 hi (by omega), old_wAt W B eb e0 hk (by omega)]; exact ne⟩

/-- The address of a record of the vault, account `v`, is found, and is the key of account `r`. The number that it is of is `n` bytes at `o` of region `q`. -/
theorem at_met (Sv : Serves S) (T : Tidy' S) (W : Whole g D l) (B : Began g0 g c A L D l) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) {Ks : List Nat} {who : Nat → Nat} (R : Reach ε (regionsOf Ks who) (capOf l))
    {v r q o n : Nat} (hv : v ∈ Ks ∧ who v = v ∧ v < c) (hr : r < c) (hq : q ∈ regionsOf Ks who) (aq : input ≤ ε.base q ∧ ε.base q < 2 ^ 41) (kq : o + n ≤ capOf l q) (ho : o < 32768 ∧ n < 32768) {name : String} {num : List UInt8}
    (hn : bytesAt g (ε.at_ q o) n = num) (d : Derived S (progOf g D l) [tagB name, dgB (keyOf_ g A v), num] (keyOf_ g A r)) {x : Need}
    (e : (x.isFind name (v + 1) q o n || x.isKey (r + 1) name (v + 1) q o n) = true) : x.met S ε (regionsOf Ks who) := by
  have few := B.walked.few
  have bv : ε.base (v + 1) = A v := by rw [eb]; exact base_acct (by omega)
  have s := B.small hv.2.2
  have ak : aKey + 32 ≤ aData + growth := by decide
  have cap : capOf l (v + 1) = aData + growth := by
    unfold capOf rData rProg room; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have h1 : dgOf ε.g0 (ε.at_ (v + 1) aKey) = keyOf_ g A v := by unfold Env.at_ keyOf_; rw [bv, e0]
  have h2 : dgOf ε.g0 (ε.at_ rProg 0) = progOf g D l := by unfold Env.at_ progOf; rw [eb, e0]; rfl
  have h3 : bytesAt ε.g0 (ε.at_ q o) n = num := by rw [e0]; exact hn
  have h0 : 0 ∈ regionsOf Ks who := mem_regionsOf.2 (.inl rfl)
  have hv' : v + 1 ∈ regionsOf Ks who := mem_regionsOf.2 (.inr (.inr (.inr ⟨v, hv.1, hv.2.1, rfl⟩)))
  have hp : rProg ∈ regionsOf Ks who := mem_regionsOf.2 (.inr (.inr (.inl rfl)))
  have c0 : capOf l 0 = 32768 := by simp [capOf, room, rData, rProg]
  have cp : 32 ≤ capOf l rProg := by simp [capOf, rData, rProg]
  have bp : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41 := by
    rw [eb, show baseOf A D l rProg = D + l from rfl]; have := B.walked.low; have := B.walked.high; omega
  have key : dg4 (fun j => wAt g (.ofNat (A r + aKey) + .ofNat (8 * j))) = keyOf_ g A r := rfl
  have words : ∀ j, j < 4 → (V.old .b8 (r + 1) (aKey + 8 * j)).val ε = wAt g (.ofNat (A r + aKey) + .ofNat (8 * j)) := fun j hj => old_wAt W B eb e0 hr (by omega)
  have a1 : input ≤ ε.base (v + 1) ∧ ε.base (v + 1) < 2 ^ 41 := by rw [bv]; omega
  have k1 : aKey + 32 ≤ capOf l (v + 1) := by rw [cap]; exact ak
  have d' : Derived S (dgOf ε.g0 (ε.at_ rProg 0)) [tagB name, dgB (dgOf ε.g0 (ε.at_ (v + 1) aKey)), bytesAt ε.g0 (ε.at_ q o) n] (dg4 fun j => wAt g (.ofNat (A r + aKey) + .ofNat (8 * j))) := by
    rw [h1, h2, h3, key]; exact d
  exact find_met Sv T R h0 c0 hv' hq hp k1 kq cp a1 aq bp ho words d' e

/-- As `at_met`, where the number is the word `u` of the heap. -/
theorem word_at (Sv : Serves S) (T : Tidy' S) (W : Whole g D l) (B : Began g0 g c A L D l) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) {Ks : List Nat} {who : Nat → Nat} (R : Reach ε (regionsOf Ks who) (capOf l))
    {v r q n : Nat} {u : V} (hv : v ∈ Ks ∧ who v = v ∧ v < c) (hr : r < c) {name : String} (d : Derived S (progOf g D l) [tagB name, dgB (keyOf_ g A v), leB n (u.val ε)] (keyOf_ g A r)) {x : Need}
    (e : x.isWordFind (r + 1) name (v + 1) q n u = true) : x.met S ε (regionsOf Ks who) := by
  have few := B.walked.few
  have bv : ε.base (v + 1) = A v := by rw [eb]; exact base_acct (by omega)
  have s := B.small hv.2.2
  have ak : aKey + 32 ≤ aData + growth := by decide
  have cap : capOf l (v + 1) = aData + growth := by
    unfold capOf rData rProg room; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have h1 : dgOf ε.g0 (ε.at_ (v + 1) aKey) = keyOf_ g A v := by unfold Env.at_ keyOf_; rw [bv, e0]
  have h2 : dgOf ε.g0 (ε.at_ rProg 0) = progOf g D l := by unfold Env.at_ progOf; rw [eb, e0]; rfl
  have hv' : v + 1 ∈ regionsOf Ks who := mem_regionsOf.2 (.inr (.inr (.inr ⟨v, hv.1, hv.2.1, rfl⟩)))
  have c0 : capOf l 0 = 32768 := by simp [capOf, room, rData, rProg]
  have cp : 32 ≤ capOf l rProg := by simp [capOf, rData, rProg]
  have bp : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41 := by
    rw [eb, show baseOf A D l rProg = D + l from rfl]; have := B.walked.low; have := B.walked.high; omega
  have key : dg4 (fun j => wAt g (.ofNat (A r + aKey) + .ofNat (8 * j))) = keyOf_ g A r := rfl
  have words : ∀ j, j < 4 → (V.old .b8 (r + 1) (aKey + 8 * j)).val ε = wAt g (.ofNat (A r + aKey) + .ofNat (8 * j)) := fun j hj => old_wAt W B eb e0 hr (by omega)
  have d' : Derived S (dgOf ε.g0 (ε.at_ rProg 0)) [tagB name, dgB (dgOf ε.g0 (ε.at_ (v + 1) aKey)), leB n (u.val ε)] (dg4 fun j => wAt g (.ofNat (A r + aKey) + .ofNat (8 * j))) := by rw [h1, h2, key]; exact d
  exact word_met Sv T R (mem_regionsOf.2 (.inl rfl)) c0 hv' (mem_regionsOf.2 (.inr (.inr (.inl rfl)))) (by rw [cap]; exact ak) cp (by rw [bv]; omega) bp words d' e

/-- The number of the instruction is where it was. -/
def tagHeld (b : Way) : Bool := Sym.look .b8 0 (tagAt - heap) b.sym.cells = some (.old .b8 0 (tagAt - heap))
theorem tag_held {S : Runtime} {U : List Nat} {C : Nat → Nat} {b : Way} {g' : GuestMem} (st : Stood S ε U C b g') (e0 : ε.g0 = g) (h0 : 0 ∈ U) (c0 : C 0 = 32768) (hl : tagHeld b = true) : TagSame g g' := fun t ht => by
  rw [st.holds.hword st.reach h0 c0 (p := tagAt) (by decide) (by decide) (of_decide_eq_true hl)]
  show some ((ε.g0.load .b8 (.ofNat (ε.base 0 + (tagAt - heap)))).getD 0) = _
  rw [st.holds.lay.heap, show heap + (tagAt - heap) = tagAt from rfl, e0, show g.load .b8 (.ofNat tagAt) = some t from ht]; rfl

/-- **What every handler that goes through leaves**: a memory laid out as before, and the number of the instruction. -/
structure Ends (g g' : GuestMem) : Prop where
  flat : Flat g'
  rd : (memOf g').rd = (memOf g).rd
  tag : TagSame g g'
theorem ends_of {S : Runtime} {U : List Nat} {C : Nat → Nat} {b : Way} {g' : GuestMem} (st : Stood S ε U C b g') (e0 : ε.g0 = g) (h0 : 0 ∈ U) (c0 : C 0 = 32768) (hl : tagHeld b = true) : Ends g g' :=
  ⟨st.holds.flat, by rw [← e0]; exact st.holds.frame.rd, tag_held st e0 h0 c0 hl⟩

/-- What a handler asks of the vault in place `r`; and with it, `f`, whether it is frozen. -/
def oursAsks (r : Nat) : List (List Fact) := eqs r aOwner rProg 0 ++ [[⟨.eq, .old .b8 r aLen, .lit (.ofNat vaultLen), true⟩]] ++ [[⟨.eq, .old .b8 r aData, .lit vaultTag_, true⟩]]
def vaultAsks (r : Nat) (f : UInt64) : List (List Fact) := oursAsks r ++ [[⟨.eq, .old .b1 r (aData + vFrozen), .lit f, true⟩]]

theorem ours_facts (W : Whole g D l) (B : Began g0 g c A L D l) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) {i : Nat} (hi : i < c) (h : OurVault (progOf g D l) ⟨g, A i⟩) : ∀ f ∈ oursAsks (i + 1), ∃ x ∈ f, x.holds ε := by
  have few := B.walked.few
  refine and_facts (and_facts (owner_facts W B eb e0 hi h.own) (one_holds (eq_fact ?_))) (one_holds (eq_fact ?_))
  · exact old_word eb e0 (by omega) h.size
  · exact old_word (o := aData) eb e0 (by omega) h.tag

theorem vault_facts (W : Whole g D l) (B : Began g0 g c A L D l) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) {i : Nat} (hi : i < c) (h : OurVault (progOf g D l) ⟨g, A i⟩) (hV : Held P rent g (A i)) {b : UInt64}
    (hb : (if P.v.frozen then 1 else 0) = b) : ∀ f ∈ vaultAsks (i + 1) b, ∃ x ∈ f, x.holds ε := by
  have few := B.walked.few
  exact and_facts (ours_facts W B eb e0 hi h) (one_holds (eq_fact ((old_word eb e0 (by omega) hV.frozen).trans hb)))

/-- The number of accounts and the length of the data. -/
def shapeAsks (c l : Nat) : List (List Fact) := [[⟨.eq, .old .b8 0 (countAt - heap), .lit (.ofNat c), true⟩]] ++ [[⟨.eq, .old .b8 0 (lenAt - heap), .lit (.ofNat l), true⟩]]
theorem shape_facts (B : Began g0 g c A L D l) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) : ∀ f ∈ shapeAsks c l, ∃ x ∈ f, x.holds ε :=
  and_facts (one_holds (eq_fact (old_heap eb e0 (by decide) B.walked.count))) (one_holds (eq_fact (old_heap eb e0 (by decide) B.walked.long)))
end

namespace Life
section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g : GuestMem} {D : Nat} {A L : Nat → Nat} {P : Port} {Bs : List (List Exit)} {rent : Nat}

/-! ## The freeze -/

def freezeAsks : List (List Fact) := shapeAsks 1 1 ++ vaultAsks 1 0 ++ [[⟨.ne, was 1 vWindSlots, .lit 0, true⟩]] ++ [[⟨.le, was 1 vLease, .bin .sub most (was 1 vSettled), true⟩]] ++
  [[⟨.le, was 1 vWindSlots, .bin .sub most (.bin .add (was 1 vSettled) (was 1 vLease)), true⟩]]

/-- That the slot which the runtime told is past them all. -/
def isLate : Need → Bool
  | .fact l log _ => l = [⟨.lt, .bin .add (.bin .add (was 1 vSettled) (was 1 vLease)) (was 1 vWindSlots), .new 0, true⟩] &&
    log.any fun c => c.name = sysClock && c.args = [.lit (.ofNat clockAt)] && c.given = 0 && c.notes[0]? = some (0, clockAt - heap)
  | _ => false

def freezeWay : Option (Way × List Need) := walk (regionsOf [0] id) (capOf 1) 400 1 freeze ⟨begins [0] id, [], [], []⟩
theorem freeze_way : (match freezeWay with | some x => (x.2.all fun x => x.plain freezeAsks || x.isClock || isLate x) && tagHeld x.1 | none => false) = true := by decide +kernel

/-- **A vault whose time is over can be frozen**, by anybody: of the vault, that its lease and the slots after it are past in this slot. -/
theorem freeze_accepted (Sv : Serves S) (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g 1 A L D 1) (W : Whole g D 1) (here : OurVault (progOf g D 1) ⟨g, A 0⟩) (hV : Held P rent g (A 0)) (live : P.v.frozen = false)
    (ends : P.v.wind ≠ 0) {now : Nat} (tells : Tells S now) (late : P.v.settledAt + P.v.lease + P.v.wind < now) : ∃ g', Thru S 1 freeze g g' ∧ Ends g g' := by
  have h := freeze_way
  have small : now < 2 ^ 64 := by
    obtain ⟨u, hu⟩ := Sv.clock B.flat W.heap
    have Km := T.tidy sysClock _ [(0, 40)] g 0 u B.flat rfl hu
    obtain ⟨y, hy⟩ := W.heap
    obtain ⟨x, hx⟩ := Km.there B.flat (w := .b8) (a := .ofNat clockAt) (load_below B.flat hy (by decide) (by decide) (.inr (by decide)))
    rw [← tells _ ⟨g, u, x, hu, hx, rfl⟩]; exact x.toNat_lt
  split at h
  · rename_i x hx
    obtain ⟨b, ns⟩ := x
    have q : SameOf [0] A id := ⟨fun i hi => ⟨hi, rfl, rfl⟩, fun i hi j hj _ _ ne => absurd ((List.mem_singleton.1 hi).trans (List.mem_singleton.1 hj).symm) ne⟩
    obtain ⟨h, tagged⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨_, g', -, -, e0, r, st⟩ := begins_goes T Y B W (by decide) q hx fun ε eb ex e0 R x hx => by
      have h0 : 0 ∈ regionsOf [0] id := by decide
      obtain ⟨s, s1, s2⟩ := hV.settled
      obtain ⟨le', l1, l2⟩ := hV.lease
      obtain ⟨wi, w1, w2⟩ := hV.wind
      have vs : (was 1 vSettled).val ε = s := old_word eb e0 (by decide) s1
      have vl : (was 1 vLease).val ε = le' := old_word eb e0 (by decide) l1
      have vw : (was 1 vWindSlots).val ε = wi := old_word eb e0 (by decide) w1
      -- The slot is a word, so the sums are.
      have told : ∀ {c : Call}, c.holds S ε (regionsOf [0] id) → c.name = sysClock → c.args = [.lit (.ofNat clockAt)] → c.given = 0 → c.notes[0]? = some (0, clockAt - heap) → (ε.gave 0).toNat = now := by
        rintro c ⟨u, m, H, e, k⟩ n1 n2 n3 n4
        rw [n1, n2] at e
        have Km := T.tidy sysClock _ [(0, 40)] u 0 m H.flat rfl e
        have at0 : ε.at_ 0 (clockAt - heap) = .ofNat clockAt := by unfold Env.at_; rw [eb]; rfl
        have rd : Readable m (.ofNat clockAt) (size .b8) := by unfold Readable; rw [Km.rd, H.frame.rd, ← at0]; exact R 0 h0 _ .b8 (by decide)
        have z := load_word Km.flat rd
        have := k 0 0 (clockAt - heap) n4
        rw [n3, at0, z] at this
        refine tells _ ⟨u, m, _, e, z, ?_⟩
        rw [show ε.gave 0 = _ from this]; rfl
      simp only [List.all_eq_true, Bool.or_eq_true] at h
      rcases h x hx with (hp | hc) | hl
      · refine plain_met (and_facts (and_facts (and_facts (and_facts (shape_facts B eb e0) (vault_facts W B eb e0 (by decide) here hV (by rw [live]; rfl))) (one_holds (ne_fact ?_))) (one_holds (le_fact ?_))) (one_holds (le_fact ?_))) hp
        · rw [vw]; intro z; exact ends (by rw [← w2, z]; rfl)
        · show ((was 1 vLease).val ε).toNat ≤ (0xffffffffffffffff - (was 1 vSettled).val ε).toNat
          rw [vl, vs, most_sub]; omega
        · show ((was 1 vWindSlots).val ε).toNat ≤ (0xffffffffffffffff - ((was 1 vSettled).val ε + (was 1 vLease).val ε)).toNat
          rw [vl, vs, vw, most_sub, UInt64.toNat_add]; omega
      · exact clock_met Sv R h0 rfl hc
      · cases x with
        | call => cases hl
        | fact l log =>
          simp only [isLate, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hl
          obtain ⟨rfl, c, hc, ⟨⟨n1, n2⟩, n3⟩, n4⟩ := hl
          intro lg _
          refine ⟨_, List.mem_singleton_self _, lt_fact ?_⟩
          have := told (lg c hc) n1 n2 n3 n4
          have := (ε.gave 0).toNat_lt
          show ((was 1 vSettled).val ε + (was 1 vLease).val ε + (was 1 vWindSlots).val ε).toNat < (ε.gave 0).toNat
          rw [vs, vl, vw, UInt64.toNat_add, UInt64.toNat_add]; omega
    exact ⟨g', r, ends_of st e0 (by decide) rfl tagged⟩
  · cases h

/-! ## Accounts that may be one -/

/-- Of four accounts, the last two of which may be one. -/
theorem last_two {A : Nat → Nat} (n01 : A 0 ≠ A 1) (n20 : A 2 ≠ A 0) (n21 : A 2 ≠ A 1) (n30 : A 3 ≠ A 0) (n31 : A 3 ≠ A 1) :
    ∃ who, (who = id ∨ who = payerToo) ∧ SameOf [0, 1, 2, 3] A who ∧ (who 0 = 0 ∧ who 1 = 1 ∧ who 2 = 2 ∧ who (who 3) = who 3 ∧ who 3 < 4 ∧ (who 3 = 2 ∨ who 3 = 3)) ∧ A 3 = A (who 3) := by
  by_cases e : A 3 = A 2
  · refine ⟨payerToo, .inr rfl, ⟨fun i hi => ?_, fun i hi j hj ei ej ne => ?_⟩, by decide, e⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨by decide, rfl, rfl⟩
      · exact ⟨by decide, rfl, rfl⟩
      · exact ⟨by decide, rfl, rfl⟩
      · exact ⟨by decide, rfl, e⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl ne | exact absurd ei (by decide) | exact absurd ej (by decide) | assumption | exact Ne.symm (by assumption)
  · refine ⟨id, .inl rfl, ⟨fun i hi => ⟨hi, rfl, rfl⟩, fun i hi j hj ei ej ne => ?_⟩, by decide, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl ne | assumption | exact Ne.symm (by assumption)

theorem keys_ne {A : Nat → Nat} {i j : Nat} (h : keyOf_ g A i ≠ keyOf_ g A j) : A i ≠ A j := fun e => h (by unfold keyOf_; rw [e])

/-- The data of an account can go to zero. -/
theorem wipe_at (Sv : Serves S) {l : Nat} (B : Began g0 g 4 A L D l) (W : Whole g D l) {ε : Env} (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) {U : List Nat} {i : Nat} (hi : i < 4) {x : Need} (e : x.isWipe (i + 1) = true) : x.met S ε U := by
  obtain ⟨z, hz⟩ := W.input
  have s := B.small hi
  have := B.walked.walk.most i hi
  simp only [maxLen] at this
  have b : ε.base (i + 1) = A i := by rw [eb]; exact base_acct (by omega)
  refine wipe_met Sv (r := i + 1) (by rw [b]; omega) ?_ e
  rw [show (V.old .b8 (i + 1) aLen).val ε = .ofNat (L i) from old_word eb e0 (by omega) (B.walked.walk.len i hi), lit_toNat (by omega), e0, show ε.at_ (i + 1) aData = .ofNat (A i + aData) by unfold Env.at_; rw [b]]
  exact below_readable B.flat hz (by omega) (by omega) (.inl (by omega))

/-! ## An entry given back -/

/-- What `reclaim` asks, where who paid for the record is account `p`. -/
def reclaimAsks (p : Nat) : List (List Fact) :=
  shapeAsks 4 1 ++ vaultAsks 1 1 ++ eqs 2 aOwner rProg 0 ++ [[⟨.ge, .old .b8 2 aLen, .lit (.ofNat depositLen), true⟩]] ++ [[⟨.eq, .old .b8 2 aData, .lit (Kit.word "SSQDEPST"), true⟩]] ++
  [[⟨.le, was 1 vInbox, was 2 dIndex, true⟩]] ++ eqs 3 aKey 2 (aData + dBack) ++ eqs (p + 1) aKey 2 (aData + dPayer) ++ nes 3 aKey 1 aKey ++ [[⟨.ne, .ptr (p + 1) 0, .ptr 1 0, true⟩]] ++
  [[⟨.ne, was 2 dKind, .lit (.ofNat kAccount), true⟩]] ++ [[⟨.le, was 1 vTaken, was 1 vDeposited, true⟩]] ++ [[⟨.le, was 2 dAmount, .bin .sub most (was 1 vReclaimed), true⟩]] ++
  [[⟨.le, .bin .add (was 1 vReclaimed) (was 2 dAmount), .bin .sub (was 1 vDeposited) (was 1 vTaken), true⟩]] ++ [[⟨.le, was 2 dAmount, lam 1, true⟩]] ++ [[⟨.le, was 2 dAmount, .bin .sub most (lam 3), true⟩]] ++
  nes 2 aKey (p + 1) aKey ++ [[⟨.le, lam 2, .bin .sub most (if p = 2 then .bin .add (lam 3) (was 2 dAmount) else lam (p + 1)), true⟩]]

/-- The lamports of who has it back, afterwards. -/
def reclaimHas (p : Nat) : V := if p = 2 then .bin .add (.bin .add (lam 3) (was 2 dAmount)) (lam 2) else .bin .add (lam 3) (was 2 dAmount)

def reclaimWay (who : Nat → Nat) : Option (Way × List Need) := walk (regionsOf [0, 1, 2, 3] who) (capOf 1) 400 1 reclaim ⟨begins [0, 1, 2, 3] who, [], [], []⟩
def reclaimFits (who : Nat → Nat) : Bool := match reclaimWay who with
  | some x => (x.2.all fun x => x.plain (reclaimAsks (who 3)) || (x.isFind "SSQDEPST" 1 2 (aData + dIndex) 8 || x.isKey 2 "SSQDEPST" 1 2 (aData + dIndex) 8) || x.isWipe 2) &&
    decide (Sym.look .b8 3 aLamports x.1.sym.cells = some (reclaimHas (who 3))) && tagHeld x.1
  | none => false
theorem reclaim_way {who : Nat → Nat} (hw : who = id ∨ who = payerToo) : reclaimFits who = true := by
  rcases hw with rfl | rfl
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1600000 in
/-- **An entry of a frozen vault that no batch took goes back**, whoever sends it: with the vault, the entry's record, the account that the record names, and who paid for the record. The two may be one. -/
theorem reclaim_accepted (Sv : Serves S) (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g 4 A L D 1) (W : Whole g D 1) (here : OurVault (progOf g D 1) ⟨g, A 0⟩) (hV : Held P rent g (A 0)) (kp : Kept' P.v)
    (froz : P.v.frozen = true) {i : Nat} (at_ : At S (progOf g D 1) (keyOf_ g A 0) .entry i (keyOf_ g A 1)) (r : Rec S K Q (progOf g D 1) (keyOf_ g A 0) P Bs (keyOf_ g A 1) ⟨g, A 1⟩)
    (own : (Acc.mk g (A 1)).own (progOf g D 1)) (waits : P.v.inbox ≤ i) (kind : dw g (A 1) dKind ≠ some (.ofNat kAccount))
    (back : ∀ j, j < 4 → wd g (A 2 + (aKey + 8 * j)) = dw g (A 1) (dBack + 8 * j)) (paid : ∀ j, j < 4 → wd g (A 3 + (aKey + 8 * j)) = dw g (A 1) (dPayer + 8 * j))
    (k0 : keyOf_ g A 2 ≠ keyOf_ g A 0) (k1 : keyOf_ g A 2 ≠ keyOf_ g A 1) (k2 : keyOf_ g A 3 ≠ keyOf_ g A 0) (k3 : keyOf_ g A 3 ≠ keyOf_ g A 1)
    (few : ∀ i, i < 4 → ∀ x, wd g (A i + aLamports) = some x → x.toNat < 2 ^ 62) :
    ∃ g' n y y', Thru S 1 reclaim g g' ∧ Ends g g' ∧ P.v.deposits[i]? = some (keyOf_ g A 2, n) ∧ wd g (A 2 + aLamports) = some y ∧ wd g' (A 2 + aLamports) = some y' ∧ y.toNat + n ≤ y'.toNat := by
  obtain ⟨tag, E⟩ := r.says at_ own
  have E : EntryRec P ⟨g, A 1⟩ i := E
  have small : i < 2 ^ 64 := at_.1
  have n01 : A 0 ≠ A 1 := fun e => by
    have h1 := here.tag; have h2 := tag
    rw [show (Acc.mk g (A 0)).w 0 = (Acc.mk g (A 1)).w 0 by rw [e]] at h1
    exact names_apart .entry vaultTag_ (by simp [otherNames]) (Option.some.inj (h2.symm.trans h1))
  have n30 := keys_ne k2
  -- Which of them are the same.
  obtain ⟨who, hw, q, ⟨w0, w1, w2, w3, lt3, two⟩, e3⟩ := last_two n01 (keys_ne k0) (keys_ne k1) n30 (keys_ne k3)
  have h := reclaim_way hw
  unfold reclaimFits at h
  obtain ⟨yb, n, is, hb, ya, a1, a2⟩ := E.back
  obtain ⟨ib, i1, i2⟩ := hV.inbox
  obtain ⟨dp, d1, d2⟩ := hV.sum
  obtain ⟨tk, t1, t2⟩ := hV.taken
  obtain ⟨rc, r1, r2⟩ := hV.reclaimed
  obtain ⟨lv, v1, v2⟩ := hV.lamports
  have big : aLamports + 8 ≤ aData + growth := by decide
  obtain ⟨lr, lr1⟩ := W.there B (i := 1) (by decide) big
  obtain ⟨lk, lk1⟩ := W.there B (i := 2) (by decide) big
  obtain ⟨lp, lp1⟩ := W.there B (i := who 3) lt3 big
  have rich_ := rich kp is waits E.fresh
  have gb := (gave_back is waits E.fresh).2
  have cut := amt_take_drop P.v.deposits P.v.inbox
  have fv := few 0 (by decide) lv v1; have fr := few 1 (by decide) lr lr1; have fk := few 2 (by decide) lk lk1; have fp := few _ lt3 lp lp1
  have tk_ : P.v.taken = amt (P.v.deposits.take P.v.inbox) := rfl
  have un_ : amt P.v.untaken = amt (P.v.deposits.drop P.v.inbox) := rfl
  have to_ : keyOf_ g A 2 = dg4 yb := dgOf_load B.flat fun j hj => by
    rw [ofNat_add, Nat.add_assoc]; exact (back j hj).trans (hb j hj)
  split at h
  · rename_i x hx
    obtain ⟨b, ns⟩ := x
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h, has⟩, tagged⟩ := h
    have add3 : (lk + ya).toNat = lk.toNat + n := by rw [UInt64.toNat_add]; omega
    obtain ⟨ε, g', eb, ex, e0, r, st⟩ := begins_goes T Y B W (by decide) q hx fun ε eb ex e0 R x hx => by
      have mem : ∀ {i}, i ∈ [0, 1, 2, 3] → who i = i → i + 1 ∈ regionsOf [0, 1, 2, 3] who := fun hi e => mem_regionsOf.2 (.inr (.inr (.inr ⟨_, hi, e, rfl⟩)))
      have h0 : 0 ∈ regionsOf [0, 1, 2, 3] who := mem_regionsOf.2 (.inl rfl)
      have hp : rProg ∈ regionsOf [0, 1, 2, 3] who := mem_regionsOf.2 (.inr (.inr (.inl rfl)))
      have base : ∀ {i}, i < 4 → input ≤ ε.base (i + 1) ∧ ε.base (i + 1) < 2 ^ 41 := fun {i} hi => by
        rw [eb, base_acct (by omega)]; have := B.small hi; omega
      have bp : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41 := by
        rw [eb]; show input ≤ D + 1 ∧ D + 1 < 2 ^ 41; have := B.walked.low; have := B.walked.high; omega
      have ow : ∀ {i o : Nat} {x : UInt64}, i < 4 → wd g (A i + o) = some x → (V.old .b8 (i + 1) o).val ε = x := fun hi e => old_word eb e0 (by omega) e
      have va : (was 2 dAmount).val ε = ya := ow (i := 1) (by decide) a1
      have vr : (was 1 vReclaimed).val ε = rc := ow (i := 0) (by decide) r1
      have vd : (was 1 vDeposited).val ε = dp := ow (i := 0) (by decide) d1
      have vt : (was 1 vTaken).val ε = tk := ow (i := 0) (by decide) t1
      have vl : (lam 1).val ε = lv := ow (i := 0) (by decide) v1
      have vk : (lam 3).val ε = lk := ow (i := 2) (by decide) lk1
      have vc : (lam 2).val ε = lr := ow (i := 1) (by decide) lr1
      have vp : (lam (who 3 + 1)).val ε = lp := ow lt3 lp1
      -- Words of two accounts that are the same.
      have both : ∀ {i o p : Nat}, i < 4 → o + 32 ≤ aData + growth → (∀ j, j < 4 → wd g (A i + (o + 8 * j)) = dw g (A 1) (p + 8 * j)) → ∀ f ∈ eqs (i + 1) o 2 (aData + p), ∃ x ∈ f, x.holds ε := fun {i o p} hi ho e =>
        eqs_hold fun j hj => by
          obtain ⟨x, hx⟩ := W.there B hi (o := o + 8 * j) (by omega)
          have hy := (e j hj).symm.trans hx
          rw [ow hi hx, ow (i := 1) (o := aData + p + 8 * j) (by decide) (by rw [Nat.add_assoc]; exact hy)]
      have hh := List.all_eq_true.mp h x hx
      rcases (Bool.or_eq_true_iff.1 hh).imp_left Bool.or_eq_true_iff.1 with (hp' | hf) | hz
      · refine plain_met (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts
          (shape_facts B eb e0) (vault_facts W B eb e0 (by decide) here hV (by rw [froz]; rfl))) (owner_facts W B eb e0 (i := 1) (by decide) own)) (one_holds (ge_fact ?_))) (one_holds (eq_fact ?_))) (one_holds (le_fact ?_)))
          (both (i := 2) (by decide) (by decide) back)) (both (i := who 3) lt3 (by decide) (by rw [← e3]; exact paid))) (keys_differ W B eb e0 (i := 2) (k := 0) (by decide) (by decide) k0)) (one_holds (ne_fact ?_)))
          (one_holds (ne_fact ?_))) (one_holds (le_fact ?_))) (one_holds (le_fact ?_))) (one_holds (le_fact ?_))) (one_holds (le_fact ?_))) (one_holds (le_fact ?_)))
          (keys_differ W B eb e0 (i := 1) (k := who 3) (by decide) lt3 ?_)) (one_holds (le_fact ?_))) hp'
        · have ln : (Acc.mk g (A 1)).len = ((V.old .b8 2 aLen).val ε).toNat := by
            obtain ⟨x, hx⟩ := W.there B (i := 1) (by decide) (o := aLen) (by decide)
            rw [ow (i := 1) (by decide) hx]; show ((wd g (A 1 + aLen)).getD 0).toNat = _; rw [hx]; rfl
          rw [← ln]; exact E.size
        · exact ow (i := 1) (o := aData) (by decide) tag
        · rw [show (was 1 vInbox).val ε = ib from ow (i := 0) (by decide) i1, show (was 2 dIndex).val ε = .ofNat i from ow (i := 1) (by decide) E.index, lit_toNat small]; omega
        · intro e
          have e : UInt64.ofNat (ε.base (who 3 + 1) + 0) = .ofNat (ε.base (0 + 1) + 0) := e
          have e := congrArg UInt64.toNat e
          have := base lt3; have := base (i := 0) (by decide)
          rw [lit_toNat (by omega), lit_toNat (by omega), eb, base_acct (by omega), base_acct (by omega)] at e
          exact n30 (e3.trans (by simpa using e))
        · intro e
          obtain ⟨x, hx⟩ := W.there B (i := 1) (by decide) (o := aData + dKind) (by decide)
          rw [show (was 2 dKind).val ε = x from ow (i := 1) (by decide) hx] at e
          exact kind (hx.trans (congrArg some e))
        · rw [vt, vd]; omega
        · show ((was 2 dAmount).val ε).toNat ≤ (0xffffffffffffffff - (was 1 vReclaimed).val ε).toNat
          have := dp.toNat_lt
          rw [va, vr, most_sub]; omega
        · show ((was 1 vReclaimed).val ε + (was 2 dAmount).val ε).toNat ≤ ((was 1 vDeposited).val ε - (was 1 vTaken).val ε).toNat
          have := dp.toNat_lt
          rw [va, vr, vd, vt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), UInt64.toNat_add]; omega
        · rw [va, vl]; omega
        · show ((was 2 dAmount).val ε).toNat ≤ (0xffffffffffffffff - (lam 3).val ε).toNat
          rw [va, vk, most_sub]; omega
        · intro e; exact k3 (by unfold keyOf_ at e ⊢; rw [e3]; exact e.symm)
        · show ((lam 2).val ε).toNat ≤ (0xffffffffffffffff - V.val ε (if who 3 = 2 then .bin .add (lam 3) (was 2 dAmount) else lam (who 3 + 1))).toNat
          rw [vc, most_sub]
          split
          · show _ ≤ 2 ^ 64 - 1 - ((lam 3).val ε + (was 2 dAmount).val ε).toNat
            rw [vk, va, add3]; omega
          · rw [vp]; omega
      · refine at_met Sv T W B eb e0 R (v := 0) (r := 1) (q := 2) (num := leB 8 (.ofNat i)) ⟨by decide, w0, by decide⟩ (by decide) (mem (i := 1) (by decide) w1) (base (i := 1) (by decide)) (by decide) (by decide) ?_ at_.2 hf
        have e : ε.at_ 2 (aData + dIndex) = .ofNat (A 1 + (aData + dIndex)) := by unfold Env.at_; rw [eb]; exact congrArg (fun a => UInt64.ofNat (a + _)) (base_acct (i := 1) (by decide))
        rw [e, bytes_word, wAt_load B.flat E.index]
      · exact wipe_at Sv B W eb e0 (i := 1) (by decide) hz
    -- What the account has now.
    have m3 : 3 ∈ regionsOf [0, 1, 2, 3] who := mem_regionsOf.2 (.inr (.inr (.inr ⟨2, by decide, w2, rfl⟩)))
    have after := st.holds.word st.reach (w := .b8) (r := 3) (o := aLamports) m3 (by decide) (by decide) has
    rw [show ε.at_ 3 aLamports = .ofNat (A 2 + aLamports) by unfold Env.at_; rw [eb]; exact congrArg (fun a => UInt64.ofNat (a + _)) (base_acct (i := 2) (by decide))] at after
    refine ⟨g', n, lk, _, r, ends_of st e0 (mem_regionsOf.2 (.inl rfl)) rfl tagged, by rw [to_]; exact is, lk1, after, ?_⟩
    have va : (was 2 dAmount).val ε = ya := old_word eb e0 (i := 1) (by decide) a1
    have vk : (lam 3).val ε = lk := old_word eb e0 (i := 2) (by decide) lk1
    have vc : (lam 2).val ε = lr := old_word eb e0 (i := 1) (by decide) lr1
    unfold reclaimHas
    split
    · show _ ≤ ((lam 3).val ε + (was 2 dAmount).val ε + (lam 2).val ε).toNat
      rw [vk, va, vc, UInt64.toNat_add, add3]; omega
    · show _ ≤ ((lam 3).val ε + (was 2 dAmount).val ε).toNat
      rw [vk, va, add3]; exact Nat.le_refl _
  · cases h
end

/-! ## A bit in an account -/

section
variable {S : Runtime} {d r a j o : Nat} {m : GuestMem} {place nth : E} {v x : UInt64}

/-- **A bit that is not set is found so**: `place` is the byte's address less `o`, and `nth` the bit's number in it. -/
theorem free_goes (F : Flat m) (ho : o < 32768) (pv : place.val m = some (.ofNat (a + j / 8))) (nv : nth.val m = some v) (n7 : v.toNat = j % 8) (hx : m.load .b1 (.ofNat (a + o + j / 8)) = some x)
    (free : bitOf m (a + o) j = false) : Thru S d (must r (Kit.eq (.bin .and (.bin .rsh (w1 place o) nth) 1) 0)) m m := by
  have pt : UInt64.ofNat (a + j / 8) + off (.ofNat o) = .ofNat (a + o + j / 8) := by rw [off_nat ho, ofNat_add]; exact congrArg _ (by omega)
  have n6 : (v &&& 63).toNat % 64 = j % 8 := by rw [UInt64.toNat_and, n7, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have xn : x.toNat = ((memOf m).byte (.ofNat (a + o + j / 8))).toNat := by
    rw [show x = ((memOf m).byte (.ofNat (a + o + j / 8))).toUInt64 from (load_some F hx).2, UInt8.toNat_toUInt64]
  have z : (x >>> (v &&& 63)) &&& 1 = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, n6, Nat.shiftRight_eq_div_pow, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod, xn]
    unfold bitOf at free
    rw [Nat.testBit_eq_decide_div_mod_eq] at free
    have := of_decide_eq_false free
    show _ = 0
    omega
  have lx : (w1 place o).val m = some x := by
    show (place.val m).bind (fun a => m.load .b1 (a + off (.ofNat o))) = _
    rw [pv, Option.bind_some, pt, hx]
  refine Thru.held (s := .refuse r) (t := Kit.eq (.bin .and (.bin .rsh (w1 place o) nth) 1) 0) ?_
  show ((((w1 place o).val m).bind fun a => (nth.val m).map fun n => a >>> (n &&& 63)).bind fun a => some (a &&& 1)).bind (fun a => some (evalJcc64 .eq a 0)) = _
  rw [lx, nv]
  show some (((x >>> (v &&& 63)) &&& 1) == 0) = _
  rw [z]; rfl

/-- And is set, whatever the byte was. -/
theorem mark_goes (F : Flat m) (ho : o < 32768) (pv : place.val m = some (.ofNat (a + j / 8))) (nv : nth.val m = some v) (hx : m.load .b1 (.ofNat (a + o + j / 8)) = some x)
    (big : 2 ^ 32 ≤ (UInt64.ofNat (a + o + j / 8)).toNat) : ∃ u m', m.store .b1 (.ofNat (a + o + j / 8)) u = some m' ∧ Thru S d (.st .b1 place o (.bin .or (w1 place o) (.bin .lsh 1 nth))) m m' := by
  have pt : UInt64.ofNat (a + j / 8) + off (.ofNat o) = .ofNat (a + o + j / 8) := by rw [off_nat ho, ofNat_add]; exact congrArg _ (by omega)
  have lx : (w1 place o).val m = some x := by
    show (place.val m).bind (fun a => m.load .b1 (a + off (.ofNat o))) = _
    rw [pv, Option.bind_some, pt, hx]
  obtain ⟨m', hm⟩ := store_some F (x ||| (1 <<< (v &&& 63))) (load_some F hx).1 big
  refine ⟨_, m', hm, Thru.now fun n => ?_⟩
  show Res.of ((place.val m).bind fun a => ((w1 place o).val m |>.bind fun x => ((nth.val m).map fun n => (1 : UInt64) <<< (n &&& 63)).map (x ||| ·)).bind fun v => m.store .b1 (a + off (.ofNat o)) v) = _
  rw [pv, lx, nv, Option.bind_some, Option.bind_some, Option.map_some, Option.map_some, Option.bind_some, pt, hm]; rfl
end

/-! ## An exit claimed -/

/-- The siblings of the place `i` in the tree over the leaves `f`, from the leaf up: what whoever knows the batch's exits sends. -/
def treeSibs (H : Comp) : Nat → (Nat → Dg) → Nat → List Dg
  | 0, _, _ => []
  | n + 1, f, i => f (if i % 2 = 1 then i - 1 else i + 1) :: treeSibs H n (up H f) (i / 2)

theorem climb_sibs (H : Comp) : ∀ (n : Nat) (f : Nat → Dg) (i : Nat), i < 2 ^ n → climb H (treeSibs H n f i) i (f i) = treeRoot H n f
  | 0, f, i, h => by obtain rfl : i = 0 := by simpa using h
                     rfl
  | n + 1, f, i, h => by
    have ih := climb_sibs H n (up H f) (i / 2) (by rw [Nat.pow_succ] at h; omega)
    show climb H (treeSibs H n (up H f) (i / 2)) (i / 2) _ = treeRoot H n (up H f)
    rw [← ih]; congr 1
    unfold up
    by_cases c : i % 2 = 1
    · simp only [c, ite_true]; rw [show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega]
    · simp only [c, ite_false]; rw [show 2 * (i / 2) = i by omega]

/-- The instruction's data at `D` show the exit `e` of the batch `s` of the vault `V`, in place `i` among its exits `es`, with the siblings of that place. -/
structure ShowsExit (K : List UInt8 → Nat → UInt64) (g : GuestMem) (D : Nat) (V : Dg) (s i : Nat) (es : List Exit) (e : Exit) : Prop where
  seq : wd g (D + cSeq) = some (.ofNat s)
  index : g.load .b4 (.ofNat (D + cIndex)) = some (.ofNat i)
  amount : wd g (D + cAmount) = some e.n
  kind : wd g (D + cKind) = some e.kind
  what : dgOf g (.ofNat (D + cWhat)) = e.what
  path : sibsOf g D = treeSibs (nodeH K) 8 (leaves K V (.ofNat s) es) i

def claimCap : Nat → Nat := capOf 317
def claimU (who : Nat → Nat) : List Nat := regionsOf [0, 1, 2, 3] who
def rootSpans : List Span := [⟨0, slices - heap, some 192⟩, ⟨0, nameAt 1 - heap, some 8⟩, ⟨0, xNode - heap, some 32⟩]
def bitSpan : List Span := [⟨2, sf bClaimed, some 32⟩]

/-- What is asked before the root, and of the exit's place; who paid for the record is account `p`. -/
def lookAsks (p : Nat) : List (List Fact) :=
  let d (j : Nat) : V := .bin .xor (.old .b8 3 (aOwner + 8 * j)) (.old .b8 rProg (0 + 8 * j))
  shapeAsks 4 317 ++ nes 3 aKey 1 aKey ++ nes 3 aKey 2 aKey ++ [[⟨.ne, .ptr (p + 1) 0, .ptr 1 0, true⟩]] ++ [[⟨.ne, .ptr (p + 1) 0, .ptr 2 0, true⟩]] ++
  [[⟨.eq, .old .b8 rData cKind, .lit 0, true⟩, ⟨.eq, .old .b8 rData cKind, .lit 3, true⟩]] ++
  [[⟨.ne, .bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3)), .lit 0, true⟩, ⟨.lt, .old .b8 3 aLen, .lit 8, true⟩, ⟨.ne, .old .b8 3 aData, .lit shellTag, true⟩]] ++
  oursAsks 1 ++ eqs 2 aOwner rProg 0 ++ [[⟨.lt, .old .b4 rData cIndex, .lit 256, true⟩]] ++ [[⟨.eq, .old .b8 2 aLen, .lit (.ofNat batchLen), true⟩]] ++
  [(List.range 4).map fun j => ⟨.ne, .old .b8 3 (aKey + 8 * j), .lit (textAt j), true⟩]
/-- And of what it pays. -/
def payAsks (p : Nat) : List (List Fact) :=
  [[⟨.le, Life.asked, was 2 bLeft, true⟩]] ++ [[⟨.le, Life.asked, .bin .sub most (was 1 vClaimed), true⟩]] ++ [[⟨.le, .bin .add (was 1 vClaimed) Life.asked, was 1 vExited, true⟩]] ++ [[⟨.le, Life.asked, lam 1, true⟩]] ++
  [[⟨.le, Life.asked, .bin .sub most (lam 3), true⟩]] ++ nes 2 aKey (p + 1) aKey ++ [[⟨.le, lam 2, .bin .sub most (if p = 2 then .bin .add (lam 3) Life.asked else lam (p + 1)), true⟩]]
/-- Whether something is left in the record. -/
def leftFact (c : Bool) : Fact := ⟨.ne, .bin .sub (was 2 bLeft) Life.asked, .lit 0, c⟩
/-- Whether the exit's place is on the left at level `l`. -/
def sideFact (l : Nat) (c : Bool) : Fact := ⟨.eq, .bin .and (.bin .rsh (.old .b4 rData cIndex) (.lit (.ofNat l))) (.lit 1), .lit 0, c⟩
def claimHas (p : Nat) (c : Bool) : V := if c = false ∧ p = 2 then .bin .add (.bin .add (lam 3) Life.asked) (lam 2) else .bin .add (lam 3) Life.asked

/-- The text of the root's path, by levels. -/
def levelText (l : Nat) : List Stm := if l < 7 then (exitRootF.list.drop (3 + l)).take 1 else exitRootF.list.drop 10
theorem levels_are : exitRootF.list = exitRootF.list.take 3 ++ (List.range 8).flatMap levelText := rfl

def claimA (who : Nat → Nat) : Way × List Need := (walks (claimU who) claimCap 400 1 (claim.list.take 12) ⟨begins [0, 1, 2, 3] who, [], [], []⟩).getD default
def claimB (who : Nat → Nat) : Way × List Need := (walks (claimU who) claimCap 400 1 ((exitTaken.list.drop 1).take 1) ((claimA who).1.loose rootSpans [])).getD default
def claimE (who : Nat → Nat) (c : Bool) : Way × List Need := (walks (claimU who) claimCap 400 1 (exitTaken.list.drop 3 ++ claim.list.drop 15) ((claimB who).1.loose bitSpan [c])).getD default

/-- A piece of the root's path writes its own words, and needs what `ok` says. -/
def pieceFits (who : Nat → Nat) (ss : List Stm) (ps : List Bool) (ok : Need → Bool) : Bool := match walks (claimU who) claimCap 400 2 ss ((claimA who).1.loose rootSpans ps) with
  | some x => within rootSpans (claimA who).1.sym.cells x.1.sym.cells && x.2.all ok
  | none => false

def points (s : Sym) (l : List (Nat × Nat × Nat)) : Bool := l.all fun x => decide (heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768) && decide (Sym.look .b8 0 (x.1 - heap) s.cells = some (.ptr x.2.1 x.2.2))

def claimFits (who : Nat → Nat) : Bool :=
  decide (walks (claimU who) claimCap 400 1 (claim.list.take 12) ⟨begins [0, 1, 2, 3] who, [], [], []⟩ = some (claimA who)) &&
  (claimA who).2.all (fun x => x.plain (lookAsks (who 3)) || (x.isFind "SSQBATCH" 1 rData cSeq 8 || x.isKey 2 "SSQBATCH" 1 rData cSeq 8)) && (claimA who).1.sym.cells.all Cell.inHeap &&
  points (claimA who).1.sym [(xVault, 1, 0), (dataAt, rData, 0), (xTo, 3, aKey)] && points ((claimA who).1.loose rootSpans []).sym [(xBatch, 2, 0), (dataAt, rData, 0)] &&
  decide (walks (claimU who) claimCap 400 1 ((exitTaken.list.drop 1).take 1) ((claimA who).1.loose rootSpans []) = some (claimB who)) && (claimB who).2.all (fun x => x.plain (eqs (who 3 + 1) aKey 2 (sf bPayer))) &&
  points (claimB who).1.sym [(xBatch, 2, 0), (dataAt, rData, 0)] && (claimB who).1.sym.cells.all Cell.inHeap
def claimPays (who : Nat → Nat) (c : Bool) : Bool :=
  decide (walks (claimU who) claimCap 400 1 (exitTaken.list.drop 3 ++ claim.list.drop 15) ((claimB who).1.loose bitSpan [c]) = some (claimE who c)) &&
  (claimE who c).2.all (fun x => x.plain ([leftFact c] :: payAsks (who 3)) || x.isWipe 2) && decide (Sym.look .b8 3 aLamports (claimE who c).1.sym.cells = some (claimHas (who 3) c)) && tagHeld (claimE who c).1
def claimClimbs (who : Nat → Nat) : Bool :=
  pieceFits who (exitRootF.list.take 3) [] (fun x => x.isHash (claimU who) claimCap) &&
  (List.range 8).all fun l => [true, false].all fun c => pieceFits who (levelText l) [c] fun x => x.isHash (claimU who) claimCap || x.plain [[sideFact l c]]

theorem claim_way {who : Nat → Nat} (hw : who = id ∨ who = payerToo) : claimFits who = true ∧ (∀ c, claimPays who c = true) ∧ claimClimbs who = true := by
  rcases hw with rfl | rfl
  · exact ⟨by decide +kernel, fun c => by cases c <;> decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, fun c => by cases c <;> decide +kernel, by decide +kernel⟩

section
variable {S : Runtime} {d : Nat} {m : GuestMem} {D a : Nat} {ix : UInt64}

/-- The place of the exit's bit, and its number in the byte. -/
def bitPlace : E := at_ xBatch + .bin .rsh (w4 ixd cIndex) 3
def bitNth : E := .bin .and (w4 ixd cIndex) 7

theorem bit_place (pb : wd m xBatch = some (.ofNat a)) (pd : wd m dataAt = some (.ofNat D)) (hix : m.load .b4 (.ofNat (D + cIndex)) = some ix) :
    bitPlace.val m = some (.ofNat (a + ix.toNat / 8)) ∧ bitNth.val m = some (ix &&& 7) ∧ UInt64.ofNat (a + ix.toNat / 8) + off (.ofNat (sf bClaimed)) = .ofNat (a + (sf bClaimed + ix.toNat / 8)) := by
  have iv : (w4 ixd cIndex).val m = some ix := by rw [w4, show ixd = at_ dataAt from rfl, ld_at pd, off_nat (by decide), ofNat_add, hix]
  have := ix.toNat_lt
  refine ⟨?_, ?_, ?_⟩
  · show ((at_ xBatch).val m).bind (fun x => (((w4 ixd cIndex).val m).bind fun i => some (i >>> ((3 : UInt64) &&& 63))).map (x + ·)) = _
    rw [at_val, pb, iv]
    have : ix >>> ((3 : UInt64) &&& 63) = .ofNat (ix.toNat / 8) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight, show ((3 : UInt64) &&& 63).toNat % 64 = 3 from by decide, lit_toNat (by omega), Nat.shiftRight_eq_div_pow]
    simp only [Option.bind_some, Option.map_some, this, ofNat_add]
  · show ((w4 ixd cIndex).val m).bind (fun i => some (i &&& 7)) = _; rw [iv]; rfl
  · rw [off_nat (by decide), ofNat_add]; exact congrArg _ (by omega)

/-- **A claim of an exit whose bit is not set goes on.** -/
theorem bit_goes (F : Flat m) (pb : wd m xBatch = some (.ofNat a)) (pd : wd m dataAt = some (.ofNat D)) (hix : m.load .b4 (.ofNat (D + cIndex)) = some ix) {x : UInt64}
    (hx : m.load .b1 (.ofNat (a + (sf bClaimed + ix.toNat / 8))) = some x) (free : taken m a ix.toNat = false) : Thrus S d (exitTaken.list.take 1) m m := by
  obtain ⟨pv, nv, pt⟩ := bit_place pb pd hix
  have n7 : (ix &&& 7).toNat = ix.toNat % 8 := by rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨m, free_goes (r := 275) (o := sf bClaimed) F (by decide) pv nv n7 (by rw [Nat.add_assoc]; exact hx) (by rw [← free]; unfold bitOf taken; rw [Nat.add_assoc]), rfl⟩

/-- And sets it, whatever the byte was. -/
theorem bit_sets (F : Flat m) (pb : wd m xBatch = some (.ofNat a)) (pd : wd m dataAt = some (.ofNat D)) (hix : m.load .b4 (.ofNat (D + cIndex)) = some ix) {x : UInt64}
    (hx : m.load .b1 (.ofNat (a + (sf bClaimed + ix.toNat / 8))) = some x) (big : 2 ^ 32 ≤ (UInt64.ofNat (a + (sf bClaimed + ix.toNat / 8))).toNat) :
    ∃ v m', m.store .b1 (.ofNat (a + (sf bClaimed + ix.toNat / 8))) v = some m' ∧ Thrus S d ((exitTaken.list.drop 2).take 1) m m' := by
  obtain ⟨pv, nv, -⟩ := bit_place pb pd hix
  obtain ⟨u, m', hm, r⟩ := mark_goes (S := S) (d := d) (o := sf bClaimed) F (by decide) pv nv (by rw [Nat.add_assoc]; exact hx) (by rw [Nat.add_assoc]; exact big)
  exact ⟨u, m', by rw [← Nat.add_assoc]; exact hm, m', r, rfl⟩

/-- **The root shown is the record's**, so the exit is for whom it is shown. -/
theorem root_goes (F : Flat m) (pb : wd m xBatch = some (.ofNat a)) (e : dgOf m (.ofNat xNode) = dgOf m (.ofNat (a + sf bExits))) (rd : ∀ j, j < 4 → (∃ x, wd m (xNode + 8 * j) = some x) ∧ ∃ x, wd m (a + sf bExits + 8 * j) = some x) :
    Thrus S d ((claim.list.drop 13).take 1) m m := by
  have w : ∀ j, j < 4 → (rootDiff j).val m = some 0 := fun j hj => by
    obtain ⟨⟨x, hx⟩, y, hy⟩ := rd j hj
    have ex : (w8 (lit xNode) (8 * j)).val m = some x := by
      show m.load .b8 (.ofNat xNode + off (.ofNat (8 * j))) = _
      rw [off_nat (by omega), ofNat_add]; exact hx
    have ey : (w8 (at_ xBatch) (sf bExits + 8 * j)).val m = some y := by
      rw [w8, ld_at pb, off_nat (by have : sf bExits = 128 := rfl; omega), ofNat_add, ← Nat.add_assoc]; exact hy
    have xy : x = y := by
      have h1 : wAt m (.ofNat xNode + .ofNat (8 * j)) = x := wAt_load F (by rw [ofNat_add]; exact hx)
      have h2 : wAt m (.ofNat (a + sf bExits) + .ofNat (8 * j)) = y := wAt_load F (by rw [ofNat_add]; exact hy)
      rw [← h1, ← h2]
      simp only [dgOf, dg4, Dg.mk.injEq] at e
      obtain ⟨e0, e1, e2, e3⟩ := e
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> apply UInt64.toBitVec_inj.1 <;> assumption
    show ((w8 (lit xNode) (8 * j)).val m).bind (fun a => ((w8 (at_ xBatch) (sf bExits + 8 * j)).val m).map (a ^^^ ·)) = _
    rw [ex, ey, xy]; simp
  refine ⟨m, Thru.held (t := rootTest) (s := settlerPart) ?_, rfl⟩
  show ((((rootDiff 0).val m).bind fun a => ((rootDiff 1).val m).map (a ||| ·)).bind fun a => (((rootDiff 2).val m).bind fun b => ((rootDiff 3).val m).map (b ||| ·)).map (a ||| ·)).bind (fun a => some (evalJcc64 .eq a 0)) = _
  rw [w 0 (by decide), w 1 (by decide), w 2 (by decide), w 3 (by decide)]; rfl

theorem Thrus.cut : ∀ {a b : List Stm} {g g' : GuestMem}, Thrus S d (a ++ b) g g' → ∃ m, Thrus S d a g m ∧ Thrus S d b m g'
  | [], _, g, _, h => ⟨g, rfl, h⟩
  | _ :: _, _, _, _, ⟨u, h1, h2⟩ => by obtain ⟨m, k1, k2⟩ := Thrus.cut h2; exact ⟨m, ⟨u, h1, k1⟩, k2⟩
end

theorem points_ok {ε : Env} {U : List Nat} {C : Nat → Nat} {s : Sym} {m : GuestMem} (H : Holds ε U s m) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {l : List (Nat × Nat × Nat)} (h : points s l = true) {p r o : Nat} (hm : (p, r, o) ∈ l) :
    wd m p = some (.ofNat (ε.base r + o)) := by
  have := List.all_eq_true.mp h _ hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact H.hword R h0 c0 this.1.1 this.1.2 this.2

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g : GuestMem} {D : Nat} {A L : Nat → Nat} {P : Port} {Bs : List (List Exit)} {rent : Nat}

section
variable {ε : Env}

theorem old_data (eb : ε.base = baseOf A D 317) (e0 : ε.g0 = g) {w : MemWidth} {o : Nat} {x : UInt64} (h : g.load w (.ofNat (D + o)) = some x) : (V.old w rData o).val ε = x := by
  show (ε.g0.load w (.ofNat (ε.base rData + o))).getD 0 = x
  rw [eb, e0, show g.load w (.ofNat (baseOf A D 317 rData + o)) = some x from h]; rfl

theorem ptr_differ (B : Began g0 g 4 A L D 317) (eb : ε.base = baseOf A D 317) {i j : Nat} (hi : i < 4) (hj : j < 4) (ne : A i ≠ A j) : (V.ptr (i + 1) 0).val ε ≠ (V.ptr (j + 1) 0).val ε := by
  intro e
  have e : UInt64.ofNat (ε.base (i + 1) + 0) = .ofNat (ε.base (j + 1) + 0) := e
  have e := congrArg UInt64.toNat e
  have := B.small hi; have := B.small hj
  rw [eb, base_acct (by omega), base_acct (by omega), lit_toNat (by omega), lit_toNat (by omega)] at e
  exact ne (by simpa using e)

theorem look_facts (B : Began g0 g 4 A L D 317) (W : Whole g D 317) (eb : ε.base = baseOf A D 317) (e0 : ε.g0 = g) (here : OurVault (progOf g D 317) ⟨g, A 0⟩) (own : (Acc.mk g (A 1)).own (progOf g D 317))
    (len : (Acc.mk g (A 1)).len = batchLen) {i : Nat} (lt : i < 256) {k : UInt64} (hk : wd g (D + cKind) = some k) (kind : k = .ofNat kValue ∨ k = .ofNat kBack) (hi : g.load .b4 (.ofNat (D + cIndex)) = some (.ofNat i))
    (land : (Acc.mk g (A 2)).own (progOf g D 317) → 8 ≤ (Acc.mk g (A 2)).len → (Acc.mk g (A 2)).w 0 ≠ some shellTag) (k0 : keyOf_ g A 2 ≠ keyOf_ g A 0) (k1 : keyOf_ g A 2 ≠ keyOf_ g A 1) (kn : keyOf_ g A 2 ≠ whoever)
    {p : Nat} (hp : p < 4) (n0 : A p ≠ A 0) (n1 : A p ≠ A 1) : ∀ f ∈ lookAsks p, ∃ x ∈ f, x.holds ε := by
  have ow : ∀ {i o : Nat} {x : UInt64}, i < 4 → wd g (A i + o) = some x → (V.old .b8 (i + 1) o).val ε = x := fun hi e => old_word eb e0 (by omega) e
  have len_ : ∀ {i}, i < 4 → ((V.old .b8 (i + 1) aLen).val ε) = .ofNat (Acc.mk g (A i)).len := fun {i} hi => by
    obtain ⟨x, hx⟩ := W.there B hi (o := aLen) (by decide)
    rw [ow hi hx]; show x = .ofNat ((wd g (A i + aLen)).getD 0).toNat; rw [hx, Option.getD_some, UInt64.ofNat_toNat]
  have ln2 : (Acc.mk g (A 2)).len < 2 ^ 64 := UInt64.toNat_lt _
  have kd := old_data (o := cKind) eb e0 hk
  refine and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (shape_facts B eb e0) (keys_differ W B eb e0 (i := 2) (k := 0) (by decide) (by decide) k0))
    (keys_differ W B eb e0 (i := 2) (k := 1) (by decide) (by decide) k1)) (one_holds (ne_fact (ptr_differ B eb hp (j := 0) (by decide) n0)))) (one_holds (ne_fact (ptr_differ B eb hp (j := 1) (by decide) n1)))) ?_) ?_)
    (ours_facts W B eb e0 (by decide) here)) (owner_facts W B eb e0 (i := 1) (by decide) own)) (one_holds (lt_fact ?_))) (one_holds (eq_fact ?_))) ?_
  · intro f hf
    cases List.mem_singleton.1 hf
    rcases kind with rfl | rfl
    · exact ⟨_, List.mem_cons_self, eq_fact kd⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), eq_fact kd⟩
  · intro f hf
    cases List.mem_singleton.1 hf
    by_cases o : (Acc.mk g (A 2)).own (progOf g D 317)
    · by_cases z : 8 ≤ (Acc.mk g (A 2)).len
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), ne_fact fun e => land o z ?_⟩
        obtain ⟨x, hx⟩ := W.there B (i := 2) (by decide) (o := aData) (by decide)
        rw [ow (i := 2) (by decide) hx] at e
        exact hx.trans (congrArg some e)
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, lt_fact ?_⟩
        rw [len_ (i := 2) (by decide), lit_toNat ln2]; show _ < 8; omega
    · refine ⟨_, List.mem_cons_self, ne_fact fun e => o ((own_iff W B (i := 2) (by decide)).2 fun j hj x hx y hy => ?_)⟩
      obtain ⟨z0, z1, z2, z3⟩ := zero_or e
      have z : ∀ j, j < 4 → (V.old .b8 3 (aOwner + 8 * j)).val ε = (V.old .b8 rProg (0 + 8 * j)).val ε := fun j hj => by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> assumption
      have := z j hj
      rwa [ow (i := 2) (by decide) hx, old_prog eb e0 (by rw [Nat.zero_add]; exact hy)] at this
  · rw [old_data (o := cIndex) eb e0 hi, lit_toNat (by omega)]; exact lt
  · rw [len_ (i := 1) (by decide), len]; rfl
  · intro f hf
    cases List.mem_singleton.1 hf
    obtain ⟨j, hj, ne⟩ : ∃ j, j < 4 ∧ wAt g (.ofNat (A 2 + aKey) + .ofNat (8 * j)) ≠ textAt j :=
      Classical.byContradiction fun n => kn (show _ = dg4 textAt from dg4_congr fun j hj => Classical.byContradiction fun e => n ⟨j, hj, e⟩)
    exact ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, ne_fact (by rw [old_wAt W B eb e0 (i := 2) (by decide) (by have : aKey = 8 := rfl; have : aData + growth = 10328 := rfl; omega)]; exact ne)⟩

theorem pay_facts (B : Began g0 g 4 A L D 317) (W : Whole g D 317) (eb : ε.base = baseOf A D 317) (e0 : ε.g0 = g) (hV : Held P rent g (A 0)) (hP : Paid P g (A 0)) (kp : Kept' P.v) {n : UInt64} {j : Nat} {to : Dg}
    (ha : wd g (D + cAmount) = some n) (is : P.v.exits[j]? = some (to, n.toNat)) (fresh : j ∉ P.v.claimed) {xl : UInt64} (hl : wd g (A 1 + sf bLeft) = some xl) (left : n.toNat ≤ xl.toNat)
    (few : ∀ i, i < 4 → ∀ x, wd g (A i + aLamports) = some x → x.toNat < 2 ^ 62) {p : Nat} (hp : p < 4) (k3 : keyOf_ g A p ≠ keyOf_ g A 1) : ∀ f ∈ payAsks p, ∃ x ∈ f, x.holds ε := by
  have ow : ∀ {i o : Nat} {x : UInt64}, i < 4 → wd g (A i + o) = some x → (V.old .b8 (i + 1) o).val ε = x := fun hi e => old_word eb e0 (by omega) e
  obtain ⟨xc, c1, c2⟩ := hP.claimed
  obtain ⟨xe, e1, e2⟩ := hV.exited
  obtain ⟨lv, v1, v2⟩ := hV.lamports
  have big : aLamports + 8 ≤ aData + growth := by decide
  obtain ⟨lr, lr1⟩ := W.there B (i := 1) (by decide) big
  obtain ⟨lk, lk1⟩ := W.there B (i := 2) (by decide) big
  obtain ⟨lp, lp1⟩ := W.there B (i := p) hp big
  have fv := few 0 (by decide) lv v1; have fr := few 1 (by decide) lr lr1; have fk := few 2 (by decide) lk lk1; have fp := few _ hp lp lp1
  have rich_ := rich_exit kp is fresh
  have sum : gone P.v.exits 0 P.v.claimed + n.toNat ≤ amt P.v.exits := by
    have h1 := still_ge fresh P.v.exits 0 (Nat.zero_le _) is
    have h2 := gone_still P.v.exits 0 P.v.claimed; omega
  have va : Life.asked.val ε = n := old_data eb e0 ha
  have vb : (was 2 bLeft).val ε = xl := ow (i := 1) (by decide) hl
  have vc : (was 1 vClaimed).val ε = xc := ow (i := 0) (by decide) c1
  have ve : (was 1 vExited).val ε = xe := ow (i := 0) (by decide) e1
  have vl : (lam 1).val ε = lv := ow (i := 0) (by decide) v1
  have vk : (lam 3).val ε = lk := ow (i := 2) (by decide) lk1
  have vr : (lam 2).val ε = lr := ow (i := 1) (by decide) lr1
  have vp : (lam (p + 1)).val ε = lp := ow hp lp1
  have := xe.toNat_lt
  have add3 : (lk + n).toNat = lk.toNat + n.toNat := by rw [UInt64.toNat_add]; omega
  refine and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (one_holds (le_fact ?_)) (one_holds (le_fact ?_))) (one_holds (le_fact ?_))) (one_holds (le_fact ?_))) (one_holds (le_fact ?_)))
    (keys_differ W B eb e0 (i := 1) (k := p) (by decide) hp (Ne.symm k3))) (one_holds (le_fact ?_))
  · rw [va, vb]; exact left
  · show (Life.asked.val ε).toNat ≤ (0xffffffffffffffff - (was 1 vClaimed).val ε).toNat
    rw [va, vc, most_sub]; omega
  · show ((was 1 vClaimed).val ε + Life.asked.val ε).toNat ≤ _
    rw [va, vc, ve, UInt64.toNat_add]; omega
  · rw [va, vl]; omega
  · show (Life.asked.val ε).toNat ≤ (0xffffffffffffffff - (lam 3).val ε).toNat
    rw [va, vk, most_sub]; omega
  · show ((lam 2).val ε).toNat ≤ (0xffffffffffffffff - V.val ε (if p = 2 then .bin .add (lam 3) Life.asked else lam (p + 1))).toNat
    rw [vr, most_sub]
    split
    · show _ ≤ 2 ^ 64 - 1 - ((lam 3).val ε + Life.asked.val ε).toNat
      rw [vk, va, add3]; omega
    · rw [vp]; omega
end

set_option maxHeartbeats 3200000 in
/-- **An exit that a batch let the vault pay is paid**, whoever sends the claim: with the vault, the batch's record, the account that the exit is to, and who paid for the record; the data show the exit and its path.
It has not been claimed. The account that the exit is to is no shell of a departure. -/
theorem claim_accepted (Sv : Serves S) (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K) (B : Began g0 g 4 A L D 317) (W : Whole g D 317) (here : OurVault (progOf g D 317) ⟨g, A 0⟩) (hV : Held P rent g (A 0)) (hP : Paid P g (A 0))
    (kp : Kept' P.v) {s i : Nat} {es : List Exit} {e : Exit} (at_ : At S (progOf g D 317) (keyOf_ g A 0) .batch s (keyOf_ g A 1)) (r : Rec S K Q (progOf g D 317) (keyOf_ g A 0) P Bs (keyOf_ g A 1) ⟨g, A 1⟩)
    (own : (Acc.mk g (A 1)).own (progOf g D 317)) (hs : Bs[s]? = some es) (is : es[i]? = some e) (shows : ShowsExit K g D (keyOf_ g A 0) s i es e) (fresh : before Bs s + i ∉ P.v.claimed)
    (kind : e.kind = .ofNat kValue ∨ e.kind = .ofNat kBack) (to_ : e.to = keyOf_ g A 2) (land : (Acc.mk g (A 2)).own (progOf g D 317) → 8 ≤ (Acc.mk g (A 2)).len → (Acc.mk g (A 2)).w 0 ≠ some shellTag)
    (paid : ∀ j, j < 4 → wd g (A 3 + (aKey + 8 * j)) = dw g (A 1) (bPayer + 8 * j))
    (k0 : keyOf_ g A 2 ≠ keyOf_ g A 0) (k1 : keyOf_ g A 2 ≠ keyOf_ g A 1) (kn : keyOf_ g A 2 ≠ whoever) (k2 : keyOf_ g A 3 ≠ keyOf_ g A 0) (k3 : keyOf_ g A 3 ≠ keyOf_ g A 1)
    (few : ∀ i, i < 4 → ∀ x, wd g (A i + aLamports) = some x → x.toNat < 2 ^ 62) :
    ∃ g' y y', Thru S 1 claim g g' ∧ Ends g g' ∧ P.v.exits[before Bs s + i]? = some (keyOf_ g A 2, e.n.toNat) ∧ wd g (A 2 + aLamports) = some y ∧ wd g' (A 2 + aLamports) = some y' ∧ y.toNat + e.n.toNat ≤ y'.toNat := by
  have h0 : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have F := B.flat
  obtain ⟨tag, blen, es', hs', E⟩ := r.says at_ own
  obtain rfl : es' = es := Option.some.inj (hs'.symm.trans hs)
  have lt : i < es'.length := (List.getElem?_eq_some_iff.1 is).1
  have lt256 : i < 256 := Nat.lt_of_lt_of_le lt E.few
  have ii : (UInt64.ofNat i).toNat = i := lit_toNat (by omega)
  have run := E.run i e is
  have run' : P.v.exits[before Bs s + i]? = some (keyOf_ g A 2, e.n.toNat) := by rw [← to_]; exact run
  obtain ⟨xl, l1, l2⟩ := E.left
  have left : e.n.toNat ≤ xl.toNat := by
    rw [l2]
    exact still_ge fresh (flows es') (before Bs s) (Nat.le_add_right _ _) (to := e.to) (by rw [Nat.add_sub_cancel_left]; unfold flows; rw [List.getElem?_map, is]; rfl)
  have free : taken g (A 1) i = false := by
    cases z : taken g (A 1) i with
    | false => rfl
    | true => exact absurd ((E.bits i lt).1 z) fresh
  have n01 : A 0 ≠ A 1 := fun e => by
    have h1 := here.tag
    rw [show (Acc.mk g (A 0)).w 0 = (Acc.mk g (A 1)).w 0 by rw [e]] at h1
    exact names_apart .batch vaultTag_ (by simp [otherNames]) (Option.some.inj (tag.symm.trans h1))
  obtain ⟨who, hw, q, ⟨w0, w1, w2, w3, lt3, -⟩, e3⟩ := last_two n01 (keys_ne k0) (keys_ne k1) (keys_ne k2) (keys_ne k3)
  have n30 : A (who 3) ≠ A 0 := e3 ▸ keys_ne k2
  have n31 : A (who 3) ≠ A 1 := e3 ▸ keys_ne k3
  have k3' : keyOf_ g A (who 3) ≠ keyOf_ g A 1 := by unfold keyOf_ at k3 ⊢; rwa [e3] at k3
  obtain ⟨f, fp, fc⟩ := claim_way hw
  simp only [claimFits, Bool.and_eq_true, decide_eq_true_eq] at f
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨eA, nA⟩, hA⟩, pA⟩, pA'⟩, eB⟩, nB⟩, pB⟩, hB⟩ := f
  have ai : ∀ i, i < 4 → input ≤ A i ∧ A i + 10328 ≤ D := fun i hi => by
    have := B.small hi; have : aData + growth = 10328 := rfl; omega
  have a0 := ai 0 (by decide); have a1 := ai 1 (by decide); have a2 := ai 2 (by decide)
  have hD := B.walked.high
  have u0 : 0 ∈ claimU who := mem_regionsOf.2 (.inl rfl)
  have ud : rData ∈ claimU who := mem_regionsOf.2 (.inr (.inl rfl))
  have fitR : rootSpans.all (·.fits (claimU who)) = true := by rcases hw with rfl | rfl <;> decide
  have fitB : Span.fits (claimU who) ⟨2, sf bClaimed, some 32⟩ = true := by rcases hw with rfl | rfl <;> decide
  -- What is so of the names, all the way.
  let Good : Env → Prop := fun ε => ε.base = baseOf A D 317 ∧ ε.g0 = g
  have grows : ∀ {ε ε' : Env} {n : Nat}, Good ε → ε.Grows ε' n → Good ε' := fun a G => ⟨G.base.trans a.1, G.g0.trans a.2⟩
  have b2 : ∀ {ε : Env}, Good ε → ε.base 2 = A 1 := fun a => by rw [a.1]; exact base_acct (i := 1) (by decide)
  have bd : ∀ {ε : Env}, Good ε → ε.base rData = D := fun a => by rw [a.1]; rfl
  -- What is asked before the root.
  have metA : ∀ ε, Good ε → Reach ε (claimU who) claimCap → ∀ x ∈ (claimA who).2, x.met S ε (claimU who) := fun ε ⟨eb, e0⟩ R x hx => by
    rcases Bool.or_eq_true_iff.1 (List.all_eq_true.mp nA x hx) with h | h
    · exact plain_met (look_facts B W eb e0 here own blen lt256 shows.kind kind shows.index land k0 k1 kn lt3 n30 n31) h
    · refine at_met Sv T W B eb e0 (Ks := [0, 1, 2, 3]) (who := who) R (v := 0) (r := 1) (q := rData) (num := leB 8 (.ofNat s)) ⟨by decide, w0, by decide⟩ (by decide) ud (by rw [bd ⟨eb, e0⟩]; omega) (by decide) (by decide) ?_ at_.2 h
      rw [show ε.at_ rData cSeq = .ofNat (D + cSeq) by unfold Env.at_; rw [bd ⟨eb, e0⟩], bytes_word, wAt_load F shows.seq]
  have st0 := begins_stands (S := S) (K := [0, 1, 2, 3]) (who := who) B W (by decide) q []
  obtain ⟨ε1, m1, G1, -, rA, st1⟩ := walks_goes (C := claimCap) (U := claimU who) T Y _ eA st0 fun ε' G x hx => metA ε' (grows ⟨rfl, rfl⟩ G) (st0.reach.grows G) x hx
  have g1 : Good ε1 := grows ⟨rfl, rfl⟩ G1
  have Km1 : Keeps [(heap, 32768)] g m1 := by have := st1.holds.only_heap hA; rwa [g1.2] at this
  have st1' := st1.wrote (st1.holds.forget fitR) []
  -- The root.
  have piece : ∀ {ss : List Stm} {ps : List Bool} {ok : Need → Bool}, pieceFits who ss ps ok = true → (∀ ε, Good ε → Reach ε (claimU who) claimCap → ∀ x, ok x = true → x.met S ε (claimU who)) →
      ∀ {ε : Env} {m : GuestMem}, Good ε → Stood S ε (claimU who) claimCap ((claimA who).1.loose rootSpans []) m →
        ∃ ε' m', Good ε' ∧ Thrus S 2 ss m m' ∧ Stood S ε' (claimU who) claimCap ((claimA who).1.loose rootSpans []) m' := by
    intro ss ps ok h met ε m a st
    unfold pieceFits at h
    split at h
    · rename_i x hx
      rw [Bool.and_eq_true] at h
      obtain ⟨ε', m', G, r, st'⟩ := loose_goes T Y (b := x.1) (ns := x.2) fitR hx h.1 st fun ε' G y hy => met ε' (grows a G) (st.reach.grows G) y (List.all_eq_true.mp h.2 y hy)
      exact ⟨ε', m', grows a G, r, st'⟩
    · cases h
  simp only [claimClimbs, Bool.and_eq_true] at fc
  have hashes : ∀ ε, Good ε → Reach ε (claimU who) claimCap → ∀ x : Need, x.isHash (claimU who) claimCap = true → x.met S ε (claimU who) := fun ε _ R x h => hash_met Sv R u0 rfl h
  have levels : ∀ (ls : List Nat), (∀ l ∈ ls, l < 8) → ∀ {ε : Env} {m : GuestMem}, Good ε → Stood S ε (claimU who) claimCap ((claimA who).1.loose rootSpans []) m →
      ∃ ε' m', Good ε' ∧ Thrus S 2 (ls.flatMap levelText) m m' ∧ Stood S ε' (claimU who) claimCap ((claimA who).1.loose rootSpans []) m' := by
    intro ls
    induction ls with
    | nil => intro _ ε m a st; exact ⟨ε, m, a, rfl, st⟩
    | cons l ls ih =>
      intro hl ε m a st
      have h := List.all_eq_true.mp (List.all_eq_true.mp fc.2 l (List.mem_range.2 (hl l List.mem_cons_self))) (((UInt64.ofNat i >>> (UInt64.ofNat l &&& 63)) &&& 1) == 0) (by
        cases (((UInt64.ofNat i >>> (UInt64.ofNat l &&& 63)) &&& 1) == 0) <;> simp)
      obtain ⟨ε1, u1, a1, r1, s1⟩ := piece h (fun ε a R x h => (Bool.or_eq_true_iff.1 h).elim (hashes ε a R x) (plain_met (one_holds (by
        show (((V.old .b4 rData cIndex).val ε >>> (UInt64.ofNat l &&& 63)) &&& 1 == 0) = _
        rw [old_data a.1 a.2 shows.index]; rfl)))) a st
      obtain ⟨ε2, u2, a2, r2, s2⟩ := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) a1 s1
      exact ⟨ε2, u2, a2, r1.append r2, s2⟩
  obtain ⟨εh, mh, gh, rh, sth⟩ := piece fc.1 hashes g1 st1'
  obtain ⟨ε2, m2, g2, rl, st2⟩ := levels (List.range 8) (fun l hl => List.mem_range.1 hl) gh sth
  have climbs : Thru S 2 exitRootF m1 m2 := Thru.of_list (by rw [levels_are]; exact rh.append rl)
  have call9 : Thru S 1 (.call 9) m1 m2 := Thru.called (b := exitRootF) (by decide) rfl climbs
  obtain ⟨N, hN⟩ := climbs
  have Z : Shows m1 (.ofNat (A 0)) (.ofNat D) (.ofNat (A 2 + aKey)) := by
    have k : aKey = 8 := rfl
    have p1 := points_ok st1.holds st1.reach u0 rfl pA (p := xVault) (r := 1) (o := 0) (by simp)
    have p2 := points_ok st1.holds st1.reach u0 rfl pA (p := dataAt) (r := rData) (o := 0) (by simp)
    have p3 := points_ok st1.holds st1.reach u0 rfl pA (p := xTo) (r := 3) (o := aKey) (by simp)
    rw [show ε1.base 1 = A 0 by rw [g1.1]; exact base_acct (i := 0) (by decide)] at p1
    rw [bd g1] at p2
    rw [show ε1.base 3 = A 2 by rw [g1.1]; exact base_acct (i := 2) (by decide)] at p3
    refine ⟨p1, p2, p3, by rw [lit_toNat (by omega)]; omega, by rw [lit_toNat (by omega)]; omega, fun w hw => .inr ?_, by rw [lit_toNat (by omega)]; omega⟩
    have : ∀ w ∈ rootW, w.1 + w.2 ≤ input := by decide
    have := this w hw
    rw [lit_toNat (by omega)]; omega
  obtain ⟨Kr, root⟩ := claimRoot_ok T.tidy hK F Km1 Z (by omega) (by omega) shows.index (hN (N + 1) (Nat.le_succ N))
  have Km2 : Keeps [(heap, 32768)] g m2 := Km1.trans (Kr.widen fun w hw => ⟨_, List.mem_singleton_self _, by revert hw; revert w; decide⟩)
  have far : ∀ {a k : Nat}, input ≤ a → a < 2 ^ 41 → Off [(heap, 32768)] (UInt64.ofNat a).toNat k := fun h h' => by rw [lit_toNat (by omega)]; exact off_heap h
  have ce : claimExit g D (keyOf_ g A 2) = e := by
    unfold claimExit; rw [wAt_load F shows.amount, wAt_load F shows.kind, shows.what, ← to_]
  have se : sf bExits = 128 := rfl
  have sc : sf bClaimed = 232 := rfl
  have ak : aKey = 8 := rfl
  have shown : dgOf m2 (.ofNat xNode) = dgOf m2 (.ofNat (A 1 + sf bExits)) := by
    rw [root, ii, Km1.dg (far (a := A 2 + aKey) (by omega) (by omega)) (by rw [lit_toNat (by omega)]; omega), Km2.dg (far (a := A 1 + sf bExits) (by omega) (by omega)) (by rw [lit_toNat (by omega)]; omega)]
    refine Eq.trans ?_ E.root.symm
    show climb (nodeH K) (sibsOf g D) i (K4 K ((claimExit g D (keyOf_ g A 2)).bytes (keyOf_ g A 0) (wAt g (.ofNat (D + cSeq))) (.ofNat i))) = _
    rw [ce, wAt_load F shows.seq, shows.path, show K4 K (e.bytes (keyOf_ g A 0) (.ofNat s) (.ofNat i)) = leaves K (keyOf_ g A 0) (.ofNat s) es' i by unfold leaves; rw [is]]
    exact climb_sibs _ 8 _ i lt256
  have pb2 : wd m2 xBatch = some (.ofNat (A 1)) := by
    have := points_ok st2.holds st2.reach u0 rfl pA' (p := xBatch) (r := 2) (o := 0) (by simp); rwa [b2 g2] at this
  have pd2 : wd m2 dataAt = some (.ofNat D) := by
    have := points_ok st2.holds st2.reach u0 rfl pA' (p := dataAt) (r := rData) (o := 0) (by simp); rwa [bd g2] at this
  obtain ⟨yh, hh⟩ := W.heap
  obtain ⟨yi, hi⟩ := W.input
  have xn : xNode = 12884904416 := rfl
  have rootStep := root_goes (S := S) (d := 1) Km2.flat pb2 shown fun j hj => ⟨Km2.there F (w := .b8) (load_below F hh (by omega) (by simp only [size]; omega) (.inr (by omega))), by
    rw [Nat.add_assoc]; exact Km2.there F (w := .b8) (W.there B (i := 1) (by decide) (o := sf bExits + 8 * j) (by rw [se]; have : aData + growth = 10328 := rfl; omega))⟩
  -- The exit's bit.
  have there : ∃ x, g.load .b1 (.ofNat (A 1 + (sf bClaimed + i / 8))) = some x := load_below F hi (by omega) (by simp only [size]; omega) (.inl (by omega))
  have idx : ∀ {m : GuestMem}, Keeps [(heap, 32768)] g m → m.load .b4 (.ofNat (D + cIndex)) = some (.ofNat i) := fun k => by
    have : cIndex = 9 := rfl
    rw [k.load F (far (by omega) (by omega))]; exact shows.index
  obtain ⟨x2, hx2⟩ := Km2.there F there
  have free2 : taken m2 (A 1) i = false := by
    rw [← free]; unfold taken
    rw [Km2.byte _ fun ⟨w, hw', p1, p2⟩ => by
      cases List.mem_singleton.1 hw'
      rw [lit_toNat (by omega)] at p1 p2; dsimp only at p1 p2; omega]
  have bitStep := bit_goes (S := S) (d := 1) Km2.flat pb2 pd2 (idx Km2) (by rw [ii]; exact hx2) (by rw [ii]; exact free2)
  -- Who paid for the record.
  obtain ⟨ε3, m3, G3, -, rS, st3⟩ := walks_goes T Y _ eB st2 fun ε' G x hx => by
    obtain ⟨eb, e0⟩ := grows g2 G
    refine plain_met (eqs_hold fun j hj => ?_) (List.all_eq_true.mp nB x hx)
    obtain ⟨x, hx⟩ := W.there B lt3 (o := aKey + 8 * j) (by have : aData + growth = 10328 := rfl; omega)
    have hy : wd g (A 1 + (sf bPayer + 8 * j)) = some x := by
      have := paid j hj
      rw [e3, hx] at this
      rw [show sf bPayer + 8 * j = aData + (bPayer + 8 * j) from Nat.add_assoc _ _ _]; exact this.symm
    rw [old_word (w := .b8) eb e0 (by omega) hx, old_word (w := .b8) (i := 1) eb e0 (by decide) hy]
  have g3 : Good ε3 := grows g2 G3
  have Km3 : Keeps [(heap, 32768)] g m3 := by have := st3.holds.only_heap hB; rwa [g3.2] at this
  have pb3 : wd m3 xBatch = some (.ofNat (A 1)) := by
    have := points_ok st3.holds st3.reach u0 rfl pB (p := xBatch) (r := 2) (o := 0) (by simp); rwa [b2 g3] at this
  have pd3 : wd m3 dataAt = some (.ofNat D) := by
    have := points_ok st3.holds st3.reach u0 rfl pB (p := dataAt) (r := rData) (o := 0) (by simp); rwa [bd g3] at this
  obtain ⟨x3, hx3⟩ := Km3.there F there
  obtain ⟨v, m4, hm4, rT⟩ := bit_sets (S := S) (d := 1) Km3.flat pb3 pd3 (idx Km3) (by rw [ii]; exact hx3) (by rw [ii, lit_toNat (by omega)]; omega)
  rw [ii] at hm4
  have H4 := stored st3.holds (x := ⟨2, sf bClaimed, some 32⟩) fitB (by rw [lit_toNat (by omega)]; show ε3.base 2 + sf bClaimed ≤ _; rw [b2 g3]; omega)
    (by rw [lit_toNat (by omega)]; show _ ≤ ε3.base 2 + sf bClaimed + 32; rw [b2 g3]; simp only [size]; omega) hm4
  -- What it pays.
  have pays := fp ((xl - e.n) != 0)
  simp only [claimPays, Bool.and_eq_true, decide_eq_true_eq] at pays
  obtain ⟨⟨⟨eE, nE⟩, has⟩, tagged⟩ := pays
  have st4 := st3.wrote H4 [(xl - e.n) != 0]
  obtain ⟨ε5, m5, G5, -, rP, st5⟩ := walks_goes T Y _ eE st4 fun ε' G x hx => by
    obtain ⟨eb, e0⟩ := grows g3 G
    rcases Bool.or_eq_true_iff.1 (List.all_eq_true.mp nE x hx) with h | h
    · refine plain_met (and_facts (l := [[leftFact ((xl - e.n) != 0)]]) (one_holds ?_) (pay_facts B W eb e0 hV hP kp shows.amount run' fresh l1 left few lt3 k3')) h
      show (((was 2 bLeft).val ε' - Life.asked.val ε') != 0) = _
      rw [show (was 2 bLeft).val ε' = xl from old_word (w := .b8) (i := 1) eb e0 (by decide) l1, show Life.asked.val ε' = e.n from old_data eb e0 shows.amount]; rfl
    · exact wipe_at Sv B W eb e0 (i := 1) (by decide) h
  obtain ⟨eb, e0⟩ := grows g3 G5
  obtain ⟨m', rP1, rP2⟩ := Thrus.cut (a := exitTaken.list.drop 3) (b := claim.list.drop 15) rP
  have parts : exitTaken.list = exitTaken.list.take 1 ++ ((exitTaken.list.drop 1).take 1 ++ ((exitTaken.list.drop 2).take 1 ++ exitTaken.list.drop 3)) := rfl
  have parts' : claim.list = claim.list.take 12 ++ ([.call 9] ++ ((claim.list.drop 13).take 1 ++ ([exitTaken] ++ claim.list.drop 15))) := rfl
  have taken_ : Thru S 1 exitTaken m2 m' := Thru.of_list (by rw [parts]; exact bitStep.append (rS.append (rT.append rP1)))
  have all : Thru S 1 claim g m5 := Thru.of_list (by
    rw [parts']
    exact rA.append (Thrus.append (m := m2) ⟨m2, call9, rfl⟩ (rootStep.append (Thrus.append (m := m') ⟨m', taken_, rfl⟩ rP2))))
  -- What the account has now.
  obtain ⟨lk, lk1⟩ := W.there B (i := 2) (by decide) (o := aLamports) (by decide)
  obtain ⟨lr, lr1⟩ := W.there B (i := 1) (by decide) (o := aLamports) (by decide)
  obtain ⟨lv, v1, v2⟩ := hV.lamports
  have rich_ := rich_exit kp run' fresh
  have fv := few 0 (by decide) lv v1; have fr := few 1 (by decide) lr lr1; have fk := few 2 (by decide) lk lk1
  have m3_ : 3 ∈ claimU who := mem_regionsOf.2 (.inr (.inr (.inr ⟨2, by decide, w2, rfl⟩)))
  have after := st5.holds.word st5.reach (w := .b8) (r := 3) (o := aLamports) m3_ (by decide) (by decide) has
  rw [show ε5.at_ 3 aLamports = .ofNat (A 2 + aLamports) by unfold Env.at_; rw [eb]; exact congrArg (fun a => UInt64.ofNat (a + _)) (base_acct (i := 2) (by decide))] at after
  refine ⟨m5, lk, _, all, ends_of st5 e0 (mem_regionsOf.2 (.inl rfl)) rfl tagged, run', lk1, after, ?_⟩
  have va : Life.asked.val ε5 = e.n := old_data eb e0 shows.amount
  have vk : (lam 3).val ε5 = lk := old_word (w := .b8) eb e0 (i := 2) (by decide) lk1
  have vc : (lam 2).val ε5 = lr := old_word (w := .b8) eb e0 (i := 1) (by decide) lr1
  have add3 : (lk + e.n).toNat = lk.toNat + e.n.toNat := by rw [UInt64.toNat_add]; omega
  unfold claimHas
  split
  · show _ ≤ ((lam 3).val ε5 + Life.asked.val ε5 + (lam 2).val ε5).toNat
    rw [vk, va, vc, UInt64.toNat_add, add3]; omega
  · show _ ≤ ((lam 3).val ε5 + Life.asked.val ε5).toNat
    rw [vk, va, add3]; exact Nat.le_refl _
end
/-! ## What an account costs who makes it -/

def zeros (r o : Nat) : List (List Fact) := (List.range 4).map fun j => [⟨.eq, .old .b8 r (o + 8 * j), .lit 0, true⟩]
def ptrsDiffer (l : List (Nat × Nat)) : List (List Fact) := l.map fun x => [⟨.ne, .ptr x.1 0, .ptr x.2 0, true⟩]
/-- What `createF` asks of the account in place `t` before it is made, and of who pays for it, in place 1. -/
def makeAsks (t : Nat := 3) : List (List Fact) := ptrsDiffer [(1, t)] ++ [[⟨.eq, .old .b8 1 aLen, .lit 0, true⟩]] ++ [[⟨.ne, .old .b1 1 aSigner, .lit 0, true⟩]] ++ zeros t aOwner ++ [[⟨.eq, .old .b8 t aLen, .lit 0, true⟩]]
/-- Lamports for an account, by the words `r` and `r + 1` that the rent call gave, where its size and what every account counts for are `k` bytes; `c3`: whether the threshold is one year. -/
def costV (k : UInt64) (r : Nat) (c3 : Bool) : V := .bin .mul (.lit k) (if c3 then .new r else .bin .add (.new r) (.new r))
/-- And what is paid for the account in place `t`; `c4`: whether it has less already. -/
def payV (k : UInt64) (r : Nat) (c3 c4 : Bool) (t : Nat := 3) : V := if c4 then .bin .sub (costV k r c3) (lam t) else .bin .sub (lam t) (lam t)
def rentAsks (k : UInt64) (r : Nat) (c3 c4 : Bool) (t : Nat := 3) : List (List Fact) :=
  [[⟨.eq, .new (r + 1), .lit 0x3FF0000000000000, true⟩, ⟨.eq, .new (r + 1), .lit 0x4000000000000000, true⟩]] ++ [[⟨.ne, .new (r + 1), .lit 0x4000000000000000, c3⟩]] ++ [[⟨.lt, lam t, costV k r c3, c4⟩]] ++
  [[⟨.ne, payV k r c3 c4 t, .lit 0, c4⟩]]
def rentNotes : List (Nat × Nat) := [(0, rentAt - heap), (0, rentAt - heap + 8)]
/-- The rent was asked, and gave the words `r` and `r + 1`. -/
def rentIn (r : Nat) (log : List Call) : Bool := log.any fun c => c.name = sysRent && c.args = [.lit (.ofNat rentAt)] && c.given = r && c.notes = rentNotes

section
variable {S : Runtime} {ε : Env} {U : List Nat} {C : Nat → Nat} {rate years k cost lr : UInt64} {r t : Nat} {c3 c4 : Bool}

/-- A fact with the side that the test takes. -/
theorem side_fact {op : JmpCond} {a b : V} {c : Bool} (h : evalJcc64 op (a.val ε) (b.val ε) = c) : ∀ l ∈ [[(⟨op, a, b, c⟩ : Fact)]], ∃ f ∈ l, f.holds ε := one_holds h
theorem zeros_hold {r o : Nat} (h : ∀ j, j < 4 → (V.old .b8 r (o + 8 * j)).val ε = 0) : ∀ l ∈ zeros r o, ∃ f ∈ l, f.holds ε := fun l hl => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  exact ⟨_, List.mem_singleton_self _, eq_fact (h j (List.mem_range.1 hj))⟩

theorem make_facts (ne : (V.ptr 1 0).val ε ≠ (V.ptr t 0).val ε) (e1 : (V.old .b8 1 aLen).val ε = 0) (sg : (V.old .b1 1 aSigner).val ε = 1) (own : ∀ j, j < 4 → (V.old .b8 t (aOwner + 8 * j)).val ε = 0) (e3 : (V.old .b8 t aLen).val ε = 0) :
    ∀ f ∈ makeAsks t, ∃ x ∈ f, x.holds ε := by
  refine and_facts (and_facts (and_facts (and_facts ?_ (one_holds (eq_fact e1))) (one_holds (ne_fact ?_))) (zeros_hold own)) (one_holds (eq_fact e3))
  · intro f hf
    cases List.mem_singleton.1 hf
    exact ⟨_, List.mem_singleton_self _, ne_fact ne⟩
  · rw [sg]; show (1 : UInt64) ≠ 0; decide

theorem cost_told (Rn : Rents S rate years) (h3 : (years != 0x4000000000000000) = c3) (e1 : ε.gave r = rate) (e2 : k * perByte rate years = cost) : (costV k r c3).val ε = cost := by
  rw [← e2]
  show k * V.val ε (if c3 then .new r else .bin .add (.new r) (.new r)) = _
  congr 1
  unfold perByte
  rcases Rn.known with z | z
  · rw [z] at h3 ⊢; subst h3; exact e1
  · rw [z] at h3 ⊢; subst h3
    show ε.gave r + ε.gave r = _; rw [e1]; rfl

theorem rent_in (Rn : Rents S rate years) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) (b0 : ε.base 0 = heap) {log : List Call} (h : rentIn r log = true) (lg : ∀ c ∈ log, c.holds S ε U) : ε.gave r = rate ∧ ε.gave (r + 1) = years := by
  simp only [rentIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨nm, us, cs, k, ns⟩, hc, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  obtain ⟨u, m', H, e, gv⟩ := lg _ hc
  exact rent_gave Rn R h0 c0 b0 H.flat H.frame.rd e gv

theorem pay_told (h4 : decide (lr < cost) = c4) (vr : (lam t).val ε = lr) (e : (costV k r c3).val ε = cost) :
    if c4 = true then ((payV k r c3 c4 t).val ε).toNat = cost.toNat - lr.toNat ∧ lr.toNat < cost.toNat else (payV k r c3 c4 t).val ε = 0 := by
  cases c4 with
  | true =>
    have lt := of_decide_eq_true h4
    rw [UInt64.lt_iff_toNat_lt] at lt
    refine ⟨?_, lt⟩
    show ((costV k r c3).val ε - (lam t).val ε).toNat = _
    rw [e, vr, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]
  | false => exact UInt64.sub_self _

/-- What an account that was made has: what it costs, or what it had if that was more. -/
def madeLam (k : UInt64) (r : Nat) (c3 c4 : Bool) (t : Nat := 3) : V := if c4 then .bin .add (lam t) (payV k r c3 c4 t) else lam t
/-- It is no more than the two together. -/
theorem made_lam (h4 : decide (lr < cost) = c4) (vr : (lam t).val ε = lr) (e : (costV k r c3).val ε = cost) (fits : lr.toNat + cost.toNat < 2 ^ 64) : ((madeLam k r c3 c4 t).val ε).toNat ≤ lr.toNat + cost.toNat := by
  have py := pay_told (t := t) h4 vr e
  unfold madeLam
  cases c4 with
  | true =>
    obtain ⟨p1, p2⟩ := py
    show ((lam t).val ε + (payV k r c3 true t).val ε).toNat ≤ _
    rw [UInt64.toNat_add, vr, p1]; omega
  | false => show ((lam t).val ε).toNat ≤ _; rw [vr]; exact Nat.le_add_right _ _

/-- What the rent call said is so. -/
theorem rent_facts (Rn : Rents S rate years) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) (b0 : ε.base 0 = heap) (h3 : (years != 0x4000000000000000) = c3) (h4 : decide (lr < cost) = c4) (vr : (lam t).val ε = lr)
    (ec : k * perByte rate years = cost) {x : Need} (h : x.toldBy sysRent [.lit (.ofNat rentAt)] r rentNotes (rentAsks k r c3 c4 t) = true) : x.met S ε U := by
  refine told_met (fun u m' F rd e gv => ?_) h
  obtain ⟨t1, t2⟩ := rent_gave Rn R h0 c0 b0 F rd e gv
  have cs := cost_told (k := k) Rn h3 t1 ec
  have py := pay_told (k := k) (r := r) (c3 := c3) (t := t) h4 vr cs
  refine and_facts (and_facts (and_facts (fun f hf => ?_) (side_fact ?_)) (side_fact ?_)) (side_fact ?_)
  · cases List.mem_singleton.1 hf
    rcases Rn.known with z | z
    · exact ⟨_, List.mem_cons_self, eq_fact (t2.trans z)⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), eq_fact (t2.trans z)⟩
  · show (ε.gave _ != 0x4000000000000000) = c3; rw [t2]; exact h3
  · show decide ((lam t).val ε < (costV k r c3).val ε) = c4; rw [cs, vr]; exact h4
  · show ((payV k r c3 c4 t).val ε != 0) = c4
    cases c4 with
    | true => rw [bne_iff_ne]; intro z; have := py.1; rw [z] at this; have := py.2; have : (0 : UInt64).toNat = 0 := rfl; omega
    | false => rw [show (payV k r c3 false t).val ε = 0 from py]; rfl
end

/-! ## A deposit -/

/-- What a deposit costs its payer beside its lamports: what the entry's record has to hold, `per` a byte. -/
def entryCost (per : UInt64) : UInt64 := 354 * per

def dAmt : V := .old .b8 rData 1
def dLen : V := .old .b8 0 (lenAt - heap)
/-- The vault names no step ledger and does not end. -/
def noLedger : V := .bin .or (.bin .or (.bin .or (was 2 vExecution) (was 2 (vExecution + 8))) (.bin .or (was 2 (vExecution + 16)) (was 2 (vExecution + 24)))) (was 2 vWindSlots)
/-- What a deposit asks of what it is given. `c1`: whether the vault has no step ledger; `c2`: whether an entry before it is sealed. -/
def depositAsks (l : Nat) (c1 c2 : Bool) : List (List Fact) :=
  shapeAsks 4 l ++ [[⟨.eq, dLen, .lit 59, true⟩, ⟨.eq, dLen, .lit 91, true⟩]] ++ zeros 4 aKey ++ [[⟨.ne, dLen, .lit 91, l = 59⟩]] ++ vaultAsks 2 0 ++ [[⟨.ne, dAmt, .lit 0, true⟩]] ++ [[⟨.eq, noLedger, .lit 0, c1⟩]] ++
  [[⟨.eq, .old .b8 rData 41, .lit 0, true⟩]] ++ [[⟨.eq, .old .b8 rData 49, .lit 0, true⟩]] ++ [[⟨.eq, .low .b2 (.old .b2 rData 57), .lit 0, true⟩]] ++ [[⟨.le, dAmt, .bin .sub most (was 2 vDeposited), true⟩]] ++
  [[⟨.ne, was 2 vResolved, was 2 vDeposits, c2⟩]]
/-- From when the entry is counted: `c6`, whether that is now, and `c7`, whether the next one's slot is a word. -/
def clockAsks (r : Nat) (c6 c7 : Bool) : List (List Fact) := [[⟨.le, was 2 vNext, .new r, c6⟩]] ++ [[⟨.le, was 2 vGap, .bin .sub most (if c6 then .new r else was 2 vNext), c7⟩]]

/-- Who has it back, where the instruction does not say: 32 bytes that nothing here reads but to copy them. -/
def backSpan : List Span := [⟨0, eBack - heap, some 32⟩]
def backS : Stm := copy 32 (lit eBack) ixd 0 59
/-- The entry's record, as `enqueueF` has it made. -/
def createE : Stm := enqueueF.list.getD 12 .skip
def _root_.SolanaLift.Vault.Way.bare (a : Way) (ps : List Bool) : Way := ⟨{ a.sym with facts := [] }, a.log, a.evs, ps⟩

theorem bare_pick (a : Way) (ps : List Bool) : { a.bare [] with picks := ps } = a.bare ps := rfl

def depWalk (d : Nat) (ss : List Stm) (a : Way) : Way × List Need := (walks (claimU id) (capOf 59) 400 d ss a).getD default
def dep0 : Way × List Need := depWalk 1 (deposit.list.take 9) ⟨begins [0, 1, 2, 3] id, [], [], []⟩
def dep1 : Way × List Need := depWalk 1 ((deposit.list.drop 10).take 4) (dep0.1.loose backSpan [])
def depAsk (c1 c2 : Bool) : Way × List Need := depWalk 2 (enqueueF.list.take 12 ++ createE.list.take 5) (dep1.1.bare [c1, c2])
def depMade (c2 c3 c4 : Bool) : Way × List Need := depWalk 2 [.call 4] ((depAsk true c2).1.bare [c3, c4, c4])
def depSent (c2 c3 c4 c6 c7 : Bool) : Way × List Need := depWalk 2 (enqueueF.list.drop 13) ((depMade c2 c3 c4).1.bare [c6, c7])
def depPaid (c2 c3 c4 c6 c7 : Bool) : Way × List Need := depWalk 1 (deposit.list.drop 15) ((depSent c2 c3 c4 c6 c7).1.bare [])

/-- The first of the words that the rent call gives. -/
def rentAt_ (c2 : Bool) : Nat := if c2 then 13 else 17
def askNeed (l : Nat) (c1 c2 : Bool) (x : Need) : Bool := x.plain (depositAsks l c1 c2) || x.isHash (claimU id) (capOf 59)
def makeNeed (c2 c3 c4 : Bool) (x : Need) : Bool :=
  x.plain makeAsks || x.isWordFind 3 "SSQDEPST" 2 eIndex 8 (was 2 vDeposits) || x.isRent || x.toldBy sysRent [.lit (.ofNat rentAt)] (rentAt_ c2) rentNotes (rentAsks 354 (rentAt_ c2) c3 c4) ||
    x.isMake (claimU id) 1 3 "SSQDEPST" 2 eIndex 8 (was 2 vDeposits) (fun log pay two => rentIn (rentAt_ c2) log && pay = payV 354 (rentAt_ c2) c3 c4 && two = c4)
def sendNeed (c2 c3 c4 c6 c7 : Bool) (x : Need) : Bool :=
  x.isClock || x.isNoCopy || x.toldBy sysClock [.lit (.ofNat clockAt)] (rentAt_ c2 + 6) [(0, clockAt - heap), (0, clockAt + 32 - heap)] (clockAsks (rentAt_ c2 + 6) c6 c7) ||
    x.isSend (claimU id) 1 2 4 (fun log v x y => rentIn (rentAt_ c2) log && v = dAmt && x = (if c4 then .bin .sub (lam 1) (payV 354 (rentAt_ c2) c3 c4) else lam 1) && y = lam 2)

/-- Afterwards the instruction's number is where it was, and the record has its name and its length. -/
def depSays (c2 c3 c4 : Bool) (b : Way) : Bool := decide (Sym.look .b8 3 aLamports b.sym.cells = some (madeLam 354 (rentAt_ c2) c3 c4)) && rentIn (rentAt_ c2) b.log && tagHeld b && decide (Sym.look .b8 3 aData b.sym.cells = some (.lit (Kit.word "SSQDEPST"))) && decide (Sym.look .b8 3 aLen b.sym.cells = some (.lit (.ofNat depositLen)))

def depIs (d : Nat) (ss : List Stm) (a : Way) (r : Way × List Need) (ok : Need → Bool) : Bool := decide (walks (claimU id) (capOf 59) 400 d ss a = some r) && r.2.all ok

theorem depZero : ∀ l ∈ [59, 91], ∀ c1 c2, depIs 1 (deposit.list.take 9) ⟨begins [0, 1, 2, 3] id, [], [], []⟩ dep0 (askNeed l c1 c2) = true := by decide +kernel
theorem dep0_len : Sym.look .b8 0 (lenAt - heap) dep0.1.sym.cells = some (.old .b8 0 (lenAt - heap)) := by decide +kernel
theorem back_is : (match walks (claimU id) (capOf 91) 400 1 [backS] dep0.1 with | some x => within backSpan dep0.1.sym.cells x.1.sym.cells && x.2.isEmpty | none => false) = true := by decide +kernel
theorem depOne : ∀ l ∈ [59, 91], ∀ c1 c2, depIs 1 ((deposit.list.drop 10).take 4) (dep0.1.loose backSpan []) dep1 (askNeed l c1 c2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem depAsk_is (c1 c2 : Bool) : (∀ l ∈ [59, 91], depIs 2 (enqueueF.list.take 12 ++ createE.list.take 5) (dep1.1.bare [c1, c2]) (depAsk c1 c2) (askNeed l c1 c2) = true) ∧ (depAsk c1 c2).1.bare [] = (depAsk true c2).1.bare [] := by
  cases c1 <;> cases c2 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem depMade_is (c2 c3 c4 : Bool) : depIs 2 [.call 4] ((depAsk true c2).1.bare [c3, c4, c4]) (depMade c2 c3 c4) (makeNeed c2 c3 c4) = true := by
  cases c2 <;> cases c3 <;> cases c4 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem depEnd_is (c2 c3 c4 : Bool) : ∀ c6 c7, depIs 2 (enqueueF.list.drop 13) ((depMade c2 c3 c4).1.bare [c6, c7]) (depSent c2 c3 c4 c6 c7) (sendNeed c2 c3 c4 c6 c7) = true ∧
    depIs 1 (deposit.list.drop 15) ((depSent c2 c3 c4 c6 c7).1.bare []) (depPaid c2 c3 c4 c6 c7) (sendNeed c2 c3 c4 c6 c7) = true ∧ depSays c2 c3 c4 (depPaid c2 c3 c4 c6 c7).1 = true := by
  cases c2 <;> cases c3 <;> cases c4 <;> decide +kernel

section
variable {S : Runtime} {g0 g : GuestMem} {D l : Nat} {A L : Nat → Nat} {P : Port} {rent : Nat}

theorem deposit_facts (B : Began g0 g 4 A L D l) (W : Whole g D l) (hl : l = 59 ∨ l = 91) {ε : Env} (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) (here : OurVault (progOf g D l) ⟨g, A 1⟩) (hV : Held P rent g (A 1)) (live : P.v.frozen = false)
    (sys : ∀ j, j < 4 → wd g (A 3 + (aKey + 8 * j)) = some 0) {n : UInt64} (hn : wd g (D + 1) = some n) (some_ : n ≠ 0) (tail : wd g (D + 41) = some 0 ∧ wd g (D + 49) = some 0 ∧ g.load .b2 (.ofNat (D + 57)) = some 0) (sum : amt P.v.deposits + n.toNat < 2 ^ 64) {c1 c2 : Bool}
    (h1 : (noLedger.val ε == 0) = c1) (h2 : ((was 2 vResolved).val ε != (was 2 vDeposits).val ε) = c2) : ∀ f ∈ depositAsks l c1 c2, ∃ x ∈ f, x.holds ε := by
  obtain ⟨dp, dp1, dp2⟩ := hV.sum
  have ow : ∀ {i o : Nat} {x : UInt64}, i < 4 → wd g (A i + o) = some x → (V.old .b8 (i + 1) o).val ε = x := fun hi e => old_word eb e0 (by omega) e
  have od : ∀ {w : MemWidth} {o : Nat} {x : UInt64}, g.load w (.ofNat (D + o)) = some x → (V.old w rData o).val ε = x := fun {w o x} h => by
    show (ε.g0.load w (.ofNat (ε.base rData + o))).getD 0 = x
    rw [eb, e0, show g.load w (.ofNat (baseOf A D l rData + o)) = some x from h]; rfl
  have va : dAmt.val ε = n := od hn
  have vL : dLen.val ε = .ofNat l := old_heap eb e0 (by decide) B.walked.long
  refine (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts
    (shape_facts B eb e0) ?_) (zeros_hold fun j hj => ow (i := 3) (by decide) (sys j hj))) (side_fact ?_)) (vault_facts W B eb e0 (i := 1) (by decide) here hV (by rw [live]; rfl))) (one_holds (ne_fact ?_))) (side_fact ?_))
    (one_holds (eq_fact ?_))) (one_holds (eq_fact ?_))) (one_holds (eq_fact ?_))) (one_holds (le_fact ?_))) (side_fact ?_))
  · intro f hf
    cases List.mem_singleton.1 hf
    rcases hl with e | e
    · exact ⟨_, List.mem_cons_self, eq_fact (by rw [vL, e]; rfl)⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), eq_fact (by rw [vL, e]; rfl)⟩
  · rw [vL]; rcases hl with e | e <;> subst e <;> rfl
  · rw [va]; exact some_
  · exact h1
  · exact od (w := .b8) tail.1
  · exact od (w := .b8) tail.2.1
  · show lowOf .b2 ((V.old .b2 rData 57).val ε) = 0
    rw [od (w := .b2) tail.2.2]; decide +kernel
  · show (dAmt.val ε).toNat ≤ (0xffffffffffffffff - (was 2 vDeposited).val ε).toNat
    rw [va, show (was 2 vDeposited).val ε = dp from ow (i := 1) (by decide) dp1, most_sub]; omega
  · exact h2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6400000 in
/-- **A deposit goes through**: with a live vault, whoever signs and has the lamports and what the record costs, the address of the vault's next entry, where nobody is, and the System program; the four are four accounts. The data
are the byte of the instruction, the lamports, the 50 bytes of the ledger's account, of which the last 18 are zero, and, if there are 91, who has it back. -/
theorem deposit_accepted (Sv : Serves S) (Py : Pays S (progOf g D l)) {rate years : UInt64} (Rn : Rents S rate years) (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g 4 A L D l) (W : Whole g D l) (hl : l = 59 ∨ l = 91)
    (here : OurVault (progOf g D l) ⟨g, A 1⟩) (hV : Held P rent g (A 1)) (live : P.v.frozen = false) {now : Nat} (tells : Tells S now)
    (at_ : At S (progOf g D l) (keyOf_ g A 1) .entry P.v.deposits.length (keyOf_ g A 2)) (free : Plain g (A 2)) (payer : Plain g (A 0)) (signs : g.load .b1 (.ofNat (A 0 + aSigner)) = some 1)
    (written : g.load .b1 (.ofNat (A 1 + aWritable)) = some 1) (sys : ∀ j, j < 4 → wd g (A 3 + (aKey + 8 * j)) = some 0) (four : ∀ i j, i < 4 → j < 4 → i ≠ j → A i ≠ A j)
    {n : UInt64} (hn : wd g (D + 1) = some n) (some_ : n ≠ 0) (tail : wd g (D + 41) = some 0 ∧ wd g (D + 49) = some 0 ∧ g.load .b2 (.ofNat (D + 57)) = some 0)
    (sum : amt P.v.deposits + n.toNat < 2 ^ 64) (cheap : (perByte rate years).toNat < 2 ^ 40) {x : UInt64} (hx : wd g (A 0 + aLamports) = some x) (has : n.toNat + (entryCost (perByte rate years)).toNat ≤ x.toNat)
    (few : ∀ i, i < 3 → ∀ x, wd g (A i + aLamports) = some x → x.toNat < 2 ^ 62) : ∃ g', Thru S 1 deposit g g' ∧ Ends g g' ∧ wd g' (A 2 + aData) = some (Kit.word "SSQDEPST") ∧ wd g' (A 2 + aLen) = some (.ofNat depositLen) ∧
      ∃ y y', wd g (A 2 + aLamports) = some y ∧ wd g' (A 2 + aLamports) = some y' ∧ y'.toNat ≤ y.toNat + (entryCost (perByte rate years)).toNat := by
  have l91 : l < 92 := by omega
  have ld : 59 ≤ l := by omega
  have q : SameOf [0, 1, 2, 3] A id := ⟨fun i hi => ⟨hi, rfl, rfl⟩, fun i hi j hj _ _ ne => four i j (by simp at hi; omega) (by simp at hj; omega) ne⟩
  have big : aLamports + 8 ≤ aData + growth := by decide
  obtain ⟨lr, lr1⟩ := W.there B (i := 2) (by decide) big
  obtain ⟨lv, lv1⟩ := W.there B (i := 1) (by decide) big
  have fr := few 2 (by decide) lr lr1; have fv := few 1 (by decide) lv lv1; have fx := few 0 (by decide) x hx
  have word : ∀ {o : Nat}, o + 8 ≤ aData + growth → ∃ x, wd g (A 1 + o) = some x := fun h => W.there B (i := 1) (by decide) h
  obtain ⟨rs, rs1⟩ := word (o := aData + vResolved) (by decide)
  obtain ⟨dn, dn1, dn2⟩ := hV.made
  obtain ⟨dp, dp1, dp2⟩ := hV.sum
  obtain ⟨nx, nx1, -⟩ := hV.next
  obtain ⟨gp, gp1, -⟩ := hV.gap
  obtain ⟨wn, wn1, -⟩ := hV.wind
  obtain ⟨x0, x0'⟩ := word (o := aData + vExecution) (by decide)
  obtain ⟨x1, x1'⟩ := word (o := aData + (vExecution + 8)) (by decide)
  obtain ⟨x2, x2'⟩ := word (o := aData + (vExecution + 16)) (by decide)
  obtain ⟨x3, x3'⟩ := word (o := aData + (vExecution + 24)) (by decide)
  have dn_ : dn = .ofNat P.v.deposits.length := by rw [← dn2, UInt64.ofNat_toNat]
  -- The slot is a word.
  obtain ⟨nw, nw1⟩ : ∃ nw : UInt64, nw.toNat = now := by
    obtain ⟨u, hu⟩ := Sv.clock B.flat W.heap
    have Km := T.tidy sysClock _ [(0, 40)] g 0 u B.flat rfl hu
    obtain ⟨y, hy⟩ := W.heap
    obtain ⟨x, hx⟩ := Km.there B.flat (w := .b8) (a := .ofNat clockAt) (load_below B.flat hy (by decide) (by decide) (.inr (by decide)))
    exact ⟨x, tells _ ⟨g, u, x, hu, hx, rfl⟩⟩
  obtain ⟨per, hper⟩ : ∃ per, per = perByte rate years := ⟨_, rfl⟩
  rw [← hper] at cheap has
  have cost : (entryCost per).toNat = 354 * per.toNat := by
    show (354 * per).toNat = _; rw [UInt64.toNat_mul, show (354 : UInt64).toNat = 354 from rfl]; omega
  rw [cost] at has
  -- The sides that the tests take.
  generalize h1 : ((((x0 ||| x1) ||| (x2 ||| x3)) ||| wn) == 0) = c1
  generalize h2 : (rs != dn) = c2
  generalize h3 : (years != 0x4000000000000000) = c3
  generalize h4 : decide (lr < entryCost per) = c4
  generalize h6 : decide (nx ≤ nw) = c6
  generalize h7 : decide (gp ≤ 0xffffffffffffffff - (if c6 then nw else nx)) = c7
  have st0 := begins_stands (S := S) (K := [0, 1, 2, 3]) (who := id) B W (by decide) q []
  let Good : Env → Prop := fun ε => ε.base = baseOf A D l ∧ ε.g0 = g ∧ Reach ε (claimU id) (capOf l) ∧ Ground ε (claimU id)
  have grows : ∀ {ε ε' : Env} {n : Nat}, Good ε → ε.Grows ε' n → Good ε' := fun a G => ⟨G.base.trans a.1, G.g0.trans a.2.1, a.2.2.1.grows G, a.2.2.2.grows G⟩
  have fewer : ∀ {ε : Env}, Reach ε (claimU id) (capOf l) → Reach ε (claimU id) (capOf 59) := fun R r hr p w hp => R r hr p w (Nat.le_trans hp (by
    unfold capOf; split
    · exact ld
    · exact Nat.le_refl _))
  have mets : ∀ {ε : Env}, Good ε → ∀ m : Need, (askNeed l c1 c2 m = true ∨ makeNeed c2 c3 c4 m = true ∨ sendNeed c2 c3 c4 c6 c7 m = true) → m.met S ε (claimU id) := fun {ε} ⟨eb, e0, R, gd⟩ m hw => by
      have b0 : ε.base 0 = heap := by rw [eb]; rfl
      have u0 : 0 ∈ claimU id := by decide
      have up : rProg ∈ claimU id := by decide
      have c0 : capOf l 0 = 32768 := by simp [capOf, room, rData, rProg]
      have cp : capOf l rProg = 32 := by simp [capOf, rData, rProg]
      have cr : ∀ {r}, 1 ≤ r ∧ r ≤ 32 → capOf l r = room r := fun {r} h => by unfold capOf rData rProg; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have base : ∀ {i}, i < 4 → ε.base (i + 1) = A i ∧ input ≤ A i ∧ A i < 2 ^ 41 := fun {i} hi => ⟨by rw [eb, base_acct (by omega)], by have := B.small hi; omega, by have := B.small hi; omega⟩
      have bp1 : ε.base 1 = A 0 := (base (i := 0) (by decide)).1
      have bp2 : ε.base 2 = A 1 := (base (i := 1) (by decide)).1
      have bp3 : ε.base 3 = A 2 := (base (i := 2) (by decide)).1
      have bp4 : ε.base 4 = A 3 := (base (i := 3) (by decide)).1
      have brp : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41 := by
        rw [eb, show baseOf A D l rProg = D + l from rfl]; have := B.walked.low; have := B.walked.high; omega
      have ow : ∀ {i o : Nat} {x : UInt64}, i < 4 → wd g (A i + o) = some x → (V.old .b8 (i + 1) o).val ε = x := fun hi e => old_word eb e0 (by omega) e
      have od : ∀ {w : MemWidth} {o : Nat} {x : UInt64}, g.load w (.ofNat (D + o)) = some x → (V.old w rData o).val ε = x := fun {w o x} h => by
        show (ε.g0.load w (.ofNat (ε.base rData + o))).getD 0 = x
        rw [eb, e0, show g.load w (.ofNat (baseOf A D l rData + o)) = some x from h]; rfl
      have va : dAmt.val ε = n := od hn
      have vL : dLen.val ε = .ofNat l := old_heap eb e0 (by decide) B.walked.long
      have num : ∀ m, m < 2 ^ 64 → (UInt64.ofNat l = .ofNat m ↔ l = m) := fun m hm => ⟨fun e => by
        have := congrArg UInt64.toNat e; rwa [lit_toNat (by omega), lit_toNat hm] at this, fun e => by rw [e]⟩
      have vr : (lam 3).val ε = lr := ow (i := 2) (by decide) lr1
      have vx : (lam 1).val ε = x := ow (i := 0) (by decide) hx
      have vv : (lam 2).val ε = lv := ow (i := 1) (by decide) lv1
      have vdn : (was 2 vDeposits).val ε = dn := ow (i := 1) (by decide) dn1
      have vnx : (was 2 vNext).val ε = nx := ow (i := 1) (by decide) nx1
      have vgp : (was 2 vGap).val ε = gp := ow (i := 1) (by decide) gp1
      have pI : dgOf ε.g0 (ε.at_ rProg 0) = progOf g D l := by unfold Env.at_ progOf; rw [eb, e0]; rfl
      have kv : dgOf ε.g0 (ε.at_ 2 aKey) = keyOf_ g A 1 := by unfold Env.at_ keyOf_; rw [bp2, e0]
      have num_ : (was 2 vDeposits).val ε = .ofNat P.v.deposits.length := vdn.trans dn_
      have dk : Derived S (progOf g D l) [tagB "SSQDEPST", dgB (keyOf_ g A 1), leB 8 (.ofNat P.v.deposits.length)] (keyOf_ g A 2) := at_.2
      have ak : aKey = 8 := rfl
      have k2 : aKey + 32 ≤ capOf l 2 := by rw [cr ⟨by decide, by decide⟩]; decide
      have paid := fun {r : Nat} {log : List Call} (h : rentIn r log = true) (lg : ∀ c ∈ log, c.holds S ε (claimU id)) =>
        pay_told (k := 354) (r := r) (c3 := c3) h4 vr (cost_told (k := 354) Rn h3 (rent_in Rn R u0 c0 b0 h lg).1 (by rw [← hper]; rfl))
      rw [cost] at paid
      rcases hw with h | h | h
      · rcases Bool.or_eq_true_iff.1 h with h | h
        · refine plain_met (deposit_facts B W hl eb e0 here hV live sys hn some_ tail sum ?_ ?_) h
          · show ((((((was 2 vExecution).val ε ||| (was 2 (vExecution + 8)).val ε) ||| ((was 2 (vExecution + 16)).val ε ||| (was 2 (vExecution + 24)).val ε)) ||| (was 2 vWindSlots).val ε)) == 0) = c1
            rw [show (was 2 vExecution).val ε = x0 from ow (i := 1) (by decide) x0', show (was 2 (vExecution + 8)).val ε = x1 from ow (i := 1) (by decide) x1', show (was 2 (vExecution + 16)).val ε = x2 from ow (i := 1) (by decide) x2',
              show (was 2 (vExecution + 24)).val ε = x3 from ow (i := 1) (by decide) x3', show (was 2 vWindSlots).val ε = wn from ow (i := 1) (by decide) wn1]; exact h1
          · rw [vdn, show (was 2 vResolved).val ε = rs from ow (i := 1) (by decide) rs1]; exact h2
        · exact hash_met Sv (fewer R) u0 rfl h
      · unfold makeNeed at h
        simp only [Bool.or_eq_true] at h
        rcases h with (((h | h) | h) | h) | h
        · refine plain_met (make_facts (fun e => ?_) (ow (i := 0) (by decide) payer.empty) (old_word (i := 0) eb e0 (by decide) signs) (fun j hj => ow (i := 2) (by decide) (free.owner j hj)) (ow (i := 2) (by decide) free.empty)) h
          have e : UInt64.ofNat (ε.base 1 + 0) = .ofNat (ε.base 3 + 0) := e
          have e := congrArg UInt64.toNat e
          have := base (i := 0) (by decide); have := base (i := 2) (by decide)
          rw [bp1, bp3, lit_toNat (by omega), lit_toNat (by omega)] at e
          exact four 0 2 (by decide) (by decide) (by decide) (by simpa using e)
        · exact word_at Sv T W B eb e0 (Ks := [0, 1, 2, 3]) (who := id) R (v := 1) (r := 2) ⟨by decide, rfl, by decide⟩ (by decide) (by rw [num_]; exact dk) h
        · exact rent_met Rn R u0 c0 h
        · exact rent_facts Rn R u0 c0 b0 h3 h4 vr (by rw [← hper]; rfl) h
        · have kr : dgOf ε.g0 (.ofNat (ε.base 3 + aKey)) = keyOf_ g A 2 := by unfold keyOf_; rw [bp3, e0]
          refine make_met Py Sv T R gd u0 c0 (z := 4) (by decide) up k2 (by rw [cp]; decide) (cr ⟨by decide, by decide⟩) (by rw [bp2]; exact (base (i := 1) (by decide)).2) brp (by rw [bp3]; exact (base (i := 2) (by decide)).2.2) (by rw [bp1]; exact (base (i := 0) (by decide)).2.2)
            pI (by rw [kv, num_, kr]; exact dk) (by rw [bp4]; exact ⟨(base (i := 3) (by decide)).2.1, (base (i := 3) (by decide)).2.2, by rw [e0]; exact sys⟩) (by rw [bp3, e0]; exact free) (by rw [bp1, e0]; exact payer) (by rw [bp1, e0]; exact signs)
            (x := x) (y := lr) (by rw [bp1, e0]; exact hx) (by rw [bp3, e0]; exact lr1) (fun log pay two ok lg => ?_) h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
          obtain ⟨⟨ri, rfl⟩, rfl⟩ := ok
          have py := paid ri lg
          split at py
          · rename_i z; rw [ite_eq_left z]; have := py.1; have := py.2; omega
          · rename_i z; rw [ite_eq_right z]; exact py
      · unfold sendNeed at h
        simp only [Bool.or_eq_true] at h
        rcases h with ((h | h) | h) | h
        · exact clock_met Sv R u0 c0 h
        · exact no_copy_met Sv h
        · refine told_met (fun u m' F rd e gv => ?_) h
          have at0 : ε.at_ 0 (clockAt - heap) = .ofNat clockAt := by unfold Env.at_; rw [b0]; rfl
          have Km := T.tidy sysClock _ [(0, 40)] u 0 m' F rfl e
          have rdm : Readable m' (.ofNat clockAt) (size .b8) := by unfold Readable; rw [Km.rd, rd, ← at0]; exact R 0 u0 _ .b8 (by rw [c0]; decide)
          have z := load_word Km.flat rdm
          have z' : wordOf (memOf m').byte (.ofNat clockAt) .b8 = nw := UInt64.toNat_inj.mp (by rw [nw1]; exact tells _ ⟨u, m', _, e, z, rfl⟩)
          have t0 := gv 0 0 (clockAt - heap) rfl
          rw [at0, z, Option.getD_some, z', Nat.add_zero] at t0
          refine and_facts (side_fact ?_) (side_fact ?_)
          · show decide ((was 2 vNext).val ε ≤ ε.gave _) = c6; rw [vnx, t0]; exact h6
          · show decide ((was 2 vGap).val ε ≤ 0xffffffffffffffff - V.val ε (if c6 then .new _ else was 2 vNext)) = c7
            have wv : V.val ε (if c6 then .new (rentAt_ c2 + 6) else was 2 vNext) = if c6 then nw else nx := by
              cases c6 with
              | true => exact t0
              | false => exact vnx
            rw [vgp, wv]; exact h7
        · have h1 := base (i := 0) (by decide); have h2 := base (i := 1) (by decide)
          refine send_met Py R gd u0 c0 ⟨by decide, by decide, by decide, cr ⟨by decide, by decide⟩⟩ ⟨by decide, by decide, by decide, cr ⟨by decide, by decide⟩⟩ ⟨by decide, by decide, by decide, cr ⟨by decide, by decide⟩⟩
            (by rw [bp4, e0]; exact sys) (by rw [bp1, e0]; exact payer) (by rw [bp1, e0]; exact signs) (by rw [bp2, e0]; exact written) (len := .ofNat vaultLen) (by rw [bp2, e0]; exact here.size) (by decide) (fun log v x' y ok lg => ?_) h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
          obtain ⟨⟨⟨ri, rfl⟩, rfl⟩, rfl⟩ := ok
          have py := paid ri lg
          rw [va, vv]
          refine ⟨?_, by omega⟩
          split
          · rename_i z
            rw [ite_eq_left z] at py
            show _ ≤ ((lam 1).val ε - (payV 354 _ c3 c4).val ε).toNat
            have := py.1; have := py.2
            rw [vx, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
          · rw [vx]; omega
  -- One piece after another.
  have g0' : Good ⟨baseOf A D l, extOf L, fun _ => 0, g⟩ := ⟨rfl, rfl, st0.reach, st0.ground⟩
  have s0 : Stood S ⟨baseOf A D l, extOf L, fun _ => 0, g⟩ (claimU id) (capOf 59) ⟨begins [0, 1, 2, 3] id, [], [], []⟩ g := ⟨st0.holds, st0.ground, fewer st0.reach, st0.log, st0.evs, st0.tight⟩
  have hl' : l ∈ [59, 91] := by rcases hl with e | e <;> simp [e]
  have piece : ∀ {d : Nat} {ss : List Stm} {a : Way} {r : Way × List Need} {ok : Need → Bool} {ε : Env} {m : GuestMem}, depIs d ss a r ok = true → (∀ x, ok x = true → askNeed l c1 c2 x = true ∨ makeNeed c2 c3 c4 x = true ∨ sendNeed c2 c3 c4 c6 c7 x = true) →
      Good ε → Stood S ε (claimU id) (capOf 59) a m → ∃ ε' m', Good ε' ∧ Thrus S d ss m m' ∧ Stood S ε' (claimU id) (capOf 59) r.1 m' := fun {d ss a r ok ε m} h im a' st => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨ε', m', G, -, r', st'⟩ := walks_goes T Y ss (b := r.1) (l := r.2) (of_decide_eq_true h1) st fun ε' G x hx => mets (grows a' G) x (im x (List.all_eq_true.mp h2 x hx))
    exact ⟨ε', m', grows a' G, r', st'⟩
  have bare : ∀ {ε : Env} {a : Way} {m : GuestMem} (ps : List Bool), Stood S ε (claimU id) (capOf 59) a m → Stood S ε (claimU id) (capOf 59) (a.bare ps) m := fun ps st => by
    have t := st.tight; simp only [Trail.tight, Sym.scoped, Bool.and_eq_true] at t
    exact ⟨⟨st.holds.flat, st.holds.flat0, st.holds.lay, st.holds.reads, st.holds.frame, fun _ h => by cases h⟩, st.ground, st.reach, st.log, st.evs, by
      simp only [Trail.tight, Sym.scoped, Way.bare, List.all_nil, Bool.and_true, Bool.and_eq_true]; exact ⟨⟨t.1.1.1, t.1.2⟩, t.2⟩⟩
  obtain ⟨ε1, m1, g1, r1, s1⟩ := piece (depZero l hl' c1 c2) (fun _ h => .inl h) g0' s0
  have b1 : ∃ ε2 m2, Good ε2 ∧ Thru S 1 (.unless (Kit.ne ixl 91) backS) m1 m2 ∧ Stood S ε2 (claimU id) (capOf 59) (dep0.1.loose backSpan []) m2 := by
    have lw : (SolanaLift.Vault.at_ lenAt).val m1 = some (.ofNat l) := by
      rw [at_val]
      exact (s1.holds.hword s1.reach (by decide) rfl (by decide) (by decide) dep0_len).trans (congrArg some (old_heap g1.1 g1.2.1 (by decide) B.walked.long))
    have fit : backSpan.all (·.fits (claimU id)) = true := by decide
    rcases hl with e | e
    · refine ⟨ε1, m1, g1, Thru.held ?_, s1.wrote (s1.holds.forget fit) []⟩
      show ((SolanaLift.Vault.at_ lenAt).val m1).bind (fun a => some (evalJcc64 .ne a 91)) = _
      rw [lw, e]; rfl
    · have h := back_is
      split at h
      · rename_i x hx
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
        have s1' : Stood S ε1 (claimU id) (capOf 91) dep0.1 m1 := ⟨s1.holds, s1.ground, by have := g1.2.2.1; rwa [e] at this, s1.log, s1.evs, s1.tight⟩
        obtain ⟨ε2, m2, G, ⟨_, r2, z⟩, s2⟩ := knows_goes T Y (a := dep0.1) (s0 := dep0.1) (b := x.1) (ns := x.2) (ps := []) (ws := []) fit ⟨rfl, rfl, rfl, rfl⟩ s1.tight hx h1 (.inl rfl) rfl s1' fun ε' _ y hy => by
          rw [List.isEmpty_iff.1 h2] at hy; cases hy
        cases z
        have a2 := grows g1 G
        refine ⟨ε2, _, a2, Thru.other ?_ r2, ⟨s2.holds, s2.ground, fewer a2.2.2.1, s2.log, s2.evs, s2.tight⟩⟩
        show ((SolanaLift.Vault.at_ lenAt).val m1).bind (fun a => some (evalJcc64 .ne a 91)) = _
        rw [lw, e]; rfl
      · cases h
  obtain ⟨ε2, m2, g2, r2, s2⟩ := b1
  obtain ⟨ε3, m3, g3, r3, s3⟩ := piece (depOne l hl' c1 c2) (fun _ h => .inl h) g2 s2
  obtain ⟨ε4, m4, g4, r4, s4⟩ := piece ((depAsk_is c1 c2).1 l hl') (fun _ h => .inl h) g3 (bare [c1, c2] s3)
  have s4' := bare [] s4
  rw [(depAsk_is c1 c2).2] at s4'
  have s4'' := s4'.pick [c3, c4, c4]
  rw [bare_pick] at s4''
  obtain ⟨ε5, m5, g5, r5, s5⟩ := piece (depMade_is c2 c3 c4) (fun _ h => .inr (.inl h)) g4 s4''
  obtain ⟨ε6, m6, g6, r6, s6⟩ := piece (depEnd_is c2 c3 c4 c6 c7).1 (fun _ h => .inr (.inr h)) g5 (bare [c6, c7] s5)
  obtain ⟨ε7, m7, g7, r7, s7⟩ := piece (depEnd_is c2 c3 c4 c6 c7).2.1 (fun _ h => .inr (.inr h)) g6 (bare [] s6)
  obtain ⟨mq, q1, q2⟩ := Thrus.cut (a := enqueueF.list.take 12) (b := createE.list.take 5) r4
  have made : Thru S 2 createE mq m5 := Thru.of_list (by rw [show createE.list = createE.list.take 5 ++ [.call 4] from rfl]; exact q2.append r5)
  have queued : Thru S 2 enqueueF m3 m6 := Thru.of_list (by
    rw [show enqueueF.list = enqueueF.list.take 12 ++ ([createE] ++ enqueueF.list.drop 13) from rfl]; exact q1.append (Thrus.append ⟨_, made, rfl⟩ r6))
  obtain ⟨tn7, l7⟩ := Bool.and_eq_true_iff.1 (depEnd_is c2 c3 c4 c6 c7).2.2
  obtain ⟨tr7, n7⟩ := Bool.and_eq_true_iff.1 tn7
  obtain ⟨lr7, t7⟩ := Bool.and_eq_true_iff.1 tr7
  obtain ⟨la7, ri7⟩ := Bool.and_eq_true_iff.1 lr7
  have name := s7.holds.word s7.reach (w := .b8) (r := 3) (o := aData) (by decide) (by decide) (by decide) (of_decide_eq_true n7)
  rw [show ε7.at_ 3 aData = .ofNat (A 2 + aData) by unfold Env.at_; rw [g7.1]; exact congrArg (fun a => UInt64.ofNat (a + _)) (base_acct (i := 2) (by decide))] at name
  have long := s7.holds.word s7.reach (w := .b8) (r := 3) (o := aLen) (by decide) (by decide) (by decide) (of_decide_eq_true l7)
  rw [show ε7.at_ 3 aLen = .ofNat (A 2 + aLen) by unfold Env.at_; rw [g7.1]; exact congrArg (fun a => UInt64.ofNat (a + _)) (base_acct (i := 2) (by decide))] at long
  have lams := s7.holds.word s7.reach (w := .b8) (r := 3) (o := aLamports) (by decide) (by decide) (by decide) (of_decide_eq_true la7)
  rw [show ε7.at_ 3 aLamports = .ofNat (A 2 + aLamports) by unfold Env.at_; rw [g7.1]; exact congrArg (fun a => UInt64.ofNat (a + _)) (base_acct (i := 2) (by decide))] at lams
  have most : ((madeLam 354 (rentAt_ c2) c3 c4).val ε7).toNat ≤ lr.toNat + (entryCost per).toNat :=
    made_lam h4 (old_word (w := .b8) (i := 2) g7.1 g7.2.1 (by decide) lr1) (cost_told (k := 354) Rn h3 (rent_in Rn s7.reach (by decide) rfl (by rw [g7.1]; rfl) ri7 s7.log).1 (by rw [← hper]; rfl)) (by rw [cost]; omega)
  refine ⟨m7, Thru.of_list ?_, ends_of s7 g7.2.1 (by decide) rfl t7, name, long, _, _, lr1, lams, by rw [← hper]; exact most⟩
  rw [show deposit.list = deposit.list.take 9 ++ ([.unless (Kit.ne ixl 91) backS] ++ ((deposit.list.drop 10).take 4 ++ ([.call 5] ++ deposit.list.drop 15))) from rfl]
  exact r1.append (Thrus.append ⟨_, r2, rfl⟩ (r3.append (Thrus.append ⟨_, Thru.called (b := enqueueF) (by decide) rfl queued, rfl⟩ r7)))
end

/-! ## What an opening comes to -/

section
variable {S : Runtime} {g m m' : GuestMem} {n d : Nat}

/-- The root that the opening comes to over that of its accounts, before it is compared with the state's (`chains_ok` is after). -/
theorem chains_up (F : Flat g) {o : Nat} {xi : UInt64} {acc : Dg} (ho : input ≤ o ∧ o < 2 ^ 41) (hb : wd g zInbox = some xi) (K6 : Keeps leafW g m) (o6 : wd m zOpening = some (.ofNat o))
    (n6 : dgAt4 m (.ofNat xNode) = acc) (h : (Stm.all ((accountF.list.drop 6).take 13)).eval S statements (n + 1) d m = .ok m') : Keeps leafW g m' ∧ wd m' zOpening = some (.ofNat o) ∧
      dgAt4 m' (.ofNat xNode) = chain turbo [chain turbo [acc, dgAt4 g (.ofNat o), openIn g o xi.toNat], dgAt4 g (.ofNat (o + 32)), openEnd g o] := by
  have i0 : input = 17179869184 := rfl
  have at_o : ∀ {a : GuestMem}, Flat a → wd a zOpening = some (.ofNat o) → ∀ q, Keeps [(lanes, 448)] a q → (at_ zOpening).val q = some (.ofNat o) := fun Fa e q k => by
    rw [at_val, k.wd Fa (by decide) (by decide)]; exact e
  have far : ∀ {p : Nat}, input ≤ p → Off [(lanes, 448)] p 32 := fun h w hw => by
    cases List.mem_singleton.1 hw; have : lanes + 448 ≤ input := by decide
    dsimp only; omega
  have two : ∀ {a b : GuestMem}, Keeps [(lanes, 448), (xNode, 32)] a b → Keeps leafW a b := fun k => k.mono (by decide)
  have given : ∀ {a : GuestMem} {p : Nat}, Keeps leafW g a → input ≤ p → p < 2 ^ 42 → dgAt4 a (.ofNat p) = dgAt4 g (.ofNat p) := fun k h1 h2 => k.dg4At F (by omega) (off_leaf h1)
  -- The two chains over it.
  have wrd : ∀ {a b : GuestMem} {p : Nat} {e : E}, Keeps leafW g a → wd a zOpening = some (.ofNat o) → (∃ x, xDigest + 8 * x = p ∧ x < 4) → (put p e).eval S statements (n + 1) d a = .ok b →
      ∃ v, e.val a = some v ∧ wd b p = some v ∧ Keeps [(p, 8)] a b ∧ Keeps leafW g b ∧ wd b zOpening = some (.ofNat o) ∧ dgAt4 b (.ofNat xNode) = dgAt4 a (.ofNat xNode) := by
    intro a b p e Ka oa hx h
    obtain ⟨x, rfl, hx⟩ := hx
    have cx : xDigest = 12884904384 := rfl
    have cn : xNode = 12884904416 := rfl
    have co : zOpening = 12884904632 := rfl
    obtain ⟨v, hv, w, k⟩ := put_word (by omega) Ka.flat h
    have wide : Keeps leafW a b := k.widen fun w hw => ⟨(xDigest, 32), by decide, by cases List.mem_singleton.1 hw; dsimp only; omega⟩
    exact ⟨v, hv, w, k, Ka.trans wide, by rw [k.wd Ka.flat (by decide) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega]; exact oa,
      k.dg4At Ka.flat (by decide) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega⟩
  have nx : ∀ {a b : GuestMem} {B ob : Nat} {e : E}, Keeps leafW g a → wd a zOpening = some (.ofNat o) → (∀ q, Keeps [(lanes, 448)] a q → e.val q = some (.ofNat B)) → ob < 32000 ∧ B + ob < 2 ^ 42 →
      Off [(lanes, 448)] (B + ob) 32 → (compress fPermute (lit xNode) (lit xNode) e 0 0 ob).eval S statements (n + 1) d a = .ok b →
      dgAt4 b (.ofNat xNode) = turbo (dgAt4 a (.ofNat xNode)) (dgAt4 a (.ofNat (B + ob))) ∧ Keeps [(lanes, 448), (xNode, 32)] a b ∧ Keeps leafW g b ∧ wd b zOpening = some (.ofNat o) := fun Ka oa he hB wB h => by
    obtain ⟨r, k⟩ := node_up (A := xNode) Ka.flat (fun _ _ => rfl) he (by decide) hB (by decide) wB h
    exact ⟨r, k, Ka.trans (two k), by rw [k.wd Ka.flat (by decide) (by decide)]; exact oa⟩
  -- A block of zeros, the root so far, and 32 bytes of the opening.
  have head : ∀ {a b c e : GuestMem} {ob : Nat}, ob < 100 → Keeps leafW g a → wd a zOpening = some (.ofNat o) → (zero 32 (lit xDigest)).eval S statements (n + 1) d a = .ok b →
      (compress fPermute (lit xNode) (lit xDigest) (lit xNode)).eval S statements (n + 1) d b = .ok c → (compress fPermute (lit xNode) (lit xNode) (at_ zOpening) 0 0 ob).eval S statements (n + 1) d c = .ok e →
      Keeps leafW g e ∧ wd e zOpening = some (.ofNat o) ∧ (∀ i, i < 4 → wd e (xDigest + 8 * i) = some 0) ∧
        dgAt4 e (.ofNat xNode) = chain turbo [dgAt4 a (.ofNat xNode), dgAt4 g (.ofNat (o + ob))] := by
    intro a b c e ob hob Ka oa h1 h2 h3
    obtain ⟨z, k⟩ := zeros_ok (p := xDigest) (by decide) Ka.flat h1
    have Kb := Ka.trans (k.mono (W' := leafW) (by decide))
    obtain ⟨r, k'⟩ := node_up (A := xDigest) (B := xNode) Kb.flat (fun _ _ => rfl) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by decide) h2
    have Kc := Kb.trans (two k')
    have oc : wd c zOpening = some (.ofNat o) := by rw [k'.wd Kb.flat (by decide) (by decide), k.wd Ka.flat (by decide) (by decide)]; exact oa
    obtain ⟨r', k2, Ke, oe⟩ := nx Kc oc (at_o Kc.flat oc) (by omega) (far (by omega)) h3
    refine ⟨Ke, oe, fun i hi => ?_, ?_⟩
    · have cx : xDigest = 12884904384 := rfl
      have o' : Off [(lanes, 448), (xNode, 32)] (xDigest + 8 * i) 8 := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
      rw [k2.wd Kc.flat (by omega) o', k'.wd Kb.flat (by omega) o', z i hi]
    · rw [r', r, Nat.add_zero xDigest, Nat.add_zero xNode, k.dg4At (p := xNode) Ka.flat (by decide) (by decide), given (p := o + ob) Kc (by omega) (by omega),
        dgAt4_of (p := xDigest) (z 0 (by decide)) (z 1 (by decide)) (z 2 (by decide)) (z 3 (by decide))]; rfl
  have same_w : ∀ {a b : GuestMem} {i j : Nat}, i < 4 → j < 4 → i ≠ j → Flat a → Keeps [(xDigest + 8 * j, 8)] a b → wd b (xDigest + 8 * i) = wd a (xDigest + 8 * i) := fun hi hj ne Fa k => by
    have cx : xDigest = 12884904384 := rfl
    exact k.wd Fa (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
  have ow : ∀ {a : GuestMem} {j : Nat} {v : UInt64}, Keeps leafW g a → wd a zOpening = some (.ofNat o) → j < 1000 → (w8 (at_ zOpening) j).val a = some v → v.toBitVec = openW g o j := fun {a j v} Ka oa hj h => by
    rw [w8, ld_at oa, off_nat (by omega), ofNat_add, Ka.load F (off_leaf (by rw [lit_toNat (by omega)]; omega))] at h
    unfold openW; rw [show wd g (o + j) = some v from h]; rfl
  obtain ⟨m7, h7, h⟩ := all_ok h
  obtain ⟨m8, h8, h⟩ := all_ok h
  obtain ⟨m9, h9, h⟩ := all_ok h
  obtain ⟨K9, o9, z9, n9⟩ := head (ob := 0) (by decide) K6 o6 h7 h8 h9
  obtain ⟨m10, h10, h⟩ := all_ok h
  obtain ⟨m11, h11, h⟩ := all_ok h
  obtain ⟨a, va, w10, k10, K10, o10, n10⟩ := wrd (p := xDigest + 8 * 0) K9 o9 ⟨0, rfl, by decide⟩ h10
  obtain ⟨b, hb', w11, k11, K11, o11, n11⟩ := wrd (p := xDigest + 8 * 1) K10 o10 ⟨1, rfl, by decide⟩ h11
  rw [at_val, K10.wd F (by decide) (by decide), hb] at hb'; cases hb'
  obtain ⟨m12, h12, h⟩ := all_ok h
  obtain ⟨n12, -, K12, o12⟩ := nx (B := xDigest) (ob := 0) K11 o11 (fun _ _ => rfl) (by decide) (by decide) h12
  rw [n11, n10, n9, n6, Nat.add_zero o, Nat.add_zero xDigest, dgAt4_of (p := xDigest) ((same_w (i := 0) (j := 1) (by decide) (by decide) (by decide) K10.flat k11).trans w10) w11
    ((same_w (i := 2) (j := 1) (by decide) (by decide) (by decide) K10.flat k11).trans ((same_w (i := 2) (j := 0) (by decide) (by decide) (by decide) K9.flat k10).trans (z9 2 (by decide))))
    ((same_w (i := 3) (j := 1) (by decide) (by decide) (by decide) K10.flat k11).trans ((same_w (i := 3) (j := 0) (by decide) (by decide) (by decide) K9.flat k10).trans (z9 3 (by decide))))] at n12
  obtain ⟨m13, h13, h⟩ := all_ok h
  obtain ⟨m14, h14, h⟩ := all_ok h
  obtain ⟨m15, h15, h⟩ := all_ok h
  obtain ⟨K15, o15, z15, n15⟩ := head (ob := 32) (by decide) K12 o12 h13 h14 h15
  obtain ⟨m16, h16, h⟩ := all_ok h
  obtain ⟨m17, h17, h⟩ := all_ok h
  obtain ⟨m18, h18, h⟩ := all_ok h
  obtain ⟨b, vb, w16, k16, K16, o16, n16⟩ := wrd (p := xDigest + 8 * 0) K15 o15 ⟨0, rfl, by decide⟩ h16
  obtain ⟨c, vc, w17, k17, K17, o17, n17⟩ := wrd (p := xDigest + 8 * 1) K16 o16 ⟨1, rfl, by decide⟩ h17
  obtain ⟨e, ve, w18, k18, K18, o18, n18⟩ := wrd (p := xDigest + 8 * 2) K17 o17 ⟨2, rfl, by decide⟩ h18
  have h19 := h
  obtain ⟨n19, -, K19, o19⟩ := nx (B := xDigest) (ob := 0) K18 o18 (fun _ _ => rfl) (by decide) (by decide) h19
  rw [n18, n17, n16, n15, n12, Nat.add_zero xDigest, dgAt4_of (p := xDigest)
    ((same_w (i := 0) (j := 2) (by decide) (by decide) (by decide) K17.flat k18).trans ((same_w (i := 0) (j := 1) (by decide) (by decide) (by decide) K16.flat k17).trans w16))
    ((same_w (i := 1) (j := 2) (by decide) (by decide) (by decide) K17.flat k18).trans w17) w18
    ((same_w (i := 3) (j := 2) (by decide) (by decide) (by decide) K17.flat k18).trans ((same_w (i := 3) (j := 1) (by decide) (by decide) (by decide) K16.flat k17).trans
      ((same_w (i := 3) (j := 0) (by decide) (by decide) (by decide) K15.flat k16).trans (z15 3 (by decide)))))] at n19
  have ei : openIn g o xi.toNat = ⟨a.toBitVec, xi.toBitVec, 0, 0⟩ := by
    unfold openIn; rw [← ow K9 o9 (by decide) va, show BitVec.ofNat 64 xi.toNat = xi.toBitVec from (BitVec.ofNat_toNat _ _).trans (by simp)]
  have ee : openEnd g o = ⟨b.toBitVec, c.toBitVec, e.toBitVec, 0⟩ := by
    unfold openEnd; rw [← ow K15 o15 (by decide) vb, ← ow K16 o16 (by decide) vc, ← ow K17 o17 (by decide) ve]
  refine ⟨K19, o19, ?_⟩
  rw [ei, ee]
  exact n19.trans rfl

/-- **What an opening comes to**, before that is compared. -/
theorem account_up {o ib : Nat} (F : Flat g) (ho : input ≤ o ∧ o < 2 ^ 41) (ha : wd g xAt = some (.ofNat o)) (hb : ∃ x, wd g zInbox = some x ∧ x.toNat = ib)
    (h : (Stm.all (accountF.list.take 19)).eval S statements (n + 1) d g = .ok m') : Keeps openedW g m' ∧ wd m' zOpening = some (.ofNat o) ∧ wd m' xAt = some (.ofNat (o + 1312)) ∧
      ∃ pl : UInt64, g.load .b4 (.ofNat (o + 96)) = some pl ∧
        dgAt4 m' (.ofNat xNode) = chain turbo [chain turbo [openAcc g o pl.toNat, dgAt4 g (.ofNat o), openIn g o ib], dgAt4 g (.ofNat (o + 32)), openEnd g o] := by
  have i0 : input = 17179869184 := rfl
  obtain ⟨xi, hb, bi⟩ := hb
  obtain ⟨m1, h1, hh⟩ := all_ok h
  -- The bytes of the opening.
  obtain ⟨u1, q1, q⟩ := all_ok h1
  obtain ⟨-, rfl⟩ := must_ok q1
  obtain ⟨u2, q2, q⟩ := all_ok q
  obtain ⟨u3, q3, q4⟩ := all_ok q
  obtain ⟨v, hv, w1, k1⟩ := put_word (by decide) F q2
  rw [at_val, ha] at hv; cases hv
  obtain ⟨v2, hv2, w2, k2⟩ := put_word (by decide) k1.flat q3
  obtain ⟨-, -, -, k3⟩ := put_word (by decide) k2.flat q4
  have K1 : Keeps openedW u1 m1 := ((k1.mono (by decide)).trans (k2.mono (by decide))).trans (k3.mono (by decide))
  have F1 := K1.flat
  have o1 : wd m1 zOpening = some (.ofNat o) := by rw [k3.wd k2.flat (by decide) (by decide), k2.wd k1.flat (by decide) (by decide)]; exact w1
  have a1 : wd m1 xAt = some (.ofNat (o + 1312)) := by
    rw [k3.wd k2.flat (by decide) (by decide), w2]
    obtain ⟨x, y, hx, hy, rfl⟩ := Life.bin_some hv2
    rw [at_val, k1.wd F (by decide) (by decide), ha] at hx
    cases hx; cases hy; exact congrArg some (ofNat_add o 1312)
  have b1 : wd m1 zInbox = some xi := by rw [K1.wd F (by decide) (by decide)]; exact hb
  have far : ∀ {p k : Nat}, input ≤ p → Off openedW p k := fun h w hw => by
    simp only [openedW, leafW, List.mem_cons, List.not_mem_nil, or_false] at hw
    have e1 : xAt + 8 ≤ input := by decide
    have e2 : xLeft + 8 ≤ input := by decide
    rcases hw with rfl | rfl | hw
    · exact .inr (Nat.le_trans e1 h)
    · exact .inr (Nat.le_trans e2 h)
    · exact off_leaf h w (by simp only [leafW, List.mem_cons, List.not_mem_nil, or_false]; exact hw)
  obtain ⟨m2, h2, h⟩ := all_ok hh
  obtain ⟨z2, k4⟩ := zeros_ok (p := xNode) (by decide) K1.flat h2
  have K2 : Keeps leafW m1 m2 := k4.mono (W' := leafW) (by decide)
  have o2 : wd m2 zOpening = some (.ofNat o) := by rw [k4.wd K1.flat (by decide) (by decide)]; exact o1
  have n2 : dgAt4 m2 (.ofNat xNode) = Dg.zero := dgAt4_of (z2 0 (by decide)) (z2 1 (by decide)) (z2 2 (by decide)) (z2 3 (by decide))
  obtain ⟨m3, h3, h⟩ := all_ok h
  -- The record.
  have two : ∀ {a b : GuestMem}, Keeps [(lanes, 448), (xNode, 32)] a b → Keeps leafW a b := fun k => k.mono (by decide)
  obtain ⟨K3, o3, n3⟩ := record_ok (g := m1) F1 ho 5 0 rfl K2 o2 h3
  rw [n2] at n3
  -- Its place, and the levels.
  obtain ⟨m4, h4, h⟩ := all_ok h
  obtain ⟨m5, h5, h⟩ := all_ok h
  obtain ⟨pl, hp, w4', k5⟩ := put_word (by decide) K3.flat h4
  have hp : m1.load .b4 (.ofNat (o + 96)) = some pl := by
    have e : (w4 rec_).val m3 = m3.load .b4 (.ofNat (o + 96)) := by
      show (((at_ zOpening).val m3).bind fun x => some (x + 96)).bind (fun a => m3.load .b4 (a + off (.ofNat 0))) = _
      rw [at_val, o3]; show m3.load .b4 (UInt64.ofNat o + .ofNat 96 + off (.ofNat 0)) = _; rw [off_zero, UInt64.add_zero, ofNat_add]
    rw [e, K3.load F1 (off_leaf (by rw [lit_toNat (by omega)]; omega))] at hp; exact hp
  have pl32 : pl.toNat < 2 ^ 32 := by
    rw [(load_some F1 hp).2]; exact UInt32.toNat_toUInt64 _ ▸ UInt32.toNat_lt _
  have K4 := K3.trans (k5.mono (W' := leafW) (by decide))
  obtain ⟨z, hz, w5, k6⟩ := put_word (by decide) K4.flat h5
  cases hz
  have K5 := K4.trans (k6.mono (W' := leafW) (by decide))
  have o5 : wd m5 zOpening = some (.ofNat o) := by rw [k6.wd K4.flat (by decide) (by decide), k5.wd K3.flat (by decide) (by decide)]; exact o3
  have n5 : dgAt4 m5 (.ofNat xNode) = chain turbo (openRec m1 o) := by
    rw [k6.dg4At K4.flat (by decide) (by decide), k5.dg4At K3.flat (by decide) (by decide), n3]; rfl
  obtain ⟨m6, h6, h⟩ := all_ok h
  have J := levels_ok (g := m1) (o := o) (pl := pl.toNat) (top := openAcc m1 o pl.toNat) F1 ho pl32 _ _ 0 (by decide)
    ⟨K5, o5, by rw [k6.wd K4.flat (by decide) (by decide), UInt64.ofNat_toNat]; exact w4', w5, by rw [n5, Nat.pow_zero, Nat.div_one]; rfl⟩ h6
  have n6 : dgAt4 m6 (.ofNat xNode) = openAcc m1 o pl.toNat := by
    have := J.node; rwa [List.drop_eq_nil_of_le (by simp [openSibs])] at this
  obtain ⟨r1, r2, r3⟩ := chains_up (g := m1) F1 ho b1 J.keeps J.opening n6 h
  obtain ⟨s1, s2, s3, s4, s5, -, -⟩ := SolanaLift.Vault.open_same (ib := xi.toNat) (pl := pl.toNat) F K1 far ho
  refine ⟨K1.trans (r1.mono (by decide)), r2, by rw [r1.wd F1 (by decide) (by decide)]; exact a1, pl, ?_, ?_⟩
  · rw [← hp]; exact (K1.load F (far (by rw [lit_toNat (by omega)]; omega))).symm
  · rw [r3, s1, s2, s3, s4, s5, bi]
end

/-! ## The account of a dead ledger: its opening -/

def escU (who : Nat → Nat) : List Nat := regionsOf [0, 1, 2, 3, 4] who
def escCap : Nat → Nat := capOf 1314
/-- What the opening writes. -/
def openSpans : List Span := openedW.map fun x => ⟨0, x.1 - heap, some x.2⟩
/-- What is known between two levels. -/
def midWs (l : Nat) : List (Nat × V) := [(zLevel - heap, .lit (.ofNat l)), (zPlace - heap, .old .b4 rData 98), (zOpening - heap, .ptr rData 2)]
def openedWs : List (Nat × V) := [(zOpening - heap, .ptr rData 2)]

def zeroTail (r o : Nat) : List (List Fact) := [[⟨.eq, .old .b8 r o, .lit 0, true⟩]] ++ [[⟨.eq, .old .b8 r (o + 8), .lit 0, true⟩]] ++ [[⟨.eq, .old .b2 r (o + 16), .lit 0, true⟩]]
/-- What is asked before the opening; `k` is the place of the account that is paid. -/
def headAsks (k : Nat) : List (List Fact) :=
  shapeAsks 5 1314 ++ ptrsDiffer [(1, 2), (1, 3), (2, 3), (1, 5), (2, 5), (3, 5), (k, 5)] ++ [[⟨.eq, .old .b1 rData 1, .lit 0, true⟩]] ++ zeros 5 aKey ++ nes k aKey 2 aKey ++ nes k aKey 3 aKey ++ vaultAsks 2 1 ++ zeroTail 2 (aData + (vState + 32))

def escA (who : Nat → Nat) : Way × List Need := (walks (escU who) escCap 400 1 (escape.list.take 16) ⟨begins [0, 1, 2, 3, 4] who, [], [], []⟩).getD default
/-- The side of the place at level `l`, asked twice. -/
def atFact (l : Nat) (v : UInt64) (c : Bool) : Fact := ⟨.ne, .bin .and (.bin .rsh (.old .b4 rData 98) (.lit (.ofNat l))) (.lit 1), .lit v, c⟩

def stepFits (who : Nat → Nat) (ss : List Stm) (s0 : Way) (ws : List (Nat × V)) (ok : Need → Bool) : Bool := match walks (escU who) escCap 400 2 ss s0 with
  | some x => within openSpans (escA who).1.sym.cells x.1.sym.cells && x.2.all ok &&
    ws.all fun y => decide (y.1 + 8 ≤ 32768) && y.2.before (escA who).1.sym.given && decide (Sym.look .b8 0 y.1 x.1.sym.cells = some y.2)
  | none => false

def headFits (who : Nat → Nat) : Bool :=
  decide (walks (escU who) escCap 400 1 (escape.list.take 16) ⟨begins [0, 1, 2, 3, 4] who, [], [], []⟩ = some (escA who)) && (escA who).2.all (·.plain (headAsks (who 3 + 1))) && (escA who).1.sym.cells.all Cell.inHeap &&
  points (escA who).1.sym [(xAt, rData, 2)] && decide (Sym.look .b8 0 (zInbox - heap) (escA who).1.sym.cells = some (was 2 vInbox)) &&
  (List.range 4).all (fun j => decide (Sym.look .b8 0 (zState + 8 * j - heap) (escA who).1.sym.cells = some (was 2 (vState + 8 * j)))) &&
  stepFits who (accountF.list.take 5) { (escA who).1 with picks := [] } (midWs 0) (fun _ => false) && stepFits who ((accountF.list.drop 6).take 13) ((escA who).1.knows openSpans (midWs 32) []) openedWs (fun _ => false)
def levelFits (who : Nat → Nat) (l : Nat) (c : Bool) : Bool :=
  stepFits who [levelStm] ((escA who).1.knows openSpans (midWs l) [c, !c]) (midWs (l + 1)) (·.plain ([[atFact l 0 c]] ++ [[atFact l 1 (!c)]])) &&
  decide ((Kit.lt (at_ zLevel) 32).told (escU who) escCap ((escA who).1.knows openSpans (midWs (l + 1)) []).sym.cells = some (decide (l + 1 < 32)))

theorem head_way {who : Nat → Nat} (hw : who = id ∨ who = selfToo) : headFits who = true := by
  rcases hw with rfl | rfl
  · decide +kernel
  · decide +kernel
theorem level_way {who : Nat → Nat} (hw : who = id ∨ who = selfToo) : ∀ l, l < 32 → ∀ c, levelFits who l c = true := by
  have : ∀ who, who = id ∨ who = selfToo → (List.range 32).all (fun l => [true, false].all fun c => levelFits who l c) = true := by
    intro who hw
    rcases hw with rfl | rfl
    · decide +kernel
    · decide +kernel
  intro l hl c
  exact List.all_eq_true.mp (List.all_eq_true.mp (this who hw) l (List.mem_range.2 hl)) c (by cases c <;> simp)

theorem sides_hold {ε : Env} {pl : UInt64} {l : Nat} (h : (V.old .b4 rData 98).val ε = pl) : ∀ f ∈ [[atFact l 0 (((pl >>> (UInt64.ofNat l &&& 63)) &&& 1) != 0)]] ++ [[atFact l 1 (!(((pl >>> (UInt64.ofNat l &&& 63)) &&& 1) != 0))]], ∃ x ∈ f, x.holds ε := by
  refine and_facts (side_fact ?_) (side_fact ?_)
  · show ((((V.old .b4 rData 98).val ε >>> (UInt64.ofNat l &&& 63)) &&& 1) != 0) = _; rw [h]
  · show ((((V.old .b4 rData 98).val ε >>> (UInt64.ofNat l &&& 63)) &&& 1) != 1) = _
    rw [h]
    have two : ∀ x : UInt64, x &&& 1 = 0 ∨ x &&& 1 = 1 := fun x => by
      have := Nat.mod_two_eq_zero_or_one x.toNat
      have e : (x &&& 1).toNat = x.toNat % 2 := by rw [UInt64.toNat_and]; exact Nat.and_one_is_mod _
      rcases this with h | h
      · left; apply UInt64.toNat_inj.mp; rw [e, h]; rfl
      · right; apply UInt64.toNat_inj.mp; rw [e, h]; rfl
    rcases two (pl >>> (UInt64.ofNat l &&& 63)) with e | e <;> rw [e] <;> rfl

section
variable {S : Runtime} {g0 g : GuestMem} {D : Nat} {A L : Nat → Nat} {who : Nat → Nat}

/-- The root of the state that an opening at `o` is of, for the place `pl` and `ib` entries taken in. -/
def openRoot (g : GuestMem) (o pl ib : Nat) : Dg := chain turbo [chain turbo [openAcc g o pl, dgAt4 g (.ofNat o), openIn g o ib], dgAt4 g (.ofNat (o + 32)), openEnd g o]

/-- A piece of the opening. -/
theorem step_goes (T : Tidy' S) (Y : SystemDoes S) (hw : who = id ∨ who = selfToo) (ta : Trail.tight ⟨⟨(escA who).1.sym, (escA who).1.log, []⟩, (escA who).1.evs⟩ = true) {ss : List Stm} {s0 : Way} {ps : List Bool} {ws : List (Nat × V)} {ok : Need → Bool}
    (same : s0.log = (escA who).1.log ∧ s0.evs = (escA who).1.evs ∧ s0.sym.facts = (escA who).1.sym.facts ∧ s0.sym.given = (escA who).1.sym.given) (e : stepFits who ss { s0 with picks := ps } ws ok = true) {ε : Env} {m : GuestMem}
    (st : Stood S ε (escU who) escCap s0 m) (met : ∀ ε', ε.Grows ε' (escA who).1.sym.given → ∀ x : Need, ok x = true → x.met S ε' (escU who)) :
    ∃ ε' m', ε.Grows ε' (escA who).1.sym.given ∧ Thrus S 2 ss m m' ∧ Stood S ε' (escU who) escCap ((escA who).1.knows openSpans ws []) m' := by
  have fit : openSpans.all (·.fits (escU who)) = true := by rcases hw with rfl | rfl <;> decide
  have u0 : 0 ∈ escU who := mem_regionsOf.2 (.inl rfl)
  unfold stepFits at e
  split at e
  · rename_i x hx
    obtain ⟨e1, e3⟩ := Bool.and_eq_true_iff.1 e
    obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e1
    exact knows_goes T Y (a := (escA who).1) (s0 := s0) (b := x.1) (ns := x.2) fit same ta hx e1 (.inr u0) e3 st fun ε' G y hy => met ε' G y (List.all_eq_true.mp e2 y hy)
  · cases e

set_option maxHeartbeats 1600000 in
/-- **An opening that is of the vault's state goes through.** -/
theorem opening_goes (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (low : input + 16 ≤ D ∧ D + 1314 < 2 ^ 40) (hw : who = id ∨ who = selfToo) (ta : Trail.tight ⟨⟨(escA who).1.sym, (escA who).1.log, []⟩, (escA who).1.evs⟩ = true) {ε : Env} {m : GuestMem}
    (bd : ε.base rData = D) (e0 : ε.g0 = g) (st : Stood S ε (escU who) escCap (escA who).1 m) {pl ib : UInt64} (hp : g.load .b4 (.ofNat (D + 98)) = some pl) (vi : (was 2 vInbox).val ε = ib)
    {root : Nat → UInt64} (vr : ∀ j, j < 4 → (was 2 (vState + 8 * j)).val ε = root j) (opens : dg4 root = openRoot g (D + 2) pl.toNat ib.toNat) :
    ∃ ε' m', ε.Grows ε' (escA who).1.sym.given ∧ Thru S 1 (.call 8) m m' ∧ Stood S ε' (escU who) escCap ((escA who).1.knows openSpans openedWs []) m' := by
  have h0 : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have u0 : 0 ∈ escU who := mem_regionsOf.2 (.inl rfl)
  have hh := head_way hw
  simp only [headFits, Bool.and_eq_true] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩, f8⟩ := hh
  have Km : Keeps [(heap, 32768)] g m := by have := st.holds.only_heap f3; rwa [e0] at this
  have far : ∀ {a k : Nat}, input ≤ a → a < 2 ^ 41 → Off [(heap, 32768)] (UInt64.ofNat a).toNat k := fun h h' => by rw [lit_toNat (by omega)]; exact off_heap h
  -- To the first level.
  obtain ⟨ε1, m1, G1, r1, st1⟩ := step_goes T Y hw ta (s0 := (escA who).1) (ps := []) (ok := fun _ => false) ⟨rfl, rfl, rfl, rfl⟩ f7 st fun _ _ _ h => Bool.noConfusion h
  -- The levels.
  have place : ∀ {ε' : Env}, ε.Grows ε' (escA who).1.sym.given → (V.old .b4 rData 98).val ε' = pl := fun G => by
    show (Env.g0 _ |>.load .b4 (.ofNat (Env.base _ rData + 98))).getD 0 = pl
    rw [G.base, G.g0, bd, e0, hp]; rfl
  have levels : ∀ (k l : Nat) {ε1 : Env} {m1 : GuestMem}, l + (k + 1) = 32 → ε.Grows ε1 (escA who).1.sym.given → Stood S ε1 (escU who) escCap ((escA who).1.knows openSpans (midWs l) []) m1 →
      ∃ ε' m', ε.Grows ε' (escA who).1.sym.given ∧ Thru S 2 (.loop levelStm (Kit.lt (at_ zLevel) 32)) m1 m' ∧ Stood S ε' (escU who) escCap ((escA who).1.knows openSpans (midWs 32) []) m' := by
    intro k
    induction k with
    | zero =>
      intro l ε1 m1 hl G1 st1
      obtain rfl : l = 31 := by omega
      have h := level_way hw 31 (by decide) (((pl >>> (UInt64.ofNat 31 &&& 63)) &&& 1) != 0)
      replace h := (Bool.and_eq_true_iff.1 h).imp id of_decide_eq_true
      obtain ⟨ε2, m2, G2, r2, st2⟩ := step_goes T Y hw ta (s0 := (escA who).1.knows openSpans (midWs 31) []) (ps := [_, _]) ⟨rfl, rfl, rfl, rfl⟩ h.1 st1 fun ε' G x hx => plain_met (sides_hold (place (G1.trans G (Nat.le_refl _)))) hx
      obtain ⟨_, r2, rfl⟩ := r2
      exact ⟨ε2, m2, G1.trans G2 (Nat.le_refl _), r2.last (Test.told_val st2.holds st2.reach h.2), st2⟩
    | succ k ih =>
      intro l ε1 m1 hl G1 st1
      have h := level_way hw l (by omega) (((pl >>> (UInt64.ofNat l &&& 63)) &&& 1) != 0)
      replace h := (Bool.and_eq_true_iff.1 h).imp id of_decide_eq_true
      obtain ⟨ε2, m2, G2, r2, st2⟩ := step_goes T Y hw ta (s0 := (escA who).1.knows openSpans (midWs l) []) (ps := [_, _]) ⟨rfl, rfl, rfl, rfl⟩ h.1 st1 fun ε' G x hx => plain_met (sides_hold (place (G1.trans G (Nat.le_refl _)))) hx
      obtain ⟨_, r2, rfl⟩ := r2
      obtain ⟨ε3, m3, G3, r3, st3⟩ := ih (l + 1) (by omega) (G1.trans G2 (Nat.le_refl _)) st2
      exact ⟨ε3, m3, G3, r2.round ((Test.told_val st2.holds st2.reach h.2).trans (congrArg some (decide_eq_true (by omega)))) r3, st3⟩
  obtain ⟨ε2, m2, G2, r2, st2⟩ := levels 31 0 rfl G1 st1
  -- The rest, to the root.
  obtain ⟨ε3, m3, G3, r3, st3⟩ := step_goes T Y hw ta (s0 := (escA who).1.knows openSpans (midWs 32) []) (ps := []) (ok := fun _ => false) ⟨rfl, rfl, rfl, rfl⟩ f8 st2 fun _ _ _ h => Bool.noConfusion h
  have parts : accountF.list.take 19 = accountF.list.take 5 ++ ([.loop levelStm (Kit.lt (at_ zLevel) 32)] ++ (accountF.list.drop 6).take 13) := rfl
  have up : Thrus S 2 (accountF.list.take 19) m m3 := by rw [parts]; exact r1.append (Thrus.append (m := m2) ⟨m2, r2, rfl⟩ r3)
  -- What it comes to.
  have xa : wd m xAt = some (.ofNat (D + 2)) := by have := points_ok st.holds st.reach u0 rfl f4 (p := xAt) (r := rData) (o := 2) (by simp); rwa [bd] at this
  have xi : wd m zInbox = some ib := (st.holds.hword st.reach u0 rfl (by decide) (by decide) (of_decide_eq_true f5)).trans (congrArg some vi)
  have zs : ∀ j, j < 4 → wd m (zState + 8 * j) = some (root j) := fun j hj => by
    have cz : zState = 12884904592 := rfl
    exact (st.holds.hword st.reach u0 rfl (by omega) (by omega) (of_decide_eq_true (List.all_eq_true.mp f6 j (List.mem_range.2 hj)))).trans (congrArg some (vr j hj))
  obtain ⟨N, hN⟩ := Thru.of_all up
  obtain ⟨Kw, zo, -, pl', hp', node⟩ := account_up Km.flat (by omega) xa ⟨ib, xi, rfl⟩ (hN (N + 1) (Nat.le_succ N))
  have pe : pl' = pl := by
    rw [Km.load F (far (by omega) (by omega))] at hp'; exact Option.some.inj (hp'.symm.trans hp)
  rw [pe] at node
  obtain ⟨s1, s2, s3, s4, s5, -, -⟩ := SolanaLift.Vault.open_same (ib := ib.toNat) (pl := pl.toNat) (o := D + 2) F Km (fun h => off_heap h) (by omega)
  rw [s1, s2, s3, s4, s5] at node
  have node : dgAt4 m3 (.ofNat xNode) = dg4 root := node.trans opens.symm
  have K3 : Keeps [(heap, 32768)] m m3 := Kw.widen fun w hw => ⟨_, List.mem_singleton_self _, by revert hw; revert w; decide⟩
  have zs3 : ∀ j, j < 4 → wd m3 (zState + 8 * j) = some (root j) := fun j hj => by
    rw [Kw.wd Km.flat (by have cz : zState = 12884904592 := rfl; omega) (by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide)]; exact zs j hj
  have ns : ∀ j, j < 4 → wd m3 (xNode + 8 * j) = some (root j) := fun j hj => by
    have cn : xNode = 12884904416 := rfl
    obtain ⟨x, hx⟩ := (st3.reach.roomy st3.holds.lay.heap u0 rfl st3.holds.frame.rd).word st3.holds.flat (p := xNode + 8 * j) (by omega) (by omega)
    rw [hx]; refine congrArg some ?_
    have e : dgAt4 m3 (.ofNat xNode) = _ := dgAt4_wd m3 xNode
    rw [node] at e
    simp only [dg4, Dg.mk.injEq] at e
    obtain ⟨q0, q1, q2, q3⟩ := e
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> apply UInt64.toBitVec_inj.1 <;> symm
    · rw [show wd m3 xNode = some x from hx] at q0; exact q0
    · rw [show wd m3 (xNode + 8) = some x from hx] at q1; exact q1
    · rw [show wd m3 (xNode + 16) = some x from hx] at q2; exact q2
    · rw [show wd m3 (xNode + 24) = some x from hx] at q3; exact q3
  have one : ∀ j, j < 4 → Thru S 2 (must 341 (Kit.eq (.ld .b8 (lit xNode) (0 + 8 * j)) (.ld .b8 (lit zState) (0 + 8 * j)))) m3 m3 := fun j hj => .held (by
    show (m3.load .b8 (.ofNat xNode + off (.ofNat (0 + 8 * j)))).bind (fun a => (m3.load .b8 (.ofNat zState + off (.ofNat (0 + 8 * j)))).map (evalJcc64 .eq a)) = _
    rw [Nat.zero_add, off_nat (by omega), ofNat_add, ofNat_add, show m3.load .b8 (.ofNat (xNode + 8 * j)) = some (root j) from ns j hj, show m3.load .b8 (.ofNat (zState + 8 * j)) = some (root j) from zs3 j hj]
    show some (root j == root j) = _; simp)
  have last : Thrus S 2 (accountF.list.drop 19) m3 m3 := ⟨m3, one 0 (by decide), m3, one 1 (by decide), m3, one 2 (by decide), m3, one 3 (by decide), rfl⟩
  have all : Thru S 2 accountF m m3 := Thru.of_list (by rw [show accountF.list = accountF.list.take 19 ++ accountF.list.drop 19 from rfl]; exact up.append last)
  exact ⟨ε3, m3, G2.trans G3 (Nat.le_refl _), Thru.called (b := accountF) (by decide) rfl all, st3⟩
end

/-! ## The account of a dead ledger, paid -/

def restT : List Stm := escape.list.drop 17
def createS : Stm := create (at_ xLander) (at_ xRecord) [(lit (nameAt 0), 8), (vault + lit aKey, 32), (lit zPlace, 4)] (lit (8 + 256))
/-- What `leavePlace` does by whose the record is. -/
def byOwner : Stm := leavePlace.list.getD 2 .skip
def thereT : List Stm := restT.take 8 ++ leavePlace.list.take 3
def askT : List Stm := restT.take 8 ++ (leavePlace.list.take 2 ++ byOwner.list.take 3)
def markSpan : List Span := [⟨3, aData + 8, some 256⟩]
def entered (who : Nat → Nat) (ps : List Bool) : Way := (escA who).1.knows openSpans openedWs ps
/-- The number of the record's 2,048 places. -/
def blockV : V := .bin .rsh placeV (.lit 11)

def escWalk (who : Nat → Nat) (ss : List Stm) (a : Way) : Way × List Need := (walks (escU who) escCap 400 1 ss a).getD default
def escThere (who : Nat → Nat) : Way × List Need := escWalk who thereT (entered who [false])
def escAsk (who : Nat → Nat) : Way × List Need := escWalk who askT (entered who [true])
def escLaid (who : Nat → Nat) : Way × List Need := escWalk who (createS.list.take 5) (escAsk who).1
def escMade (who : Nat → Nat) (c3 c4 : Bool) : Way × List Need := escWalk who [.call 4] { (escLaid who).1 with picks := [c3, c4, c4] }
def escNamed (who : Nat → Nat) (c3 c4 : Bool) : Way × List Need := escWalk who [nameStm] (escMade who c3 c4).1
def escPaid (who : Nat → Nat) (a : Way) : Way × List Need := escWalk who (restT.drop 9) (a.loose markSpan [])

/-- What is asked of the opened record; and whether the program does not own the record of the places. -/
def recAsks (k : Nat) (no : Bool) : List (List Fact) :=
  let d (j : Nat) : V := .bin .xor (.old .b8 3 (aOwner + 8 * j)) (.old .b8 rProg (0 + 8 * j))
  [[⟨.ne, .old .b8 rData 162, .lit 0, true⟩]] ++ [[⟨.le, .old .b8 rData 162, .lit 3, true⟩]] ++ [[⟨.ne, leaves_, .lit 0, true⟩]] ++ [[⟨.lt, leaves_, .lit limit, true⟩]] ++ nes k aOwner rProg 0 ++ eqs k aKey rData 98 ++
  [[⟨.ne, .bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3)), .lit 0, no⟩]]
/-- The record of the places has the byte of this one. -/
def longAsks : List (List Fact) := [[⟨.lt, .bin .add (.lit 8) (.bin .rsh (.bin .and placeV (.lit 0x7ff)) (.lit 3)), .old .b8 3 aLen, true⟩]]
/-- And before the lamports go to the account in place `k`, which has `has`. -/
def paidAsks (has : V) : List (List Fact) :=
  [[⟨.le, was 2 vExited, was 2 vTaken, true⟩]] ++ [[⟨.le, leaves_, .bin .sub most (was 2 vEscaped), true⟩]] ++ [[⟨.le, .bin .add (was 2 vEscaped) leaves_, .bin .sub (was 2 vTaken) (was 2 vExited), true⟩]] ++ [[⟨.le, leaves_, lam 2, true⟩]] ++
  [[⟨.le, leaves_, .bin .sub most has, true⟩]]
/-- What the account has after the record is made. -/
def madeHas (k : Nat) (c3 c4 : Bool) : V := if k = 1 ∧ c4 = true then .bin .sub (lam 1) (payV 392 5 c3 c4) else lam k

def wayIs (who : Nat → Nat) (ss : List Stm) (a : Way) (r : Way × List Need) (ok : Need → Bool) : Bool := decide (walks (escU who) escCap 400 1 ss a = some r) && r.2.all ok
def placesHere (a : Way) : Bool := points a.sym [(xRecord, 3, 0)] && decide (Sym.look .b8 0 (zPlaceOut - heap) a.sym.cells = some placeV)
def paidFits (who : Nat → Nat) (a : Way) (has : V) : Bool := placesHere a && wayIs who (restT.drop 9) (a.loose markSpan []) (escPaid who a) (·.plain (paidAsks has)) &&
  decide (Sym.look .b8 (who 3 + 1) aLamports (escPaid who a).1.sym.cells = some (.bin .add has leaves_)) && tagHeld (escPaid who a).1
def thereFits (who : Nat → Nat) : Bool :=
  wayIs who thereT (entered who [false]) (escThere who) (fun x => x.plain (recAsks (who 3 + 1) false ++ longAsks) || x.isWordFind 3 "SSQESCAP" 2 zPlace 4 blockV) && (escThere who).1.sym.cells.all Cell.inHeap && paidFits who (escThere who).1 (lam (who 3 + 1))
def askFits (who : Nat → Nat) : Bool :=
  wayIs who askT (entered who [true]) (escAsk who) (·.plain (recAsks (who 3 + 1) true)) && decide ((Kit.ne (at_ zOne) 0).told (escU who) escCap (escAsk who).1.sym.cells = some false) &&
  wayIs who (createS.list.take 5) (escAsk who).1 (escLaid who) (fun _ => false) && (escLaid who).1.sym.cells.all Cell.inHeap &&
  points (escLaid who).1.sym [(idAt, rProg, 0), (cPayer, 1, 0), (cTarget, 3, 0)] && decide (Sym.look .b8 0 (cSeeds - heap) (escLaid who).1.sym.cells = some (.lit (.ofNat 3))) && decide (Sym.look .b8 0 (cLen - heap) (escLaid who).1.sym.cells = some (.lit (.ofNat 264)))
def newFits (who : Nat → Nat) (c3 c4 : Bool) : Bool :=
  wayIs who [.call 4] { (escLaid who).1 with picks := [c3, c4, c4] } (escMade who c3 c4) (fun x => x.plain makeAsks || x.isWordFind 3 "SSQESCAP" 2 zPlace 4 blockV || x.isRent || x.toldBy sysRent [.lit (.ofNat rentAt)] 5 rentNotes (rentAsks 392 5 c3 c4) ||
    x.isMake (escU who) 1 3 "SSQESCAP" 2 zPlace 4 blockV (fun log pay two => rentIn 5 log && pay = payV 392 5 c3 c4 && two = c4)) &&
  points (escMade who c3 c4).1.sym [(xRecord, 3, 0)] && wayIs who [nameStm] (escMade who c3 c4).1 (escNamed who c3 c4) (fun _ => false) && paidFits who (escNamed who c3 c4).1 (madeHas (who 3 + 1) c3 c4) &&
  decide (Sym.look .b8 3 aData (escPaid who (escNamed who c3 c4).1).1.sym.cells = some (.lit (Kit.word "SSQESCAP")))

theorem escape_way {who : Nat → Nat} (hw : who = id ∨ who = selfToo) : thereFits who = true ∧ askFits who = true ∧ ∀ c3 c4, newFits who c3 c4 = true := by
  rcases hw with rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, fun c3 c4 => by cases c3 <;> cases c4 <;> decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, fun c3 c4 => by cases c3 <;> cases c4 <;> decide +kernel⟩
theorem place_made : createRuns 1 3 3 (.lit (.ofNat 264)) = true := by decide +kernel

theorem way_is {who : Nat → Nat} {ss : List Stm} {a : Way} {r : Way × List Need} {ok : Need → Bool} (h : wayIs who ss a r ok = true) : walks (escU who) escCap 400 1 ss a = some (r.1, r.2) ∧ ∀ x ∈ r.2, ok x = true := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  exact ⟨of_decide_eq_true h1, List.all_eq_true.mp h2⟩

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g : GuestMem} {D : Nat} {A L : Nat → Nat} {who : Nat → Nat} {P : Port} {Bs : List (List Exit)} {rent : Nat}

/-- **A place that was not paid is marked.** -/
theorem mark_step {ε : Env} {X : Way} {m : GuestMem} (st : Stood S ε (escU who) escCap X m) (h : placesHere X = true) (b3 : ε.base 3 = A 2) (u3 : 3 ∈ escU who) (low : input ≤ A 2 ∧ A 2 + 10328 < 2 ^ 41) {pl : UInt64}
    (vp : placeV.val ε = pl) (free : bitOf m (A 2 + (aData + 8)) (pl.toNat % 2048) = false) : ∃ m', Thrus S 1 (leavePlace.list.drop 3) m m' ∧ Stood S ε (escU who) escCap (X.loose markSpan []) m' := by
  have u0 : 0 ∈ escU who := mem_regionsOf.2 (.inl rfl)
  have i0 : input = 17179869184 := rfl
  have a5 : aData = 88 := rfl
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  have F := st.holds.flat
  have xr : wd m xRecord = some (.ofNat (A 2)) := by have := points_ok st.holds st.reach u0 rfl h1 (p := xRecord) (r := 3) (o := 0) (by simp); rwa [b3] at this
  have zp : wd m zPlaceOut = some pl := (st.holds.hword st.reach u0 rfl (by decide) (by decide) (of_decide_eq_true h2)).trans (congrArg some vp)
  have q1 : (pl &&& 0x7ff).toNat = pl.toNat % 2048 := by rw [UInt64.toNat_and, show (0x7ff : UInt64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have q2 : ((pl &&& 0x7ff) &&& 7).toNat = pl.toNat % 2048 % 8 := by rw [UInt64.toNat_and, q1, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  let nth0 : E := .bin .and (at_ zPlaceOut) 0x7ff
  have iv : nth0.val m = some (pl &&& 0x7ff) := by show ((at_ zPlaceOut).val m).bind (fun a => some (a &&& 0x7ff)) = _; rw [at_val, zp]; rfl
  have pv : (at_ xRecord + .bin .rsh nth0 3 : E).val m = some (.ofNat (A 2 + pl.toNat % 2048 / 8)) := by
    show ((at_ xRecord).val m).bind (fun x => ((nth0.val m).bind fun i => some (i >>> ((3 : UInt64) &&& 63))).map (x + ·)) = _
    rw [at_val, xr, iv]
    have : (pl &&& 0x7ff) >>> ((3 : UInt64) &&& 63) = .ofNat (pl.toNat % 2048 / 8) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight, show ((3 : UInt64) &&& 63).toNat % 64 = 3 from by decide, lit_toNat (by omega), Nat.shiftRight_eq_div_pow, q1]
    simp only [Option.bind_some, Option.map_some, this, ofNat_add]
  have nv : (E.bin .and nth0 7).val m = some ((pl &&& 0x7ff) &&& 7) := by show (nth0.val m).bind (fun i => some (i &&& 7)) = _; rw [iv]; rfl
  have rd : Readable m (.ofNat (A 2 + (aData + 8) + pl.toNat % 2048 / 8)) (size .b1) := by
    unfold Readable; rw [st.holds.frame.rd]
    have := st.reach.bytes (r := 3) (o := aData + 8 + pl.toNat % 2048 / 8) (n := 1) u3 (by show _ ≤ 10328; omega)
    rwa [show ε.at_ 3 (aData + 8 + pl.toNat % 2048 / 8) = .ofNat (A 2 + (aData + 8) + pl.toNat % 2048 / 8) by unfold Env.at_; rw [b3]; exact congrArg _ (by omega)] at this
  have hx := load_word F rd
  have go := free_goes (S := S) (d := 1) (r := 352) F (by decide) pv nv q2 hx free
  obtain ⟨u, m', hm, set⟩ := mark_goes (S := S) (d := 1) F (by decide) pv nv hx (by rw [lit_toNat (by omega)]; omega)
  have fit : Span.fits (escU who) ⟨3, aData + 8, some 256⟩ = true := by
    simp only [Span.fits, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq]; exact ⟨⟨u3, by decide⟩, by decide⟩
  have H := stored st.holds (x := ⟨3, aData + 8, some 256⟩) fit (by rw [lit_toNat (by omega)]; show ε.base 3 + (aData + 8) ≤ _; rw [b3]; omega)
    (by rw [lit_toNat (by omega)]; show _ ≤ ε.base 3 + (aData + 8) + 256; rw [b3]; simp only [size]; omega) hm
  exact ⟨m', ⟨m, go, m', set, rfl⟩, st.wrote H []⟩

/-- **What the account had is paid**, from a state in which its place is not marked. `hv`: what is at the account by then. -/
theorem paid_step (T : Tidy' S) (Y : SystemDoes S) {ε : Env} {X : Way} {has : V} {hv n : UInt64} {m : GuestMem} (h : paidFits who X has = true) (st : Stood S ε (escU who) escCap X m) (b3 : ε.base 3 = A 2) (u3 : 3 ∈ escU who)
    (uk : who 3 + 1 ∈ escU who) (k5 : who 3 < 5) (bk : ε.base (who 3 + 1) = A 3) (low : input ≤ A 2 ∧ A 2 + 10328 < 2 ^ 41) {pl : UInt64} (vp : placeV.val ε = pl) (free : bitOf m (A 2 + (aData + 8)) (pl.toNat % 2048) = false)
    (facts : ∀ ε', ε.Grows ε' X.sym.given → (∀ f ∈ paidAsks has, ∃ x ∈ f, x.holds ε') ∧ has.val ε' = hv ∧ leaves_.val ε' = n) :
    ∃ ma mb, Thrus S 1 (leavePlace.list.drop 3) m ma ∧ Thrus S 1 (restT.drop 9) ma mb ∧ wd mb (A 3 + aLamports) = some (hv + n) ∧ Ends ε.g0 mb ∧
      ∀ v, Sym.look .b8 3 aData (escPaid who X).1.sym.cells = some (.lit v) → wd mb (A 2 + aData) = some v := by
  obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨ma, r1, st1⟩ := mark_step st h1 b3 u3 low vp free
  obtain ⟨e, ok⟩ := way_is h2
  obtain ⟨ε', mb, G, -, r2, st2⟩ := walks_goes T Y _ e st1 fun ε' G x hx => plain_met (facts ε' G).1 (ok x hx)
  obtain ⟨-, f2, f3⟩ := facts ε' G
  refine ⟨ma, mb, r1, r2, ?_, ends_of st2 G.g0 (mem_regionsOf.2 (.inl rfl)) rfl h4, fun v hv => ?_⟩
  rotate_left
  · have := st2.holds.word st2.reach (w := .b8) (r := 3) (o := aData) u3 (by decide) (by decide) hv
    rwa [show ε'.at_ 3 aData = .ofNat (A 2 + aData) by unfold Env.at_; rw [G.base, b3]] at this
  have rm : room (who 3 + 1) = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have cp : escCap (who 3 + 1) = 10328 := by unfold escCap capOf rData rProg; rw [ite_eq_right (by omega), ite_eq_right (by omega), rm]
  have := st2.holds.word st2.reach (w := .b8) (o := aLamports) uk (by rw [rm]; decide) (by rw [cp]; decide) (of_decide_eq_true h3)
  rw [show ε'.at_ (who 3 + 1) aLamports = .ofNat (A 3 + aLamports) by unfold Env.at_; rw [G.base, bk]] at this
  refine this.trans ?_
  show some (has.val ε' + leaves_.val ε') = _
  rw [f2, f3]

theorem last_first {A : Nat → Nat} (d : ∀ i j, i < 5 → j < 5 → i ≠ j → ¬ (i = 0 ∧ j = 3) → ¬ (i = 3 ∧ j = 0) → A i ≠ A j) :
    ∃ who, (who = id ∨ who = selfToo) ∧ SameOf [0, 1, 2, 3, 4] A who ∧ (who 1 = 1 ∧ who 2 = 2 ∧ who 4 = 4 ∧ who 0 = 0 ∧ who (who 3) = who 3 ∧ who 3 < 5 ∧ (who 3 = 0 ∨ who 3 = 3)) ∧ A 3 = A (who 3) := by
  by_cases e : A 3 = A 0
  · refine ⟨selfToo, .inr rfl, ⟨fun i hi => ?_, fun i hi j hj ei ej ne => ?_⟩, by decide, e⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, rfl, rfl⟩
      · exact ⟨by decide, rfl, rfl⟩
      · exact ⟨by decide, rfl, rfl⟩
      · exact ⟨by decide, rfl, e⟩
      · exact ⟨by decide, rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
      refine d i j (by omega) (by omega) ne ?_ ?_
      · rintro ⟨-, rfl⟩; exact absurd ej (by decide)
      · rintro ⟨rfl, -⟩; exact absurd ei (by decide)
  · refine ⟨id, .inl rfl, ⟨fun i hi => ⟨hi, rfl, rfl⟩, fun i hi j hj ei ej ne => ?_⟩, by decide, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    by_cases c : i = 0 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := c; exact Ne.symm e
    by_cases c' : i = 3 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := c'; exact e
    exact d i j (by omega) (by omega) ne c c'

theorem seeds_in : heap ≤ cSeeds ∧ cSeeds + 8 ≤ heap + 32768 := by decide
theorem len_in : heap ≤ cLen ∧ cLen + 8 ≤ heap + 32768 := by decide
theorem header_in : aData + 0 ≤ room 1 := by decide
theorem places_few : 264 ≤ growth ∧ (UInt64.ofNat 264).toNat = 264 := by decide

/-- **The record of the places is made of zeros.** -/
theorem made_zero (T : Tidy' S) (Y : SystemDoes S) {ε : Env} {X : Way} {m m' : GuestMem} (st : Stood S ε (escU who) escCap X m) (h5 : points X.sym [(idAt, rProg, 0), (cPayer, 1, 0), (cTarget, 3, 0)] = true)
    (h6 : decide (Sym.look .b8 0 (cSeeds - heap) X.sym.cells = some (.lit (.ofNat 3))) = true) (h7 : decide (Sym.look .b8 0 (cLen - heap) X.sym.cells = some (.lit (.ofNat 264))) = true) (b1 : ε.base 1 = A 0) (b3 : ε.base 3 = A 2)
    (u0 : 0 ∈ escU who) (u1 : 1 ∈ escU who) (u3 : 3 ∈ escU who) (up : rProg ∈ escU who) (l0 : input ≤ A 0 ∧ A 0 < 2 ^ 41) (l2 : input ≤ A 2 ∧ A 2 < 2 ^ 41) (len0 : wd m (A 0 + aLen) = some 0) (r : Thru S 1 (.call 4) m m') :
    ∀ i, i < 264 → (memOf m').byte (.ofNat (A 2 + aData + i)) = 0 := by
  have sd : Says m .b8 cSeeds (.ofNat 3) := fun y hy => Option.some.inj (hy.symm.trans (st.holds.hword st.reach u0 rfl seeds_in.1 seeds_in.2 (of_decide_eq_true h6)))
  have sl : Says m .b8 cLen (.ofNat 264) := fun y hy => Option.some.inj (hy.symm.trans (st.holds.hword st.reach u0 rfl len_in.1 len_in.2 (of_decide_eq_true h7)))
  have lg : aData + ((wd m (ε.base 1 + aLen)).getD 0).toNat ≤ ε.ext 1 := by
    rw [b1, len0]; exact Nat.le_trans header_in (st.holds.lay.wide 1 u1)
  have o1 : 1 ≤ 1 ∧ 1 ≤ 32 := by omega
  have o3 : 1 ≤ 3 ∧ 3 ≤ 32 := by omega
  obtain ⟨N, hN⟩ := r
  have le : N ≤ N + 1 + 1 := by omega
  have says : ∀ {p r o : Nat}, (p, r, o) ∈ [(idAt, rProg, 0), (cPayer, 1, 0), (cTarget, 3, 0)] → Says m .b8 p (.ofNat (ε.base r + o)) := fun hm y hy => Option.some.inj (hy.symm.trans (points_ok st.holds st.reach u0 rfl h5 hm))
  have w1 : Says m .b8 idAt (.ofNat (ε.base rProg)) := says (r := rProg) (o := 0) List.mem_cons_self
  have w2 : Says m .b8 cPayer (.ofNat (ε.base 1)) := says (r := 1) (o := 0) (List.mem_cons_of_mem _ List.mem_cons_self)
  have w3 : Says m .b8 cTarget (.ofNat (ε.base 3)) := says (r := 3) (o := 0) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have run : createF.eval S statements (N + 1) 2 m = .ok m' := called_ok (fs := statements) (k := 4) (b := createF) rfl (hN (N + 1 + 1) le)
  have made := (create_ok T Y st.holds.flat st.holds.lay (p := 1) (t := 3) (k := 3) (len := 264) u1 u3 u0 up o1 o3 (by decide) (by rw [b1]; exact l0.1) (by rw [b3]; exact l2.1)
    places_few.1 w1 w2 w3 sd sl lg (.inl rfl) place_made run).1.now.zero
  intro i hi
  have := made i (by rw [places_few.2]; exact hi)
  rwa [b3] at this

/-- What whoever makes the record of the places brings: an address where nobody is, a signature, and what the record has to hold, 392 bytes' worth. -/
structure MakesRecord (g : GuestMem) (A : Nat → Nat) (per : UInt64) : Prop where
  free : Plain g (A 2)
  payer : Plain g (A 0)
  signs : g.load .b1 (.ofNat (A 0 + aSigner)) = some 1
  has : ∃ x, wd g (A 0 + aLamports) = some x ∧ (392 * per).toNat ≤ x.toNat

/-- The instruction's data at `D` open the record of an account of Solana's in the vault's last state, at the place `pl`, which has `n` lamports. -/
structure ShowsAccount (g : GuestMem) (D : Nat) (P : Port) (pl n : UInt64) : Prop where
  way : g.load .b1 (.ofNat (D + 1)) = some 0
  place : g.load .b4 (.ofNat (D + 98)) = some pl
  opens : P.v.root = openRoot g (D + 2) pl.toNat P.v.inbox
  solana : ∃ kd, wd g (D + 162) = some kd ∧ kd ≠ 0 ∧ kd ≤ 3
  has : wd g (D + 170) = some n
  some_ : n ≠ 0
  most : n < limit

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6400000 in
/-- **An account of the last state of a frozen vault is paid at its own address**, whoever sends the escape, and it may be the account itself: with the vault, the record of the 2,048 places around, the account and the System program. The
place was not paid. Where the record is not there yet, who sends it makes it. What the vault has for its last state's accounts, what batches took in less what they let out and what has left since, covers the account: so it does where
that state's accounts have together what the ledger holds. The recipient gets the full amount unless it pays to create the places record. In that case it contributes exactly the shortfall above the record's previous balance. -/
theorem escape_accepted (Sv : Serves S) (Py : Pays S (progOf g D 1314)) {rate years : UInt64} (Rn : Rents S rate years) (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g 5 A L D 1314) (W : Whole g D 1314)
    (here : OurVault (progOf g D 1314) ⟨g, A 1⟩) (hV : Held P rent g (A 1)) (kp : Kept' P.v) (froz : P.v.frozen = true) (four : dw g (A 1) (vState + 32) = some 0 ∧ dw g (A 1) (vState + 40) = some 0 ∧ g.load .b2 (.ofNat (A 1 + (aData + (vState + 48)))) = some 0)
    {pl n : UInt64} (shows : ShowsAccount g D P pl n) (key : ∀ j, j < 4 → wd g (A 3 + (aKey + 8 * j)) = wd g (D + (98 + 8 * j))) (other : ¬ (Acc.mk g (A 3)).own (progOf g D 1314)) (left : P.v.left + n.toNat ≤ P.v.taken - amt P.v.exits)
    (unpaid : ¬ paidAt Q P.v pl.toNat) (at_ : At S (progOf g D 1314) (keyOf_ g A 1) .places (pl.toNat / 2048) (keyOf_ g A 2)) (r : Rec S K Q (progOf g D 1314) (keyOf_ g A 1) P Bs (keyOf_ g A 2) ⟨g, A 2⟩)
    (make : ¬ (Acc.mk g (A 2)).own (progOf g D 1314) → MakesRecord g A (perByte rate years)) (sys : ∀ j, j < 4 → wd g (A 4 + (aKey + 8 * j)) = some 0)
    (apart_ : ∀ i j, i < 5 → j < 5 → i ≠ j → ¬ (i = 0 ∧ j = 3) → ¬ (i = 3 ∧ j = 0) → A i ≠ A j) (k0 : keyOf_ g A 3 ≠ keyOf_ g A 1) (k1 : keyOf_ g A 3 ≠ keyOf_ g A 2)
    (few : ∀ i, i < 5 → ∀ x, wd g (A i + aLamports) = some x → x.toNat < 2 ^ 62) :
    ∃ g' y y', Thru S 1 escape g g' ∧ Ends g g' ∧ (¬ (Acc.mk g (A 2)).own (progOf g D 1314) → wd g' (A 2 + aData) = some (Kit.word "SSQESCAP")) ∧ wd g (A 3 + aLamports) = some y ∧ wd g' (A 3 + aLamports) = some y' ∧
      ∃ lr, wd g (A 2 + aLamports) = some lr ∧ y.toNat + n.toNat = y'.toNat +
        (open Classical in if A 3 = A 0 ∧ ¬ (Acc.mk g (A 2)).own (progOf g D 1314) then (392 * perByte rate years).toNat - lr.toNat else 0) := by
  have F := B.flat
  have h0 : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have gr : aData + growth = 10328 := rfl
  have ak : aKey = 8 := rfl
  have a5 : aData = 88 := rfl
  have ao : aOwner = 40 := rfl
  have ai : ∀ i, i < 5 → input ≤ A i ∧ A i + 10328 ≤ D := fun i hi => by have := B.small hi; omega
  have hD := B.walked.high; have lD := B.walked.low
  have a1 := ai 1 (by decide); have a2 := ai 2 (by decide); have a3 := ai 3 (by decide); have a0 := ai 0 (by decide); have a4 := ai 4 (by decide)
  obtain ⟨who, hw, q, ⟨w1, w2, w4, w0, w3, lt3, two⟩, e3⟩ := last_first apart_
  have hu : ∀ {i}, i ∈ [0, 1, 2, 3, 4] → who i = i → i + 1 ∈ escU who := fun hi e => mem_regionsOf.2 (.inr (.inr (.inr ⟨_, hi, e, rfl⟩)))
  have u0 : 0 ∈ escU who := mem_regionsOf.2 (.inl rfl)
  have up : rProg ∈ escU who := mem_regionsOf.2 (.inr (.inr (.inl rfl)))
  have u1 : 1 ∈ escU who := hu (i := 0) (by decide) w0
  have u2 : 2 ∈ escU who := hu (i := 1) (by decide) w1
  have u3 : 3 ∈ escU who := hu (i := 2) (by decide) w2
  have uk : who 3 + 1 ∈ escU who := hu (by rcases two with e | e <;> rw [e] <;> decide) w3
  let Good : Env → Prop := fun ε => ε.base = baseOf A D 1314 ∧ ε.g0 = g
  have grows : ∀ {ε ε' : Env} {n : Nat}, Good ε → ε.Grows ε' n → Good ε' := fun a G => ⟨G.base.trans a.1, G.g0.trans a.2⟩
  have base : ∀ {ε : Env} {i : Nat}, Good ε → i < 5 → ε.base (i + 1) = A i := fun a hi => by rw [a.1]; exact base_acct (by omega)
  have ow : ∀ {ε : Env} {i o : Nat} {x : UInt64}, Good ε → i < 5 → wd g (A i + o) = some x → (V.old .b8 (i + 1) o).val ε = x := fun a hi e => old_word a.1 a.2 (by omega) e
  have od : ∀ {ε : Env} {w : MemWidth} {o : Nat} {x : UInt64}, Good ε → g.load w (.ofNat (D + o)) = some x → (V.old w rData o).val ε = x := fun {ε w o x} a h => by
    show (ε.g0.load w (.ofNat (ε.base rData + o))).getD 0 = x
    rw [a.1, a.2, show g.load w (.ofNat (baseOf A D 1314 rData + o)) = some x from h]; rfl
  have ptr : ∀ {ε : Env} {i j : Nat}, Good ε → i < 5 → j < 5 → A i ≠ A j → (V.ptr (i + 1) 0).val ε ≠ (V.ptr (j + 1) 0).val ε := fun {ε i j} a hi hj ne e => by
    have e : UInt64.ofNat (ε.base (i + 1) + 0) = .ofNat (ε.base (j + 1) + 0) := e
    have e := congrArg UInt64.toNat e
    have := ai i hi; have := ai j hj
    rw [base a hi, base a hj, lit_toNat (by omega), lit_toNat (by omega)] at e
    exact ne (by simpa using e)
  have pw : ∀ {ε : Env}, Good ε → placeV.val ε = pl := fun a => od a shows.place
  have nw : ∀ {ε : Env}, Good ε → leaves_.val ε = n := fun a => od (w := .b8) a shows.has
  have pl32 : pl.toNat < 2 ^ 32 := by
    rw [(load_some F shows.place).2]; exact UInt32.toNat_toUInt64 _ ▸ UInt32.toNat_lt _
  have bv : ∀ {ε : Env}, Good ε → blockV.val ε = .ofNat (pl.toNat / 2048) := fun {ε} a => by
    show placeV.val ε >>> ((11 : UInt64) &&& 63) = _
    rw [pw a]; apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, show ((11 : UInt64) &&& 63).toNat % 64 = 11 from by decide, lit_toNat (by omega), Nat.shiftRight_eq_div_pow]
  -- What the vault says.
  obtain ⟨ib, i1, i2⟩ := hV.inbox
  obtain ⟨tk, t1, t2⟩ := hV.taken
  obtain ⟨xe, x1, x2⟩ := hV.exited
  obtain ⟨es, s1, s2⟩ := hV.escaped
  obtain ⟨lv, v1, v2⟩ := hV.lamports
  obtain ⟨root, rt1, rt2⟩ := hV.root
  have cov := kp.covered
  have ex_ : amt P.v.exits ≤ P.v.taken := by omega
  have rich_ := rich_left kp left ex_
  have fv := few 1 (by decide) lv v1
  have tkl := tk.toNat_lt
  obtain ⟨kd, kd1, kd2, kd3⟩ := shows.solana
  -- Up to the opening.
  have hh := head_way hw
  simp only [headFits, Bool.and_eq_true] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hh
  have st0 := begins_stands (S := S) (K := [0, 1, 2, 3, 4]) (who := who) B W (by decide) q []
  obtain ⟨ε1, m1, G1, -, rA, st1⟩ := walks_goes (C := escCap) (U := escU who) T Y _ (b := (escA who).1) (l := (escA who).2) (of_decide_eq_true f1) st0 fun ε G x hx => by
    have a : Good ε := grows ⟨rfl, rfl⟩ G
    refine plain_met (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (shape_facts B a.1 a.2) ?_) (one_holds (eq_fact ?_))) (zeros_hold fun j hj => ow (i := 4) a (by decide) (sys j hj)))
      (keys_differ W B a.1 a.2 (i := who 3) (k := 1) lt3 (by decide) (by unfold keyOf_ at k0 ⊢; rwa [e3] at k0))) (keys_differ W B a.1 a.2 (i := who 3) (k := 2) lt3 (by decide) (by unfold keyOf_ at k1 ⊢; rwa [e3] at k1)))
      (vault_facts W B a.1 a.2 (i := 1) (by decide) here hV (by rw [froz]; rfl))) (and_facts (and_facts (one_holds (eq_fact ?_)) (one_holds (eq_fact ?_))) (one_holds (eq_fact ?_)))) (List.all_eq_true.mp f2 x hx)
    · intro f hf
      simp only [ptrsDiffer, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨_, List.mem_singleton_self _, ne_fact ?_⟩
      · exact ptr a (i := 0) (j := 1) (by decide) (by decide) (apart_ 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))
      · exact ptr a (i := 0) (j := 2) (by decide) (by decide) (apart_ 0 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      · exact ptr a (i := 1) (j := 2) (by decide) (by decide) (apart_ 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      · exact ptr a (i := 0) (j := 4) (by decide) (by decide) (apart_ 0 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      · exact ptr a (i := 1) (j := 4) (by decide) (by decide) (apart_ 1 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      · exact ptr a (i := 2) (j := 4) (by decide) (by decide) (apart_ 2 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      · exact ptr a (i := who 3) (j := 4) lt3 (by decide) (by rw [← e3]; exact apart_ 3 4 (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact od a shows.way
    · exact ow (i := 1) a (by decide) four.1
    · exact ow (i := 1) a (by decide) four.2.1
    · exact old_word (i := 1) a.1 a.2 (by decide) four.2.2
  have g1 : Good ε1 := grows ⟨rfl, rfl⟩ G1
  -- The opening.
  obtain ⟨ε2, m2, G2, rB, st2⟩ := opening_goes T Y F (by omega) hw st1.tight (by rw [g1.1]; rfl) g1.2 st1 shows.place (ow (i := 1) g1 (by decide) i1) (fun j hj => ow (i := 1) g1 (by decide) (rt1 j hj))
    (by rw [rt2, shows.opens, i2])
  have g2 : Good ε2 := grows g1 G2
  have Kh : ∀ {ε : Env} {m : GuestMem} {X : Way}, Good ε → Stood S ε (escU who) escCap X m → X.sym.cells.all Cell.inHeap = true → Keeps [(heap, 32768)] g m := fun a st h => by have := st.holds.only_heap h; rwa [a.2] at this
  -- The record that was opened.
  have recs : ∀ {ε : Env} {no : Bool}, Good ε → (no = true ↔ ¬ (Acc.mk g (A 2)).own (progOf g D 1314)) → ∀ f ∈ recAsks (who 3 + 1) no, ∃ x ∈ f, x.holds ε := fun {ε no} a hno => by
    have there : ∀ {i j : Nat}, i < 5 → j < 4 → (∃ x, wd g (A i + (aOwner + 8 * j)) = some x) ∧ ∃ x, wd g (D + 1314 + 8 * j) = some x := fun hi hj => ⟨W.there B hi (by omega), W.prog B hj⟩
    refine and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (one_holds (ne_fact ?_)) (one_holds (le_fact ?_))) (one_holds (ne_fact ?_))) (one_holds (lt_fact ?_))) (nes_hold ?_)) (eqs_hold fun j hj => ?_)) (side_fact ?_)
    · rw [od (w := .b8) a kd1]; exact kd2
    · rw [od (w := .b8) a kd1]; exact UInt64.le_iff_toNat_le.1 kd3
    · rw [nw a]; exact shows.some_
    · rw [nw a]; exact UInt64.lt_iff_toNat_lt.1 shows.most
    · refine Classical.byContradiction fun no => other ((own_iff W B (i := 3) (by decide)).2 fun j hj x hx y hy => ?_)
      refine Classical.byContradiction fun ne => no ⟨j, hj, ?_⟩
      rw [ow (i := who 3) a lt3 (by rw [← e3]; exact hx), old_prog a.1 a.2 (o := 0 + 8 * j) (by rw [Nat.zero_add]; exact hy)]; exact ne
    · obtain ⟨x, hx⟩ := W.there B (i := 3) (by decide) (o := aKey + 8 * j) (by omega)
      rw [ow (i := who 3) a lt3 (by rw [← e3]; exact hx), od (w := .b8) (o := 98 + 8 * j) a ((key j hj).symm.trans hx)]
    · let d (j : Nat) : V := .bin .xor (.old .b8 3 (aOwner + 8 * j)) (.old .b8 rProg (0 + 8 * j))
      have dv : ∀ j, j < 4 → ∀ x y, wd g (A 2 + (aOwner + 8 * j)) = some x → wd g (D + 1314 + 8 * j) = some y → (d j).val ε = x ^^^ y := fun j hj x y hx hy => by
        show (V.old .b8 3 (aOwner + 8 * j)).val ε ^^^ (V.old .b8 rProg (0 + 8 * j)).val ε = _
        rw [ow (i := 2) a (by decide) hx, old_prog a.1 a.2 (o := 0 + 8 * j) (by rw [Nat.zero_add]; exact hy)]
      show ((((d 0).val ε ||| (d 1).val ε) ||| ((d 2).val ε ||| (d 3).val ε)) != 0) = no
      cases no with
      | true =>
        rw [bne_iff_ne]; intro z
        refine hno.1 rfl ((own_iff W B (i := 2) (by decide)).2 fun j hj x hx y hy => ?_)
        simp only [UInt64.or_eq_zero_iff] at z
        have : (d j).val ε = 0 := by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp only [z]
        rw [dv j hj x y hx hy, UInt64.xor_eq_zero_iff] at this; exact this
      | false =>
        have own : (Acc.mk g (A 2)).own (progOf g D 1314) := Classical.byContradiction fun o => absurd (hno.2 o) (by decide)
        have z : ∀ j, j < 4 → (d j).val ε = 0 := fun j hj => by
          obtain ⟨⟨x, hx⟩, y, hy⟩ := there (i := 2) (by decide) hj
          rw [dv j hj x y hx hy, (own_iff W B (i := 2) (by decide)).1 own j hj x hx y hy, UInt64.xor_self]
        rw [z 0 (by decide), z 1 (by decide), z 2 (by decide), z 3 (by decide)]; rfl
  have find : ∀ {ε : Env}, Good ε → Reach ε (escU who) escCap → ∀ x : Need, x.isWordFind 3 "SSQESCAP" 2 zPlace 4 blockV = true → x.met S ε (escU who) := fun a R x h =>
    word_at Sv T W B a.1 a.2 (Ks := [0, 1, 2, 3, 4]) (who := who) R (v := 1) (r := 2) ⟨by decide, w1, by decide⟩ (by decide) (by rw [bv a]; exact at_.2) h
  have paids : ∀ {ε : Env} {has : V} {hv : UInt64}, Good ε → has.val ε = hv → hv.toNat < 2 ^ 63 → ∀ f ∈ paidAsks has, ∃ x ∈ f, x.holds ε := fun {ε has hv} a e lt => by
    have vt : (was 2 vTaken).val ε = tk := ow (i := 1) a (by decide) t1
    have vx : (was 2 vExited).val ε = xe := ow (i := 1) a (by decide) x1
    have vs : (was 2 vEscaped).val ε = es := ow (i := 1) a (by decide) s1
    have nl := UInt64.lt_iff_toNat_lt.1 shows.most
    have : limit.toNat = 2 ^ 62 := rfl
    refine and_facts (and_facts (and_facts (and_facts (one_holds (le_fact ?_)) (one_holds (le_fact ?_))) (one_holds (le_fact ?_))) (one_holds (le_fact ?_))) (one_holds (le_fact ?_))
    · rw [vt, vx]; omega
    · show (leaves_.val ε).toNat ≤ (0xffffffffffffffff - (was 2 vEscaped).val ε).toNat
      rw [nw a, vs, most_sub]; omega
    · show ((was 2 vEscaped).val ε + leaves_.val ε).toNat ≤ ((was 2 vTaken).val ε - (was 2 vExited).val ε).toNat
      rw [nw a, vs, vt, vx, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), UInt64.toNat_add]; omega
    · rw [nw a, show (lam 2).val ε = lv from ow (i := 1) a (by decide) v1]; omega
    · show (leaves_.val ε).toNat ≤ (0xffffffffffffffff - has.val ε).toNat
      rw [nw a, e, most_sub]; omega
  obtain ⟨lk, lk1⟩ := W.there B (i := 3) (by decide) (o := aLamports) (by decide)
  have fk := few 3 (by decide) lk lk1
  have nl := UInt64.lt_iff_toNat_lt.1 shows.most
  have lim : limit.toNat = 2 ^ 62 := rfl
  have parts : escape.list = escape.list.take 16 ++ ([.call 8] ++ (restT.take 8 ++ ([leavePlace] ++ restT.drop 9))) := rfl
  have lparts : leavePlace.list = leavePlace.list.take 3 ++ leavePlace.list.drop 3 := rfl
  have done : ∀ {mt mp mb : GuestMem}, Thrus S 1 (restT.take 8) m2 mt → Thru S 1 leavePlace mt mp → Thrus S 1 (restT.drop 9) mp mb → Thru S 1 escape g mb := fun h1 h2 h3 => Thru.of_list (by
    rw [parts]; exact rA.append (Thrus.append ⟨_, rB, rfl⟩ (h1.append (Thrus.append ⟨_, h2, rfl⟩ h3))))
  obtain ⟨wT, wN, wM⟩ := escape_way hw
  have byteOff : ∀ {m : GuestMem} {j : Nat}, Keeps [(heap, 32768)] g m → j < 2048 → bitOf m (A 2 + (aData + 8)) j = bitOf g (A 2 + (aData + 8)) j := fun {m j} Km hj => by
    unfold bitOf
    rw [Km.byte _ fun ⟨w, hw', p1, p2⟩ => by
      cases List.mem_singleton.1 hw'
      rw [lit_toNat (by omega)] at p1 p2; dsimp only at p1 p2; omega]
  have jl : pl.toNat % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have pj : pl.toNat / 2048 * 2048 + pl.toNat % 2048 = pl.toNat := by omega
  by_cases own : (Acc.mk g (A 2)).own (progOf g D 1314)
  · -- The record is there.
    obtain ⟨hT, fP⟩ := Bool.and_eq_true_iff.1 wT
    obtain ⟨hT, hH⟩ := Bool.and_eq_true_iff.1 hT
    obtain ⟨eT, nT⟩ := way_is hT
    obtain ⟨-, -, size, pls⟩ := r.says at_ own
    obtain ⟨ε3, m3, G3, -, rT, st3⟩ := walks_goes T Y _ eT (st2.pick [false]) fun ε G x hx => by
      have a := grows g2 G
      rcases Bool.or_eq_true_iff.1 (nT x hx) with h | h
      · refine plain_met (and_facts (recs a ⟨fun h => (by cases h), fun h => absurd own h⟩) (one_holds (lt_fact ?_))) h
        obtain ⟨x, hx⟩ := W.there B (i := 2) (by decide) (o := aLen) (by decide)
        have sz : x.toNat = 264 := by
          have : ((wd g (A 2 + aLen)).getD 0).toNat = 264 := size
          rwa [hx] at this
        show ((8 : UInt64) + (placeV.val ε &&& 0x7ff) >>> ((3 : UInt64) &&& 63)).toNat < _
        have sh : ((pl &&& 0x7ff) >>> ((3 : UInt64) &&& 63)).toNat < 256 := by
          rw [UInt64.toNat_shiftRight, show ((3 : UInt64) &&& 63).toNat % 64 = 3 from by decide, UInt64.toNat_and, show (0x7ff : UInt64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
          omega
        rw [pw a, ow (i := 2) a (by decide) hx, sz, UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl]; omega
      · exact find a (st2.reach.grows G) x h
    have g3 : Good ε3 := grows g2 G3
    have Km := Kh g3 st3 hH
    have free : bitOf m3 (A 2 + (aData + 8)) (pl.toNat % 2048) = false := by
      rw [byteOff Km jl]
      cases z : bitOf g (A 2 + (aData + 8)) (pl.toNat % 2048) with
      | false => rfl
      | true => exact absurd (pj ▸ (pls _ jl).1 z) unpaid
    obtain ⟨ma, mb, r1, r2, last, en, name⟩ := paid_step T Y (hv := lk) (n := n) fP st3 (base (i := 2) g3 (by decide)) u3 uk lt3 (by rw [base g3 lt3, ← e3]) (by omega) (pw g3) free fun ε G =>
      ⟨paids (hv := lk) (grows g3 G) (ow (i := who 3) (grows g3 G) lt3 (by rw [← e3]; exact lk1)) (by omega), ow (i := who 3) (grows g3 G) lt3 (by rw [← e3]; exact lk1), nw (grows g3 G)⟩
    obtain ⟨mt, t1', t2'⟩ := Thrus.cut (a := restT.take 8) (b := leavePlace.list.take 3) rT
    obtain ⟨lr, lr1⟩ := W.there B (i := 2) (by decide) (o := aLamports) (by decide)
    refine ⟨mb, lk, _, done t1' (Thru.of_list (by rw [lparts]; exact t2'.append r1)) r2, g3.2 ▸ en, fun no => absurd own no, lk1, last, lr, lr1, ?_⟩
    have noCharge : ¬ (A 3 = A 0 ∧ ¬ (Acc.mk g (A 2)).own (progOf g D 1314)) := fun h => h.2 own
    rw [ite_eq_right noCharge, UInt64.toNat_add]; omega
  · -- It is made.
    obtain ⟨free3, payer, signs, x, hx, cov3⟩ := make own
    have fx := few 0 (by decide) x hx
    obtain ⟨lr, lr1⟩ := W.there B (i := 2) (by decide) (o := aLamports) (by decide)
    have fr := few 2 (by decide) lr lr1
    obtain ⟨cost, hc⟩ : ∃ cost, 392 * perByte rate years = cost := ⟨_, rfl⟩
    rw [hc] at cov3 ⊢
    generalize h3 : (years != 0x4000000000000000) = c3
    generalize h4 : decide (lr < cost) = c4
    obtain ⟨wN, n7⟩ := Bool.and_eq_true_iff.1 wN
    obtain ⟨wN, n6⟩ := Bool.and_eq_true_iff.1 wN
    obtain ⟨wN, n5⟩ := Bool.and_eq_true_iff.1 wN
    obtain ⟨wN, n4⟩ := Bool.and_eq_true_iff.1 wN
    obtain ⟨wN, n3⟩ := Bool.and_eq_true_iff.1 wN
    obtain ⟨n1, n2⟩ := Bool.and_eq_true_iff.1 wN
    obtain ⟨wM, m10⟩ := Bool.and_eq_true_iff.1 (wM c3 c4)
    obtain ⟨wM, m9⟩ := Bool.and_eq_true_iff.1 wM
    obtain ⟨wM, m8⟩ := Bool.and_eq_true_iff.1 wM
    obtain ⟨m6, m7⟩ := Bool.and_eq_true_iff.1 wM
    obtain ⟨eA, nA⟩ := way_is n1
    obtain ⟨ε3, m3, G3, -, rT, st3⟩ := walks_goes T Y _ eA (st2.pick [true]) fun ε G x hx => plain_met (recs (grows g2 G) ⟨fun _ => own, fun _ => rfl⟩) (nA x hx)
    have g3 : Good ε3 := grows g2 G3
    have tst := Test.told_val st3.holds st3.reach (of_decide_eq_true n2)
    obtain ⟨eL, nL⟩ := way_is n3
    obtain ⟨ε4, m4, G4, -, rL, st4⟩ := walks_goes T Y _ eL st3 fun _ _ x hx => Bool.noConfusion (nL x hx)
    have g4 : Good ε4 := grows g3 G4
    obtain ⟨eM, nM⟩ := way_is m6
    obtain ⟨ε5, m5, G5, -, rM, st5⟩ := walks_goes T Y _ eM (st4.pick [c3, c4, c4]) fun ε G x' hx' => by
      have a := grows g4 G
      have R := st4.reach.grows G
      have b0 : ε.base 0 = heap := by rw [a.1]; rfl
      have vr : (lam 3).val ε = lr := ow (i := 2) a (by decide) lr1
      have hw' := nM x' hx'
      simp only [Bool.or_eq_true] at hw'
      rcases hw' with (((h | h) | h) | h) | h
      · exact plain_met (make_facts (ptr a (i := 0) (j := 2) (by decide) (by decide) (apart_ 0 2 (by decide) (by decide) (by decide) (by decide) (by decide))) (ow (i := 0) a (by decide) payer.empty)
          (old_word (i := 0) a.1 a.2 (by decide) signs) (fun j hj => ow (i := 2) a (by decide) (free3.owner j hj)) (ow (i := 2) a (by decide) free3.empty)) h
      · exact find a R x' h
      · exact rent_met Rn R u0 rfl h
      · exact rent_facts Rn R u0 rfl b0 h3 h4 vr hc h
      · have kr : dgOf ε.g0 (.ofNat (ε.base 3 + aKey)) = keyOf_ g A 2 := by unfold keyOf_; rw [base (i := 2) a (by decide), a.2]
        have kv : dgOf ε.g0 (ε.at_ 2 aKey) = keyOf_ g A 1 := by unfold Env.at_ keyOf_; rw [base (i := 1) a (by decide), a.2]
        have pI : dgOf ε.g0 (ε.at_ rProg 0) = progOf g D 1314 := by unfold Env.at_ progOf; rw [a.1, a.2]; rfl
        have e1 := base (i := 0) a (by decide); have e2 := base (i := 1) a (by decide); have e3' := base (i := 2) a (by decide); have e5 := base (i := 4) a (by decide)
        refine make_met Py Sv T R (st4.ground.grows G) u0 rfl (z := 5) u2 up (by decide) (by decide) rfl (by rw [e2]; omega) (by rw [a.1]; show input ≤ D + 1314 ∧ D + 1314 < 2 ^ 41; omega) (by rw [e3']; omega) (by rw [e1]; omega)
          pI (by rw [kv, bv a, kr]; exact at_.2) (by rw [e5, a.2]; exact ⟨by omega, by omega, sys⟩) (by rw [e3', a.2]; exact free3) (by rw [e1, a.2]; exact payer) (by rw [e1, a.2]; exact signs)
          (x := x) (y := lr) (by rw [e1, a.2]; exact hx) (by rw [e3', a.2]; exact lr1) (fun log pay two ok lg => ?_) h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨ri, rfl⟩, rfl⟩ := ok
        have py := pay_told (k := 392) (r := 5) (c3 := c3) h4 vr (cost_told (k := 392) Rn h3 (rent_in Rn R u0 rfl b0 ri lg).1 hc)
        split at py
        · rename_i z; rw [ite_eq_left z]; have := py.1; have := py.2; omega
        · rename_i z; rw [ite_eq_right z]; exact py
    have g5 : Good ε5 := grows g4 G5
    obtain ⟨_, rC, rfl⟩ := rM
    obtain ⟨eN, nN⟩ := way_is m8
    obtain ⟨ε6, m6', G6, -, rN, st6⟩ := walks_goes T Y _ eN st5 fun _ _ x hx => Bool.noConfusion (nN x hx)
    have g6 : Good ε6 := grows g5 G6
    obtain ⟨_, rN, rfl⟩ := rN
    -- Its bytes are zero.
    have K4 := Kh g4 st4 n4
    have zero_ := made_zero T Y st4 n5 n6 n7 (base (i := 0) g4 (by decide)) (base (i := 2) g4 (by decide)) u0 u1 u3 up (by omega) (by omega)
      ((K4.wd F (p := A 0 + aLen) (by have : aLen = 80 := rfl; omega) (off_heap (by omega))).trans payer.empty) rC
    have K6 : Keeps [(A 2 + aData, 8)] m5 m6' := by
      obtain ⟨p, v, m, h1, -, h3', e⟩ := st_ran rN.runs
      cases e
      have xr := points_ok st5.holds st5.reach u0 rfl m7 (p := xRecord) (r := 3) (o := 0) (by simp)
      rw [base (i := 2) g5 (by decide)] at xr
      rw [at_val, xr] at h1; cases h1
      have K := store_keeps st5.holds.flat h3'
      rwa [off_nat (by decide), ofNat_add, lit_toNat (by omega)] at K
    have free : bitOf m6' (A 2 + (aData + 8)) (pl.toNat % 2048) = false := by
      have e : (memOf m6').byte (.ofNat (A 2 + (aData + 8) + pl.toNat % 2048 / 8)) = 0 := by
        rw [K6.byte _ fun ⟨w, hw', p1, p2⟩ => by
          cases List.mem_singleton.1 hw'
          rw [lit_toNat (by omega)] at p1 p2; dsimp only at p1 p2; omega, show A 2 + (aData + 8) + pl.toNat % 2048 / 8 = A 2 + aData + (8 + pl.toNat % 2048 / 8) by omega]
        exact zero_ _ (by omega)
      unfold bitOf; rw [e]; exact Nat.zero_testBit _
    -- What the account has by then.
    obtain ⟨hv, hv1, hv2⟩ : ∃ hv : UInt64, (∀ ε', ε6.Grows ε' (escNamed who c3 c4).1.sym.given → (madeHas (who 3 + 1) c3 c4).val ε' = hv) ∧ hv.toNat ≤ lk.toNat ∧ lk.toNat = hv.toNat + if A 3 = A 0 then cost.toNat - lr.toNat else 0 := by
      by_cases s : who 3 + 1 = 1 ∧ c4 = true
      · obtain ⟨s1', s2'⟩ := s
        subst s2'
        have s0 : who 3 = 0 := by omega
        have e30 : A 3 = A 0 := by rw [e3, s0]
        have xl : x = lk := by rw [e30] at lk1; exact Option.some.inj (hx.symm.trans lk1)
        have lt := of_decide_eq_true h4
        rw [UInt64.lt_iff_toNat_lt] at lt
        refine ⟨x - (cost - lr), fun ε' G => ?_, ?_, ?_⟩
        · have a := grows g6 G
          have rI : rentIn 5 (escNamed who c3 true).1.log = true := by rcases hw with rfl | rfl <;> cases c3 <;> decide +kernel
          have b0 : ε'.base 0 = heap := by rw [a.1]; rfl
          have t := st6.tight; simp only [Trail.tight, Bool.and_eq_true] at t
          have lg := (noted_grow G t.1.2 t.2 st6.log st6.evs).1
          unfold madeHas; rw [ite_eq_left ⟨s1', rfl⟩]
          show (lam 1).val ε' - ((costV 392 5 c3).val ε' - (lam 3).val ε') = _
          rw [cost_told (k := 392) Rn h3 (rent_in Rn (st6.reach.grows G) u0 rfl b0 rI lg).1 hc, show (lam 1).val ε' = x from ow (i := 0) a (by decide) hx, show (lam 3).val ε' = lr from ow (i := 2) a (by decide) lr1]
        · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega)), xl]; omega
        · have funded : cost.toNat - lr.toNat ≤ x.toNat := Nat.le_trans (Nat.sub_le _ _) cov3
          rw [← xl, ite_eq_left e30, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]
            exact funded)), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), Nat.sub_add_cancel funded]
      · refine ⟨lk, fun ε' G => ?_, Nat.le_refl _, ?_⟩
        · unfold madeHas; rw [ite_eq_right s]
          exact ow (i := who 3) (grows g6 G) lt3 (by rw [← e3]; exact lk1)
        · split
          · rename_i eq
            have alias : who 3 = 0 := two.resolve_right fun e =>
              q.apart 3 (by decide) 0 (by decide) e w0 (by decide) eq
            have enough : ¬ lr < cost := fun h => s ⟨by omega, h4.symm.trans (decide_eq_true h)⟩
            rw [UInt64.lt_iff_toNat_lt] at enough
            omega
          · rfl
    obtain ⟨hv2, hv3⟩ := hv2
    obtain ⟨ma, mb, r1, r2, last, en, name⟩ := paid_step T Y (hv := hv) (n := n) m9 st6 (base (i := 2) g6 (by decide)) u3 uk lt3 (by rw [base g6 lt3, ← e3]) (by omega) (pw g6) free fun ε G =>
      ⟨paids (hv := hv) (grows g6 G) (hv1 ε G) (by omega), hv1 ε G, nw (grows g6 G)⟩
    obtain ⟨mt, t1', t2'⟩ := Thrus.cut (a := restT.take 8) (b := leavePlace.list.take 2 ++ byOwner.list.take 3) rT
    obtain ⟨mu, t3', t4'⟩ := Thrus.cut (a := leavePlace.list.take 2) (b := byOwner.list.take 3) t2'
    have cr : Thru S 1 createS m3 m5 := Thru.of_list (by rw [show createS.list = createS.list.take 5 ++ [.call 4] from rfl]; exact rL.append ⟨_, rC, rfl⟩)
    have owner : Thru S 1 byOwner mu m6' := Thru.of_list (by
      rw [show byOwner.list = byOwner.list.take 3 ++ [.unless (Kit.ne (SolanaLift.Vault.at_ zOne) 0) (.seq createS nameStm)] from rfl]
      exact t4'.append ⟨_, Thru.other tst (cr.seq rN), rfl⟩)
    refine ⟨mb, lk, _, done t1' (Thru.of_list (by
      rw [show leavePlace.list = leavePlace.list.take 2 ++ ([byOwner] ++ leavePlace.list.drop 3) from rfl]; exact t3'.append (Thrus.append ⟨_, owner, rfl⟩ r1))) r2, g6.2 ▸ en, fun _ => name _ (of_decide_eq_true m10), lk1, last, lr, lr1, ?_⟩
    rw [UInt64.toNat_add]
    by_cases same : A 3 = A 0
    · rw [ite_eq_left ⟨same, own⟩]; rw [ite_eq_left same] at hv3; omega
    · have noCharge : ¬ (A 3 = A 0 ∧ ¬ (Acc.mk g (A 2)).own (progOf g D 1314)) := fun h => same h.1
      rw [ite_eq_right noCharge]; rw [ite_eq_right same] at hv3; omega
end
#assert_std_axioms freeze_accepted reclaim_accepted claim_accepted deposit_accepted escape_accepted
end Life
end SolanaLift.Vault
