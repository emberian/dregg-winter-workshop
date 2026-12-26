-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.NodeLogSigns
import PanZk.Zkvm.Samasika.Finality
import Dsig.Tactics.StdAxioms

/-!
# Two seals of one number convict, and the others go on

A seat seals an entry of the vault's log with its signature of 112 bytes (`sealed`): `SSQRTFY1`, the vault, the entry's number, and the two roots of what is in it. `ANCHOR` takes an entry with the
signatures of more than two thirds of the stake that is left. `SLASH` takes two such messages with one voter's signatures, of one vault and number and with other roots (`Convicts`, which is what
`Node.doubleSeal` in `solana-lift` asks, on the same bytes), and nothing else: whoever has them needs nobody's word.

* `a_conviction_is_a_fault_or_a_forgery`: whoever is convicted either did not go by its log (`NodeLogSigns.Life`), or one of the two signatures is of a message that it never signed.
  `honest_signsonce_never_convicted` is that with signatures that nobody forges, through every power cut.
* `conflicting_quorums_yield_one_third_slashable_stake`: of two certificates of other roots at one number, more than a third of the stake that is left signed both, and the two signatures of each of those convict it.
  `conflicting_quorums_across_a_conviction` is the same where somebody was convicted between the two.
* `post_conviction_quorum_liveness_and_safety`: a conviction takes the voter's weight out of what is left of the table of the running epoch. When those off the rules have less than a third of the rest,
  the seats on the rules are a quorum of that same table, and no two certificates by it differ.
* `shares_leave_the_next_table`: the table of the next epoch is a sum of bonds, and those of stakers behind a convicted seat are in it, where nobody can sign with them. `SHARE` takes them, and then the next
  epoch asks for as much as this one does now. `tooth_without_shares_the_next_epoch_stops`: without it the seats that were a quorum are none when the epoch ends.

The watchtower is `solana-squared-node` `core/observer.rs`, with `anchor.rs` (`SeenAnchorSeals`), and `l1.rs` sends the two instructions. What it is not shown it does not find.

A seal does not say in which epoch it was made. `SLASH` takes the epoch whose stakers are to share from whoever sends it, any of the last four in which the voter had weight; the client names the one in
which the log has the entry. That another names no other is not proved here, and the program does not ask for it.
-/

namespace PanZk.Zkvm.DoubleSealWatchtower

open PanZk.Zkvm.NodeLog PanZk.Zkvm.NodeLogSigns PanZk.Zkvm.Samasika.Finality

set_option autoImplicit false

/-! ## The message, and what convicts -/

/-- `SSQRTFY1`. -/
def tag : Bytes := [0x53, 0x53, 0x51, 0x52, 0x54, 0x46, 0x59, 0x31]

/-- What a seat signs of entry `n` of the vault `V` (`AnchorSeal::to_bytes`). -/
def sealed (V : B32) (n : UInt64) (i r : B32) : Bytes := tag ++ (V.1 ++ (le 8 n.toNat ++ (i.1 ++ r.1)))

/-- **What `SLASH` asks** of two messages and their signatures; `ok` is the signature scheme under the voter's key. -/
structure Convicts {σ : Type} (V : B32) (ok : Bytes → σ → Bool) (a b : Bytes) (g h : σ) : Prop where
  long : a.length = 112 ∧ b.length = 112
  tags : a.take 8 = tag ∧ b.take 8 = tag
  vault : (a.drop 8).take 32 = V.1
  same : a.take 48 = b.take 48
  differ : a.drop 48 ≠ b.drop 48
  first : ok a g = true
  second : ok b h = true

theorem val_lt : ∀ t : Bytes, val t < 256 ^ t.length
  | [] => by simp [val]
  | x :: t => by
    have := val_lt t
    have := x.toNat_lt
    simp only [val, List.length_cons, Nat.pow_succ]; omega

/-- The number in a message. -/
def number (a : Bytes) : UInt64 := .ofNat (val ((a.take 48).drop 40))

/-- Every message that the program goes by is a seal of some entry. -/
theorem is_sealed {V : B32} {a : Bytes} (long : a.length = 112) (t : a.take 8 = tag) (v : (a.drop 8).take 32 = V.1) :
    ∃ i r : B32, a = sealed V (number a) i r := by
  have hi : ((a.drop 48).take 32).length = 32 := by simp only [List.length_take, List.length_drop]; omega
  have hr : (a.drop 80).length = 32 := by simp only [List.length_drop]; omega
  refine ⟨⟨_, hi⟩, ⟨_, hr⟩, ?_⟩
  have ln : ((a.take 48).drop 40).length = 8 := by simp only [List.length_take, List.length_drop]; omega
  have lt := val_lt ((a.take 48).drop 40)
  rw [ln] at lt
  have num : le 8 (number a).toNat = (a.drop 40).take 8 := by
    have back := le_val ((a.take 48).drop 40)
    rw [ln] at back
    rw [number, UInt64.toNat_ofNat_of_lt' (by simpa using lt), back, List.drop_take]
  have cut : ∀ x y : Nat, a.drop x = (a.drop x).take y ++ a.drop (x + y) := fun x y => by
    rw [← List.drop_drop]; exact (List.take_append_drop y _).symm
  unfold sealed
  rw [num, ← v, ← t]
  show a = a.take 8 ++ ((a.drop 8).take 32 ++ ((a.drop 40).take 8 ++ ((a.drop 48).take 32 ++ a.drop 80)))
  rw [← cut 48 32, ← cut 40 8, ← cut 8 32, List.take_append_drop]

theorem sealed_length (V : B32) (n : UInt64) (i r : B32) : (sealed V n i r).length = 112 := by
  simp [sealed, tag, V.2, i.2, r.2]

/-- The first 48 bytes are the vault's and the number's, and the rest are the roots. -/
theorem sealed_parts (V : B32) (n : UInt64) (i r : B32) :
    (sealed V n i r).take 48 = tag ++ (V.1 ++ le 8 n.toNat) ∧ (sealed V n i r).drop 48 = i.1 ++ r.1 := by
  have e : sealed V n i r = (tag ++ (V.1 ++ le 8 n.toNat)) ++ (i.1 ++ r.1) := by simp [sealed, List.append_assoc]
  have l : (tag ++ (V.1 ++ le 8 n.toNat)).length = 48 := by simp [tag, V.2]
  exact ⟨by rw [e]; exact List.take_left' l, by rw [e]; exact List.drop_left' l⟩

/-- Two seals of one entry with other roots convict whoever signed both. -/
theorem two_seals_convict {σ : Type} {V : B32} {ok : Bytes → σ → Bool} {n : UInt64} {i r i' r' : B32} {g h : σ} (other : ¬(i = i' ∧ r = r'))
    (hg : ok (sealed V n i r) g = true) (hh : ok (sealed V n i' r') h = true) : Convicts V ok (sealed V n i r) (sealed V n i' r') g h where
  long := ⟨sealed_length .., sealed_length ..⟩
  tags := ⟨List.take_left' rfl, List.take_left' rfl⟩
  vault := by
    have : (sealed V n i r).drop 8 = V.1 ++ (le 8 n.toNat ++ (i.1 ++ r.1)) := List.drop_left' rfl
    rw [this]; exact List.take_left' V.2
  same := by rw [(sealed_parts ..).1, (sealed_parts ..).1]
  differ := fun e => by
    rw [(sealed_parts ..).2, (sealed_parts ..).2] at e
    obtain ⟨x, y⟩ := List.append_inj e (by rw [i.2, i'.2])
    exact other ⟨Subtype.ext x, Subtype.ext y⟩
  first := hg
  second := hh

/-! ## Whoever goes by its log -/

/-- Every seal for the vault that verifies under the seat's key was given out by the seat. -/
def Unforged {σ : Type} (V : B32) (ok : Bytes → σ → Bool) (out : List Said) : Prop :=
  ∀ n i r g, ok (sealed V n i r) g = true → ∃ w, Said.seal n i r w ∈ out

/-- **A conviction is a fault or a forgery.** Of a node that began with an empty log and only took steps of `NodeLogSigns.Step`, whatever cuts there were, evidence that convicts it has a signature of a seal that
never left it. -/
theorem a_conviction_is_a_fault_or_a_forgery {σ : Type} {V : B32} {ok : Bytes → σ → Bool} {C : Sum} {out : List Said} {d : Bytes} (life : Life C code kind [] out d)
    {a b : Bytes} {g h : σ} (c : Convicts V ok a b g h) : ∃ n i r s, ok (sealed V n i r) s = true ∧ ∀ w, Said.seal n i r w ∉ out := by
  have vb : (b.drop 8).take 32 = V.1 := by
    have e : ∀ x : Bytes, (x.drop 8).take 32 = ((x.take 48).drop 8).take 32 := fun x => by rw [List.drop_take, List.take_take]; rfl
    rw [e, ← c.same, ← e]; exact c.vault
  obtain ⟨i, r, ea⟩ := is_sealed c.long.1 c.tags.1 c.vault
  obtain ⟨i', r', eb⟩ := is_sealed c.long.2 c.tags.2 vb
  have nn : number b = number a := by rw [number, number, c.same]
  rw [nn] at eb
  by_cases ha : ∃ w, Said.seal (number a) i r w ∈ out
  · by_cases hb : ∃ w, Said.seal (number a) i' r' w ∈ out
    · obtain ⟨w, hw⟩ := ha
      obtain ⟨w', hw'⟩ := hb
      obtain ⟨rfl, rfl, -⟩ := one_anchor_a_number life hw hw'
      exact absurd (congrArg (List.drop 48) (ea.trans eb.symm)) c.differ
    · exact ⟨_, i', r', h, eb ▸ c.second, fun w hw => hb ⟨w, hw⟩⟩
  · exact ⟨_, i, r, g, ea ▸ c.first, fun w hw => ha ⟨w, hw⟩⟩

/-- A seat on the rules: all it ever gave out is of one life of its log, and nobody signs for it. -/
def Ruled {σ : Type} (V : B32) (ok : Bytes → σ → Bool) : Prop :=
  ∃ (C : Sum) (out : List Said) (d : Bytes), Life C code kind [] out d ∧ Unforged V ok out

/-- **Nobody on the rules is ever convicted**, whoever shows what. -/
theorem honest_signsonce_never_convicted {σ : Type} {V : B32} {ok : Bytes → σ → Bool} (honest : Ruled V ok) (a b : Bytes) (g h : σ) : ¬Convicts V ok a b g h := fun c => by
  obtain ⟨C, out, d, life, u⟩ := honest
  obtain ⟨n, i, r, s, good, never⟩ := a_conviction_is_a_fault_or_a_forgery life c
  obtain ⟨w, hw⟩ := u n i r s good
  exact never w hw

/-! ## Certificates -/

section Certificates

variable {ι σ : Type}

/-- What is left of a table without the voters that `c` marks: `leftThen` of the program. -/
def left (T : Table ι) (c : ι → Bool) : Nat := T.total - T.signed c

/-- **What `ANCHOR` takes** of the vault `V` while `c` are convicted: seals of one entry whose signers have more than two thirds of what is left. One that is convicted counts for nothing. -/
structure Cert (T : Table ι) (ok : ι → Bytes → σ → Bool) (V : B32) (c : ι → Bool) where
  at_ : UInt64
  inputs : B32
  da : B32
  signers : ι → Bool
  sig : ι → σ
  clean : ∀ j ∈ T.voters, signers j = true → c j = false
  good : ∀ j ∈ T.voters, signers j = true → ok j (sealed V at_ inputs da) (sig j) = true
  quorum : T.QuorumWithout c signers

variable {T : Table ι} {ok : ι → Bytes → σ → Bool} {V : B32} {c c' : ι → Bool}

/-- The message of a certificate. -/
def Cert.message (A : Cert T ok V c) : Bytes := sealed V A.at_ A.inputs A.da

/-- Whoever signed two certificates of other roots at one number is convicted by them. -/
theorem both_convict {A : Cert T ok V c} {B : Cert T ok V c'} (same : A.at_ = B.at_) (other : ¬(A.inputs = B.inputs ∧ A.da = B.da)) {j : ι} (hj : j ∈ T.voters)
    (ha : A.signers j = true) (hb : B.signers j = true) : Convicts V (ok j) A.message B.message (A.sig j) (B.sig j) := by
  have b := B.good j hj hb
  unfold Cert.message
  rw [← same] at b ⊢
  exact two_seals_convict other (A.good j hj ha) b

/-- **Two certificates that contradict cost more than a third of what is left.** -/
theorem conflicting_quorums_yield_one_third_slashable_stake (A B : Cert T ok V c) (same : A.at_ = B.at_) (other : ¬(A.inputs = B.inputs ∧ A.da = B.da)) :
    left T c < 3 * T.signed (fun j => A.signers j && B.signers j) ∧
      ∀ j ∈ T.voters, (A.signers j && B.signers j) = true → c j = false ∧ Convicts V (ok j) A.message B.message (A.sig j) (B.sig j) := by
  refine ⟨?_, fun j hj h => ?_⟩
  · have h₁ := weight_and_or T.stake T.voters A.signers B.signers
    have h₂ := weight_disjoint T.stake T.voters (a := fun j => A.signers j || B.signers j) (b := c) fun j hj h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact A.clean j hj h
      · exact B.clean j hj h
    have h₃ := Nat.le_trans (weight_le_all T.stake T.voters fun j => (A.signers j || B.signers j) || c j) T.total_ge
    have qa := A.quorum
    have qb := B.quorum
    unfold left Table.QuorumWithout Table.signed at *
    omega
  · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨A.clean j hj ha, both_convict same other hj ha hb⟩

/-- The same where more are convicted when the second is made: those convicted by then and those whom the two convict had more than a third of the whole table. -/
theorem conflicting_quorums_across_a_conviction (A : Cert T ok V c) (B : Cert T ok V c') (grow : ∀ j ∈ T.voters, c j = true → c' j = true) (same : A.at_ = B.at_)
    (other : ¬(A.inputs = B.inputs ∧ A.da = B.da)) :
    T.total < 3 * T.signed (fun j => c' j || (A.signers j && B.signers j)) ∧
      ∀ j ∈ T.voters, (A.signers j && B.signers j) = true → Convicts V (ok j) A.message B.message (A.sig j) (B.sig j) :=
  ⟨T.quorums_share_without grow A.clean B.clean A.quorum B.quorum, fun _ hj h =>
    both_convict same other hj (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2⟩

/-- With no more than a third of what is left off the rules, two certificates of one number have the same roots. -/
theorem one_anchor_for_all {off : ι → Bool} (ruled : ∀ j ∈ T.voters, off j = false → Ruled V (ok j)) (few : 3 * T.signed (fun j => off j && !c j) ≤ left T c)
    (A B : Cert T ok V c) (same : A.at_ = B.at_) : A.inputs = B.inputs ∧ A.da = B.da := by
  refine Decidable.byContradiction fun other => ?_
  obtain ⟨third, all⟩ := conflicting_quorums_yield_one_third_slashable_stake A B same other
  have := weight_mono T.stake (l := T.voters) (a := fun j => A.signers j && B.signers j) (b := fun j => off j && !c j) fun j hj h => by
    obtain ⟨free, guilty⟩ := all j hj h
    cases o : off j with
    | true => simp [free]
    | false => exact absurd guilty (honest_signsonce_never_convicted (ruled j hj o) _ _ _ _)
  unfold Table.signed at *
  omega

/-! ## After a conviction -/

/-- **`SLASH` takes the voters' weight out of what is left**, of the table that the running epoch goes by. -/
theorem conviction_leaves (T : Table ι) (c g : ι → Bool) : left T (fun j => c j || g j) + T.signed (fun j => g j && !c j) = left T c := by
  have split : T.signed (fun j => c j || g j) = T.signed c + T.signed (fun j => g j && !c j) := by
    unfold Table.signed
    rw [← weight_disjoint T.stake T.voters (a := c) (b := fun j => g j && !c j) fun j _ h => by simp [h]]
    exact weight_congr _ fun j _ => by cases c j <;> cases g j <;> rfl
  have := Nat.le_trans (weight_le_all T.stake T.voters fun j => c j || g j) T.total_ge
  unfold left Table.signed at *
  omega

/-- **The others go on at once.** When `g` are convicted beside `c`, and those off the rules who are not convicted have less than a third of what is left then, the seats on the rules are a quorum of the table that
the epoch began with, and any two certificates by it of one number have the same roots. `whole`: all stake of the table is the voters'. -/
theorem post_conviction_quorum_liveness_and_safety {off g : ι → Bool} (whole : T.total = T.signed fun _ => true) (ruled : ∀ j ∈ T.voters, off j = false → Ruled V (ok j))
    (few : 3 * T.signed (fun j => off j && !(c j || g j)) < left T fun j => c j || g j) :
    left T (fun j => c j || g j) + T.signed (fun j => g j && !c j) = left T c ∧
    T.QuorumWithout (fun j => c j || g j) (fun j => !off j && !(c j || g j)) ∧
    ∀ A B : Cert T ok V (fun j => c j || g j), A.at_ = B.at_ → A.inputs = B.inputs ∧ A.da = B.da := by
  refine ⟨conviction_leaves T c g, ?_, fun A B => one_anchor_for_all ruled (Nat.le_of_lt few) A B⟩
  have h₁ := weight_disjoint T.stake T.voters (a := fun j => !off j && !(c j || g j)) (b := fun j => off j && !(c j || g j)) fun j _ h => by
    cases o : off j <;> simp_all
  have h₂ := weight_disjoint T.stake T.voters (a := fun j => (!off j && !(c j || g j)) || (off j && !(c j || g j))) (b := fun j => c j || g j) fun j _ h => by
    cases o : off j <;> simp_all
  have h₃ := weight_congr T.stake (l := T.voters) (a := fun j => ((!off j && !(c j || g j)) || (off j && !(c j || g j))) || (c j || g j)) (b := fun _ => true) fun j _ => by
    cases off j <;> cases c j <;> cases g j <;> rfl
  unfold left Table.QuorumWithout Table.signed at *
  omega

end Certificates

/-! ## The stake behind a convicted seat -/

section Shares

variable {κ ι : Type} [DecidableEq ι]

/-- What the bonds are when each staker behind one that `g` marks has paid (`SHARE`, and `SLASH` for the seat's own, behind itself). -/
def shared (g : ι → Bool) (to : κ → ι) (bond : κ → Nat) (k : κ) : Nat := if g (to k) = true then 0 else bond k

omit [DecidableEq ι] in
theorem weight_shared (g : ι → Bool) (to : κ → ι) (bond : κ → Nat) (l : List κ) :
    weight (shared g to bond) l (fun _ => true) + weight bond l (fun k => g (to k)) = weight bond l fun _ => true := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [weight_cons, shared]
    cases g (to k) <;> simp <;> omega

/-- **The next epoch asks for as much as is left now.** Its table's total is the sum of the bonds (`vStaked`); once those behind `g` have paid, that is what is left of the table in which `g` were convicted. -/
theorem shares_leave_the_next_table (bond : κ → Nat) (l : List κ) (to : κ → ι) (holders : List ι) (nd : holders.Nodup) (all : ∀ k ∈ l, to k ∈ holders) (g : ι → Bool) :
    weight (shared g to bond) l (fun _ => true) = left (seatTable bond l to holders nd) g := by
  have h := weight_shared g to bond l
  have b := weight_behind bond l to g holders nd
  have e := weight_congr bond (l := l) (a := fun k => g (to k) && decide (to k ∈ holders)) (b := fun k => g (to k)) fun k hk => by simp [all k hk]
  show _ = weight bond l (fun _ => true) - weight (behind bond l to) holders g
  omega

end Shares

/-- Seven seats, and an eighth staker behind the first. -/
def bonds : Fin 8 → Nat := fun k => [210, 140, 310, 120, 90, 70, 60, 200].getD k 0
def standsBehind : Fin 8 → Fin 7 := fun k => if h : k.1 < 7 then ⟨k.1, h⟩ else 0
def seven : Table (Fin 7) := seatTable bonds (List.finRange 8) standsBehind (List.finRange 7) (List.nodup_finRange 7)

/-- **Two seats with more than a third sign twice.** The five others are no quorum, and are one as soon as the two are convicted. -/
example : ¬seven.QuorumWithout (fun _ => false) (fun j => decide (2 ≤ j.1)) ∧ seven.QuorumWithout (fun j => decide (j.1 < 2)) (fun j => decide (2 ≤ j.1)) := by decide

/-- **Without `SHARE` the network stops when the epoch ends.** The first seat is convicted and its own bond taken, and the staker behind it has not paid: the seats that are a quorum of what is left now are none of the
sum of the bonds, of which 200 are nobody's to sign with; and they are again when it has paid. Here the seats at 2, 3, 4 and 5 sign, with 590 of 790. -/
theorem tooth_without_shares_the_next_epoch_stops :
    let up : Fin 7 → Bool := fun j => decide (2 ≤ j.1 ∧ j.1 < 6)
    let g : Fin 7 → Bool := fun j => decide (j.1 = 0)
    let unpaid : Fin 8 → Nat := fun k => if k.1 = 0 then 0 else bonds k
    seven.QuorumWithout g up ∧ ¬2 * weight unpaid (List.finRange 8) (fun _ => true) < 3 * seven.signed up ∧
      2 * weight (shared g standsBehind bonds) (List.finRange 8) (fun _ => true) < 3 * seven.signed up := by decide

#assert_std_axioms a_conviction_is_a_fault_or_a_forgery honest_signsonce_never_convicted conflicting_quorums_yield_one_third_slashable_stake conflicting_quorums_across_a_conviction
  one_anchor_for_all conviction_leaves post_conviction_quorum_liveness_and_safety shares_leave_the_next_table tooth_without_shares_the_next_epoch_stops

end PanZk.Zkvm.DoubleSealWatchtower
