-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.RecordsKept

/-!
# A batch's record, when one of its exits is claimed

`CLAIM` and `LAND` take an exit of a batch: the batch's record says that it is claimed, or, with nothing left in it, is closed. What is to be said of any other of the vault's addresses stays. `batch_there` is what the
books say of the record that such an instruction finds, and `batch_claimed` what they say after it.

`RESOLVE` rewrites the records of entries, and of each no word that the books read.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

/-- It is as much this program's as it was, and has the lamports that it had, or it is nobody's. -/
def batchKept (r : Nat) (o : Trail) : Bool := headKept r o && lenKept r o && lamKept r o || gone_ r o
/-- The vault's words that a port does not have are as they were, but for what was claimed. -/
def sitsPaid (r : Nat) (o : Trail) : Bool := keeps o.at_.sym r [vSeq, vResolved, vKeys]

section
variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g g' : GuestMem} {c D l v : Nat} {A L : Nat → Nat} {who : Nat → Nat} {ε : Env} {U : List Nat} {P P' : Port} {Bs : List (List Exit)} {V : Dg}

theorem Seat.paid {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) {r a : Nat} (hr : r ∈ U) (hb : ε.base r = a) (s : sitsPaid r o = true) (cl : Paid P' g' a) (d : P'.v.deposits = P.v.deposits)
    (e : P'.v.exits = P.v.exits) {more : Nat} (h : Seat more P Bs g a) : Seat more P' Bs g' a := by
  have go : ∀ {o' : Nat}, o' ∈ [vSeq, vResolved, vKeys] → ∀ {x}, dw g a o' = some x → dw g' a o' = some x := fun m x hx => by
    have := kept_word H hr s m (x := _) (by rw [hb, e0]; exact hx)
    rwa [hb] at this
  obtain ⟨x, x1, x2⟩ := h.seq
  obtain ⟨y, y1, y2⟩ := h.resolved
  obtain ⟨w, w1, w2⟩ := h.keys
  exact ⟨⟨x, go (by simp) x1, x2⟩, ⟨y, go (by simp) y1, by rw [d]; exact y2⟩, cl, by rw [e]; exact h.exits, ⟨w, go (by simp) w1, w2⟩⟩

/-- **A record of this program at the address of a batch's number is that batch's.** -/
theorem batch_there (W : Whole g D l) (B : Began g0 g c A L D l) {j : Nat} (hj : j < c) {V k : Dg} (r : Rec S K Q (progOf g D l) V P Bs k ⟨g, A j⟩) {seq : UInt64}
    (ours : ∀ i, i < 4 → ∀ x, wd g (A j + (aOwner + 8 * i)) = some x → ∀ y, wd g (D + l + 8 * i) = some y → x = y) (place : Derived S (progOf g D l) [tagB "SSQBATCH", dgB V, leB 8 seq] k) :
    At S (progOf g D l) V .batch seq.toNat k ∧ (Acc.mk g (A j)).own (progOf g D l) ∧ (Acc.mk g (A j)).w 0 = some (Kit.word "SSQBATCH") ∧ (Acc.mk g (A j)).len = batchLen ∧
      Bs[seq.toNat]? = some (Bs[seq.toNat]?.getD []) ∧ IsBatch K P g (A j) V seq (before Bs seq.toNat) (Bs[seq.toNat]?.getD []) := by
  have own := (own_iff W B hj).2 ours
  have a : At S (progOf g D l) V .batch seq.toNat k := ⟨by have := seq.toNat_lt; simpa [Kind.bound, Kind.bytes] using this, by
    show Derived S _ [tagB "SSQBATCH", _, leB 8 (.ofNat seq.toNat)] _
    rw [UInt64.ofNat_toNat]; exact place⟩
  obtain ⟨tag, len, es, at_, b⟩ := r.says a own
  rw [UInt64.ofNat_toNat] at b
  rw [at_]
  exact ⟨a, own, tag, len, rfl, b⟩

/-- An account whose owner was not written, and that nobody has afterwards, was not this program's. -/
theorem owner_gone {I : Dg} {a : Nat} (same : ∀ j, j < 4 → wd g' (a + (aOwner + 8 * j)) = wd g (a + (aOwner + 8 * j))) (z : (Acc.mk g' a).nobodys) (nz : I ≠ Dg.zero) : ¬ (Acc.mk g a).own I :=
  Acc.nobodys.not_own (x := ⟨g, a⟩) (fun j hj => (same j hj).symm.trans (z j hj)) nz

/-- **What the books say of it after an exit of it is claimed**, and what was done to it. -/
theorem batch_claimed (W : Whole g D l) (B : Began g0 g c A L D l) (ad : Addresses S (progOf g D l) V) (nz : progOf g D l ≠ Dg.zero) {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) {j : Nat}
    (p : Place ε U g A D l c j) (kept : batchKept (j + 1) o = true) {k : Dg} {seq : UInt64} {es : List Exit} (a : At S (progOf g D l) V .batch seq.toNat k) (own : (Acc.mk g (A j)).own (progOf g D l))
    (tag : (Acc.mk g (A j)).w 0 = some (Kit.word "SSQBATCH")) (len : (Acc.mk g (A j)).len = batchLen) (at_ : Bs[seq.toNat]? = some es)
    (after : IsBatch K P' g' (A j) V seq (before Bs seq.toNat) es ∨ (Acc.mk g' (A j)).nobodys) (none_ : (Acc.mk g' (A j)).nobodys → still (Life.flows es) (before Bs seq.toNat) P'.v.claimed = 0) :
    Rec S K Q (progOf g D l) V P' Bs k ⟨g', A j⟩ ∧ Did S Tx (progOf g D l) V k ⟨g, A j⟩ ⟨g', A j⟩ := by
  have ne := fun u h => names_apart .batch u h
  have told : Kit.word "SSQBATCH" = Settle.checkTag → Tx ⟨g, A j⟩ → (Acc.mk g' (A j)).own (progOf g D l) → Tx ⟨g', A j⟩ := fun e => absurd e (ne _ (by simp [otherNames]))
  have shut : (Acc.mk g' (A j)).nobodys → _ := fun z => (⟨⟨fun _ q => absurd q (z.not_own nz), fun {t m} a' _ => ⟨z, by obtain ⟨rfl, rfl⟩ := ad.two a a'; exact fun fs hf => by cases at_.symm.trans hf; exact none_ z⟩⟩,
    .kept _ own tag (.kind a) told (.inl ⟨ne _ (by simp [otherNames]), z⟩)⟩ : Rec S K Q (progOf g D l) V P' Bs k ⟨g', A j⟩ ∧ Did S Tx (progOf g D l) V k ⟨g, A j⟩ ⟨g', A j⟩)
  rcases after with b | z
  · rcases Bool.or_eq_true_iff.1 kept with h | h
    · rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨own', tag'⟩ := headKept_ok W B H p h.1.1 own tag
      have len' := (lenKept_ok W B H p h.1.2).trans len
      refine ⟨⟨fun {t m} a' _ => ?_, fun _ no => absurd own' no⟩, .kept _ own tag (.kind a) told (.inr ⟨own', tag', fun e => absurd e (ne _ (by simp [otherNames])), fun _ _ => lamKept_ok W B H p h.2⟩)⟩
      obtain ⟨rfl, rfl⟩ := ad.two a a'
      exact ⟨tag', len', es, at_, by rw [UInt64.ofNat_toNat]; exact b⟩
    · exact shut (gone_ok W B H e0 eb p.lt p.there h)
  · exact shut z

/-- Of four accounts none is another, but that the last may be the third. -/
theorem same_four (q : SameOf [0, 1, 2, 3] A who) (h : who 0 = 0 ∧ who 1 = 1 ∧ who 2 = 2 ∧ (who 3 = 3 ∨ who 3 = 2)) : ∃ w, (w = id ∨ w = payerToo) ∧ Same 4 A w := by
  obtain ⟨w0, w1, w2, w3⟩ := h
  have ap := fun i hi j hj a b n => q.apart i hi j hj a b n
  rcases w3 with w3 | w3
  · refine ⟨id, .inl rfl, ⟨fun i _ => ⟨Nat.le_refl _, rfl, rfl⟩, fun i j hi hj _ _ n => ?_⟩⟩
    have w : ∀ i, i < 4 → i ∈ [0, 1, 2, 3] ∧ who i = i := fun i hi => by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp [*]
    exact ap i (w i hi).1 j (w j hj).1 (w i hi).2 (w j hj).2 n
  · have a3 : A 3 = A 2 := by have := (q.first 3 (by decide)).2.2; rwa [w3] at this
    refine ⟨payerToo, .inr rfl, ⟨fun i hi => ?_, fun i j hi hj ei ej n => ?_⟩⟩
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact ⟨by decide, by decide, rfl⟩
      · exact ⟨by decide, by decide, rfl⟩
      · exact ⟨by decide, by decide, rfl⟩
      · exact ⟨by decide, by decide, a3⟩
    · have w : ∀ i, i < 4 → payerToo i = i → i ∈ [0, 1, 2, 3] ∧ who i = i := fun i hi e => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        · exact ⟨by decide, w0⟩
        · exact ⟨by decide, w1⟩
        · exact ⟨by decide, w2⟩
        · exact absurd e (by decide)
      exact ap i (w i hi ei).1 j (w j hj ej).1 (w i hi ei).2 (w j hj ej).2 n

/-! ## An exit is claimed -/

/-- One level of a path after another: on which side the other node is, is not followed. -/
def rootJ : List Join := exitRootF.branches.map fun s => { stm := s, outs := [heapAt slices 192] }
def claimJ : List Join := { stm := .unless rootTest settlerPart, outs := [heapAt cKeyAt 32, heapAt xTo 8, heapAt names 32, heapAt slices 192, heapAt xNode 32] } :: rootJ

def claimSays (who : Nat → Nat) (o : Trail) : Bool := tidy (who 0 + 1) [0, 1, 2, 3] who (fun r o => r == 2 && batchKept r o) o && sitsPaid (who 0 + 1) o && batchKept 2 o &&
  decide (who 0 = 0 ∧ who 1 = 1 ∧ who 2 = 2 ∧ (who 3 = 3 ∨ who 3 = 2))
theorem claim_runs : sweepsOf [0, 1, 2, 3] (fun _ => claimJ) Life.claim 4000 claimSays = true := by decide +kernel

variable {H : Comp} {N : Native Unit} {vault : Dg}

theorem claim_kept (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K) : Kept H N vault S Tx K Q 0 Life.claim := by
  intro g0 g g' c D l n A L B r st nz _ P Bs rent more slot now _ _ since mine _ hV seat right
  have lt : ∀ i ∈ [0, 1, 2, 3], i < c := by rw [count_is (N := 4) (by decide +kernel) B r]; decide
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H', -, evs⟩ := sweepsOf_ok T Y B (by decide) lt claim_runs r
  simp only [claimSays, Bool.and_eq_true, decide_eq_true_eq] at says
  obtain ⟨⟨⟨t, si⟩, bk⟩, sh⟩ := says
  obtain ⟨w, hw, q4⟩ := same_four q sh
  obtain ⟨w0, w1, -, -⟩ := sh
  have c1 := lt 1 (by decide)
  have p0 := placeIn (who := who) (Ks := [0, 1, 2, 3]) B e0 eb (lt 0 (by decide)) (by decide) w0
  have p1 := placeIn (who := who) (Ks := [0, 1, 2, 3]) B e0 eb c1 (by decide) w1
  let seq := wAt g (.ofNat (D + cSeq))
  obtain ⟨-, i, to, ⟨-, ours, place, is⟩, whom, z⟩ := claim_acts (H := H) (Q := Q) (N := N) (vault := vault) (now := now) (first := before Bs seq.toNat) (es := Bs[seq.toNat]?.getD []) T hK B r hw q4 hV seat.claimed
    (by have := reached_kept (port_reached since); exact this) fun ours place => (batch_there st.whole B c1 (right 1 c1) ours place).2.2.2.2.2
  obtain ⟨a, own, tag, len, at_, -⟩ := batch_there st.whole B c1 (right 1 c1) ours place
  rcases z with bad | ⟨m, -, ⟨hi, -⟩, acts, held, paid, rec, same, -⟩
  · exact .inl ⟨_, to, at_, whom.imp (fun e => ⟨2, lt 2 (by decide), e.1⟩) (·.1), by rw [is] at bad; exact bad⟩
  obtain ⟨new, did⟩ := batch_claimed (Tx := Tx) (Q := Q) st.whole B st.addresses nz H' e0 eb p1 bk a own tag len at_ (rec.imp And.left fun z => z.1.owner) (fun z => rec.elim (fun r => absurd own (owner_gone r.2 z nz)) (·.2))
  have isr : ∀ {j : Nat} {o : Trail}, (j + 1 == 2 && batchKept (j + 1) o) = true → j = 1 := fun s => by rw [Bool.and_eq_true] at s; have := eq_of_beq s.1; omega
  refine .inr ⟨_, Bs, _, .inr (acts.wait more), mine, held, Seat.paid (P := P) H' e0 p0.there p0.base (by rw [w0] at si; exact si) paid rfl rfl seat, same,
    right_after B st lt q H' e0 eb ex evs t right (fun j hj wj s => ?_) fun k hk ne x r => r.claimed_ at_ hi fun a' => ne 1 (by decide) w1 (by simp [bk]) (st.keys _ _ hk c1 (st.addresses.one a' a)),
    fun k x ne r => r.claimed_ at_ hi fun a' => ne 1 c1 (st.addresses.one a' a), foot_after B st.whole lt q H' e0 eb ex evs (by decide) t fun j hj wj s => ?_⟩
  · obtain rfl := isr s; exact new
  · obtain rfl := isr s; exact did

/-! ## An account lands -/

def landingJ (who : Nat → Nat) : List Join := landJ' who ++ rootJ

/-- In one shape of the accounts: a state that it comes to cannot be, or has the vault and the record as they should be. -/
def landSays (who : Nat → Nat) (o : Trail) : Bool := absurd_ o.at_.sym || (noneOf o.at_.sym || (tidy (who 1 + 1) Ks who (fun r o => r == 3 && batchKept r o) o && sitsPaid 2 o && batchKept 3 o))
def landKeeps (who : Nat → Nat) : Bool := match sweep (regionsOf Ks who) (landingJ who) 4000 ⟨⟨begins Ks who, [], landText⟩, []⟩ with
  | some outs => outs.all (landSays who) | none => false
theorem land_keeps_1 : landKeeps (whoAt Ks [0, 1, 2, 3, 4, 5]) = true := by decide +kernel
theorem land_keeps_2 : landKeeps (whoAt Ks [0, 1, 2, 3, 0, 5]) = true := by decide +kernel
theorem land_keeps_3 : landKeeps (whoAt Ks [0, 1, 2, 3, 3, 5]) = true := by decide +kernel
theorem land_keeps_4 : landKeeps (whoAt Ks [0, 1, 2, 0, 4, 5]) = true := by decide +kernel
theorem land_keeps_5 : landKeeps (whoAt Ks [0, 1, 2, 0, 0, 5]) = true := by decide +kernel

theorem land_kept (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K) : Kept H N vault S Tx K Q 1 Crossing.land := by
  intro g0 g g' c D l n A L B r st nz _ P Bs rent more slot now _ _ since mine _ hV seat right
  have c6 := land_count T B r
  have lt : ∀ i ∈ Ks, i < c := fun i hi => Nat.lt_of_lt_of_le ((by decide : ∀ i ∈ Ks, i < 6) i hi) c6
  obtain ⟨w, hw, q⟩ := land_shaped T Y B r c6
  have e := in_five (f := landKeeps) land_keeps_1 land_keeps_2 land_keeps_3 land_keeps_4 land_keeps_5 w hw
  have sh := shape_five w hw
  unfold landKeeps at e
  generalize whoAt Ks w = who at q e sh
  split at e
  case h_2 => cases e
  rename_i outs hs
  obtain ⟨o, ho, ε, eb, ex, e0, H', -, evs⟩ := sweepOf_ran T Y B lt q hs (land_ran r)
  have says := List.all_eq_true.mp e o ho
  unfold landSays at says
  rw [not_absurd H', not_noneOf H', Bool.false_or, Bool.false_or] at says
  simp only [Bool.and_eq_true] at says
  simp only [landShape, decide_eq_true_eq] at sh
  obtain ⟨-, w1, w2, -⟩ := sh
  obtain ⟨⟨t, si⟩, bk⟩ := says
  have c2 := lt 2 (by decide)
  have p1 := placeIn (who := who) (Ks := Ks) B e0 eb (lt 1 (by decide)) (by decide) w1
  have p2 := placeIn (who := who) (Ks := Ks) B e0 eb c2 (by decide) w2
  let seq := wAt g (.ofNat (D + cSeq))
  obtain ⟨i, to, ⟨ours, place, is⟩, whom, z⟩ := land_acts (H := H) (Q := Q) (N := N) (vault := vault) (now := now) (first := before Bs seq.toNat) (es := Bs[seq.toNat]?.getD []) T Y hK B st.whole r c6 hV seat.claimed
    (by have := reached_kept (port_reached since); exact this) fun ours place => (batch_there st.whole B c2 (right 2 c2) ours place).2.2.2.2.2
  obtain ⟨a, own, tag, len, at_, -⟩ := batch_there st.whole B c2 (right 2 c2) ours place
  rcases z with bad | ⟨m, -, ⟨hi, -⟩, acts, held, paid, rec, same⟩
  · exact .inl ⟨_, to, at_, .inl (whom.elim (fun e => ⟨4, lt 4 (by decide), e⟩) fun e => ⟨5, lt 5 (by decide), e⟩), by rw [is] at bad; exact bad⟩
  obtain ⟨new, did⟩ := batch_claimed (Tx := Tx) (Q := Q) st.whole B st.addresses nz H' e0 eb p2 bk a own tag len at_ (rec.imp And.left And.left) (fun z => rec.elim (fun r => absurd own (owner_gone r.2 z nz)) (·.2))
  have isr : ∀ {j : Nat} {o : Trail}, (j + 1 == 3 && batchKept (j + 1) o) = true → j = 2 := fun s => by rw [Bool.and_eq_true] at s; have := eq_of_beq s.1; omega
  refine .inr ⟨_, Bs, _, .inr (acts.wait more), mine, held, Seat.paid (P := P) H' e0 p1.there p1.base si paid rfl rfl seat, same,
    right_after B st lt q H' e0 eb ex evs t right (fun j hj wj s => ?_) fun k hk ne x r => r.claimed_ at_ hi fun a' => ne 2 (by decide) w2 (by simp [bk]) (st.keys _ _ hk c2 (st.addresses.one a' a)),
    fun k x ne r => r.claimed_ at_ hi fun a' => ne 2 c2 (st.addresses.one a' a), foot_after B st.whole lt q H' e0 eb ex evs (by decide) t fun j hj wj s => ?_⟩
  · obtain rfl := isr s; exact new
  · obtain rfl := isr s; exact did

/-! ## Entries take their turns -/

/-- **An entry's record of which the kind, the digest and the chain were written says what it said.** -/
theorem Rec.resolved {I k : Dg} {x y : Acc} (ad : Addresses S I V) {n : Nat} (a : At S I V .entry n k) (own : x.own I) (own' : y.own I) (len : y.len = x.len)
    (same : ∀ p, p + 8 ≤ dChain ∨ dSum ≤ p ∧ p + 8 ≤ dKind ∨ p = dSlot → y.w p = x.w p) (r : Rec S K Q I V P Bs k x) : Rec S K Q I V P Bs k y := by
  obtain ⟨tag, e⟩ := r.says a own
  have e : EntryRec P x n := e
  have db : dBack = 114 := rfl
  have c1 : dSum = 106 := rfl
  have c2 : dKind = 178 := rfl
  refine ⟨fun {t m} a' _ => ?_, fun _ no => absurd own' no⟩
  obtain ⟨rfl, rfl⟩ := ad.two a a'
  obtain ⟨b, z, b1, b2, b3⟩ := e.back
  exact ⟨(same 0 (.inl (by decide))).trans tag, by rw [len]; exact e.size, (same dIndex (.inl (by decide))).trans e.index, e.here, ⟨b, z, b1, fun j hj => (same _ (.inr (.inl (by omega)))).trans (b2 j hj), by rw [same dAmount (.inl (by decide))]; exact b3⟩,
    by rw [same dSum (.inr (.inl (by decide)))]; exact e.sum, by rw [same dSlot (.inr (.inr rfl))]; exact e.slot, e.fresh⟩

open SealedQueue in
theorem resolve_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 0 SealedQueue.resolve := by
  intro g0 g g' c D l n A L B r st nz _ P Bs rent more slot now _ _ _ mine _ hV seat right
  obtain ⟨t, ht, K', ⟨ours0, tag0⟩, cnt, held, same⟩ := resolve_turns T Y B r
  have W := st.whole
  have w := B.walked
  have few := w.few; have high := w.high; have low := w.low
  have c0 : 0 < c := by
    obtain ⟨m, h1, -⟩ := Res.bind_ok r
    obtain ⟨x, y, e1, e2, le⟩ := le_held (must_ok h1).1
    cases e1
    rw [at_val, w.count] at e2; cases e2
    rw [lit_toNat (n := 3) (by omega), lit_toNat (n := c) (by omega)] at le; omega
  have op : Open g D l := by
    obtain ⟨y, hy⟩ := W.heap; obtain ⟨z, hz⟩ := W.input
    have i0 : input = 17179869184 := rfl
    exact ⟨roomy_of B.flat (o := 32760) (by decide) hy, given_of (Keeps.refl (W := []) B.flat) (w := .b8) (p := D + l + 24) (by omega) hz⟩
  have ad : aData = 88 := rfl
  have gr : growth = 10240 := rfl
  have ci : input = 17179869184 := rfl
  have ch : heap = 12884901888 := rfl
  have c1 : dChain = 74 := rfl
  have c2 : dSum = 106 := rfl
  have c3 : dKind = 178 := rfl
  have c4 : dSlot = 218 := rfl
  have v1 : vResolved = 618 := rfl
  have v2 : vChain = 384 := rfl
  have ao : aOwner = 40 := rfl
  have al : aLen = 80 := rfl
  have am : aLamports = 72 := rfl
  -- What was written, seen from an account.
  have offs : ∀ {i p n : Nat}, i < c → p + n ≤ aData + L i + growth → (A i = A 0 → p + n ≤ 472 ∨ 504 ≤ p ∧ p + n ≤ 706 ∨ 714 ≤ p) → ((∃ j ∈ t, A j = A i) → p + n ≤ 162 ∨ 194 ≤ p ∧ p + n ≤ 266 ∨ 306 ≤ p) →
      Off ([(heap, 32768)] ++ recordsW A t ++ partsAt vaultParts (A 0)) (A i + p) n := fun {i p n} hi hp hv hr x hx => by
    have si := B.small hi
    have far : ∀ j, j < c → A j ≠ A i → A j + 10328 ≤ A i ∨ A i + aData + L i + growth ≤ A j := fun j hj ne => by
      rcases w.walk.apart i j hi hj with ⟨q, -⟩ | q | q
      · exact absurd q.symm ne
      · simp only [span] at q; omega
      · simp only [span] at q; omega
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · cases List.mem_singleton.1 hx; simp only; omega
      · obtain ⟨j, hj, hx⟩ := mem_records hx
        by_cases e : A j = A i
        · have := hr ⟨j, hj, e⟩
          rcases hx with rfl | rfl <;> simp only <;> omega
        · have := far j (ht j hj).1 e
          rcases hx with rfl | rfl <;> simp only <;> omega
    · simp only [partsAt, vaultParts, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      by_cases e : A 0 = A i
      · have := hv e.symm
        rcases hx with rfl | rfl <;> simp only <;> omega
      · have := far 0 c0 e
        rcases hx with rfl | rfl <;> simp only <;> omega
  have word : ∀ {i p : Nat}, i < c → p + 8 ≤ 10328 → (A i = A 0 → p + 8 ≤ 472 ∨ 504 ≤ p ∧ p + 8 ≤ 706 ∨ 714 ≤ p) → ((∃ j ∈ t, A j = A i) → p + 8 ≤ 162 ∨ 194 ≤ p ∧ p + 8 ≤ 266 ∨ 306 ≤ p) → wd g' (A i + p) = wd g (A i + p) :=
    fun {i p} hi hp a b => K'.wd B.flat (by have := B.small hi; omega) (offs hi (by omega) a b)
  -- Of its header all stays.
  have head : ∀ {i p : Nat}, i < c → p + 8 ≤ 162 → wd g' (A i + p) = wd g (A i + p) := fun hi hp => word hi (by omega) (fun _ => .inl (by omega)) fun _ => .inl (by omega)
  have own' : ∀ {i}, i < c → (Acc.mk g (A i)).own (progOf g D l) → (Acc.mk g' (A i)).own (progOf g D l) := fun hi ⟨y, a, b⟩ => ⟨y, fun j hj => (head hi (by omega)).trans (a j hj), b⟩
  have len' : ∀ {i}, i < c → (Acc.mk g' (A i)).len = (Acc.mk g (A i)).len := fun {i} hi => by unfold Acc.len Acc.hw; rw [show wd g' (A i + aLen) = wd g (A i + aLen) from head hi (by omega)]
  have tagged : ∀ {i} {u : UInt64}, i < c → (g.load .b8 (.ofNat (A i + (aData + 0)))).getD 0 = u → (Acc.mk g (A i)).w 0 = some u := fun {i u} hi e => by
    obtain ⟨x, hx⟩ := W.there B hi (o := aData + 0) (by decide)
    rw [show g.load .b8 _ = some x from hx] at e
    exact hx.trans (congrArg some e)
  have each : ∀ i, i < c → Rec S K Q (progOf g D l) (keyOf_ g A 0) P Bs (keyOf_ g A i) ⟨g', A i⟩ ∧ Did S Tx (progOf g D l) (keyOf_ g A 0) (keyOf_ g A i) ⟨g, A i⟩ ⟨g', A i⟩ := fun i hi => by
    by_cases v : A i = A 0
    · have own := (own_iff W B hi).2 (by rw [v]; exact ours0)
      have tag : (Acc.mk g (A i)).w 0 = some vaultTag_ := tagged hi (by rw [v]; exact tag0)
      have kv : keyOf_ g A i = keyOf_ g A 0 := by unfold keyOf_; rw [v]
      refine ⟨Rec.elsewhere (right i hi) own (by simp [otherNames, vaultTag_]) tag, .kept vaultTag_ own tag ?_ (fun e => absurd e others_apart.1) (.inr ⟨own' hi own, (head hi (by omega)).trans tag, fun _ => len' hi, unkind (by simp [otherNames, vaultTag_])⟩)⟩
      rw [kv]; exact AtName.vault_
    · by_cases tn : ∃ j ∈ t, A j = A i
      · obtain ⟨j, hj, e⟩ := tn
        have tj : Turned S g A D l i := by
          obtain ⟨a, b, c', d⟩ := (ht j hj).2
          rw [e] at a b c' d; exact ⟨a, b, c', d⟩
        have own := (own_iff W B hi).2 tj.ours
        have tag := tagged hi tj.tag
        obtain ⟨x, d⟩ := tj.place op
        have a : At S (progOf g D l) (keyOf_ g A 0) .entry x.toNat (keyOf_ g A i) := ⟨by have := x.toNat_lt; simpa [Kind.bound, Kind.bytes] using this, by
          show Derived S _ [tagB "SSQDEPST", _, leB 8 (.ofNat x.toNat)] _
          rw [UInt64.ofNat_toNat]; exact d⟩
        have ne := fun u h => names_apart .entry u h
        exact ⟨Rec.resolved st.addresses a own (own' hi own) (len' hi) (fun p hp => word (p := aData + p) hi (by omega) (fun e => absurd e v) fun _ => by omega) (right i hi),
          .kept _ own tag (.kind a) (fun e => absurd e (ne _ (by simp [otherNames]))) (.inr ⟨own' hi own, (head hi (by omega)).trans tag, fun e => absurd e (ne _ (by simp [otherNames])), fun _ _ => by
            obtain ⟨x, hx⟩ := W.there B hi (o := aLamports) (by decide)
            exact ⟨x, x, hx, (head hi (by omega)).trans hx, Nat.le_refl _⟩⟩)⟩
      · have ln := B.len_is hi
        have si := B.small hi
        have like : (Acc.mk g (A i)).Like (Acc.mk g' (A i)) := like_of K' B.flat (by rw [ln]; omega) (offs hi (by omega) (fun e => absurd e v) fun e => absurd e tn) (offs hi (by rw [ln]; omega) (fun e => absurd e v) fun e => absurd e tn)
        obtain ⟨x, hx⟩ := W.there B hi (o := aLamports) (by decide)
        exact ⟨Rec.like like (by dsimp only; omega) (by dsimp only; omega) (right i hi), .left like fun _ => ⟨x, x, hx, (head hi (by omega)).trans hx, Nat.le_refl _⟩⟩
  have vword : ∀ {o : Nat} {x : UInt64}, aData + o + 8 ≤ 472 ∨ 504 ≤ aData + o ∧ aData + o + 8 ≤ 706 ∨ 714 ≤ aData + o ∧ aData + o + 8 ≤ 10328 → dw g (A 0) o = some x → dw g' (A 0) o = some x := fun {o x} ho e =>
    (word (p := aData + o) c0 (by omega) (fun _ => by omega) fun ⟨j, hj, e⟩ => absurd e (ht j hj).2.other).trans e
  have seat' : Seat more P Bs g' (A 0) := by
    obtain ⟨x, x1, x2⟩ := seat.seq
    obtain ⟨y, y1, y2⟩ := seat.resolved
    obtain ⟨z, z1, z2⟩ := seat.claimed
    obtain ⟨u, u1, u2⟩ := seat.keys
    obtain ⟨m, m1, m2⟩ := hV.made
    obtain ⟨y', h1, h2⟩ := cnt op y m y1 m1 (by rw [m2]; exact y2)
    exact ⟨⟨x, vword (by decide) x1, x2⟩, ⟨y', h1, by rw [← m2]; exact h2⟩, ⟨z, vword (by decide) z1, z2⟩, seat.exits, ⟨u, vword (by decide) u1, u2⟩⟩
  exact .inr ⟨P, Bs, [], .inl rfl, mine, held hV, seat', same, fun i hi => (each i hi).1, fun _ _ _ r => r, fun i hi => (each i hi).2⟩

end
#assert_std_axioms claim_kept land_kept resolve_kept
end SolanaLift.Vault
