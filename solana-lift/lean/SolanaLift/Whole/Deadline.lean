-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Witness
import SolanaLift.Whole.Submission

/-!
# An entry comes back by two transactions, at a slot that its sender knew

`holds_of_life` is of one moment, and says of each transaction by itself that it is taken. Here two follow one another. When a vault was ended by the first, what the statement takes for granted holds of the world after it
(`Supposed.ended`), so the statement holds there too; and `an_entry_comes_back` draws from it what whoever sent an entry has, if no batch takes it: after the end of its window, the lease and the slots after it, one transaction ends
the vault and one more pays. The two packets must meet the runtime checks of `Packet.Ready`, including the slot budget. Their committed banks are linked by `RoundTrip`.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf PanZk.Zkvm SolanaLift.SolanaSquared SolanaLift.Vault SolanaLift.Asm Kit Life Crossing
open PanZk.Zkvm.SolanaSquared.Book (Dg Port Broken Since)
open PanZk.Zkvm.HiddenSponge (turbo)
open Dsig.Piop

set_option autoImplicit false

section
variable {E ι M : Type} [LawfulIntegralDomain E]

/-- The same deployment after one more transaction, at the slot `t`, which left the accounts `W`. -/
def Setup.next (s : Setup E ι M) (t : Nat) (ns : List Passed) (data : List UInt8) (W : World) : Setup E ι M :=
  { s with runs := ⟨s.world, W, t, s.later t, inputOf s.world s.program ns data⟩ :: s.runs, now := t, world := W }

variable [DecidableEq E] {s : Setup E ι M}

theorem Broke.next {t : Nat} {ns : List Passed} {data : List UInt8} {W : World} : Broke s → Broke (s.next t ns data W)
  | .inl b => .inl b
  | .inr (.inl ⟨r, hr, q⟩) => .inr (.inl ⟨r, List.mem_cons_of_mem _ hr, q⟩)
  | .inr (.inr (.inl ⟨c, hc, ⟨r, hr, P, P', took, moved, shown⟩, bad⟩)) =>
    .inr (.inr (.inl ⟨c, hc, ⟨r, List.mem_cons_of_mem _ hr, P, P', took, moved, shown⟩, bad⟩))
  | .inr (.inr (.inr x)) => .inr (.inr (.inr x))

/-- **What is taken for granted still is, after the vault was ended**, at any slot at which it can be. The accounts are the same but for the vault's, and that is the same port, frozen. -/
theorem Supposed.ended (a : Supposed s) (ok : ¬ Broke s) (one : s.runs.length + 1 < 2 ^ 36) (iv : IsVault (s.world s.vault) s.program) :
    ∃ P Bs rent more first, s.Books s.world P Bs rent more ∧ s.OpenedAt first ∧ (∀ i sent, P.v.inbox ≤ i → P.sent[i]? = some sent → P.v.settledAt ≤ max (sent + (P.window + more)) first) ∧ (P.v.frozen = false → P.v.reclaimed = []) ∧
      (P.v.frozen = false → P.v.wind ≠ 0 → ∀ t, s.now ≤ t → t < 2 ^ 62 → P.v.settledAt + P.v.lease + P.v.wind < t → s.Fits t (freezeSlots s.vault) freezeData →
        ∃ W, Supposed (s.next t (freezeSlots s.vault) freezeData W) ∧ IsVault (W s.vault) s.program ∧ (∀ k, k ≠ s.vault → W k = s.world k) ∧ ∃ P' Bs' rent', s.Books W P' Bs' rent' more ∧ P'.v = { P.v with frozen := true }) := by
  have st := a.stands ok
  obtain ⟨P, Bs, rent, more, slot, le, ⟨since, story⟩, early, bk⟩ := st.vaults s.vault iv
  obtain ⟨⟨first, opened, waits⟩, -⟩ := story rfl
  refine ⟨P, Bs, rent, more, first, bk, opened, fun j sent un hs => waits.untaken j sent un hs, fun live => ((PanZk.Zkvm.SolanaSquared.Book.reached_kept (PanZk.Zkvm.SolanaSquared.Book.port_reached (p := Settle.patient P more) since)).live live).1, fun live wind t on small late fits => ?_⟩
  obtain ⟨⟨vm, k, En, hm, pays⟩, heard⟩ := fits
  obtain ⟨host, Sv, -, -⟩ := a.up t on small
  obtain ⟨W, P', Bs', rent', life, -, bk', e, -, same, full, iv', lams⟩ := anyone_freezes a.emitted (a.names ok) a.life (st.weaken (J' := fun V slot P => Since turbo s.asked s.native V slot P) And.left) a.few small on host Sv iv
    (a.accounts _).1 le since early bk live wind late heard En hm pays
  refine ⟨W, ?_, iv', same, P', Bs', rent', bk', e⟩
  -- The run that ended it settled nothing: the slot of the last settlement is before it.
  have rests : ∀ Q Q', (s.next t (freezeSlots s.vault) freezeData W).Took ⟨s.world, W, t, s.later t, inputOf s.world s.program (freezeSlots s.vault) freezeData⟩ Q Q' → ¬ Moved Q.v Q'.v := fun Q Q' ⟨_, _, _, _, _, _, _, b2, act⟩ => idle (p := Settle.patient Q _) (p' := Settle.patient Q' _) act fun z => by
    have w := word_one b2.held.settled bk'.held.settled
    rw [e] at w
    have z : Q'.v.settledAt = t := z
    have w : Q'.v.settledAt = P.v.settledAt := w
    omega
  exact
    { emitted := a.emitted
      program_ := a.program_
      one := a.one
      system := a.system
      life := life
      few := one
      soon := small
      accounts := fun k => by
        show Full (W k) ∧ ∀ z, (W k).hw aLamports = some z → z.toNat < 2 ^ 62
        by_cases h : k = s.vault
        · subst h; exact ⟨full, fun z hz => (a.accounts _).2 z (lams.symm.trans hz)⟩
        · rw [same k h]; exact a.accounts k
      up := fun u hu lt => let ⟨h1, h2, h3, h4⟩ := a.up u (Nat.le_trans on hu) lt; ⟨h1, h2, h3, h4⟩
      genesis := fun r hr was is => by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact absurd iv was
        · exact a.genesis r hr was is
      shown := fun r hr Q Q' took m => by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact absurd m (rests Q Q' took)
        · exact (a.shown r hr Q Q' took m).imp Broke.next id
      indexed := fun r hr Q Q' took m => by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact absurd m (rests Q Q' took)
        · exact a.indexed r hr Q Q' took m
      certified := fun r hr Q Q' took m => by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact absurd m (rests Q Q' took)
        · exact (a.certified r hr Q Q' took m).imp Broke.next id
      carried := a.carried
      third := a.third
      votes := a.votes
      signs := a.signs }

/-- A committed withdrawal pays the same amount in the bank as in the
vault model, including the deduction if it had to create a record. -/
theorem Packet.Committed.pays {p : Packet} {next : Svm.SlotBank} {W : World} {ns : List Passed}
    {to : Dg} {n cost : Nat} {sign write : Bool} (c : p.Committed next s.world W ns)
    (named : Passed.new to sign write ∈ ns) (gets : s.Gets to n cost W) :
    (p.bank.get (Ran.keyOfDg to)).lamports + n ≤ (next.get (Ran.keyOfDg to)).lamports + cost := by
  obtain ⟨x, y, h, h', le⟩ := gets
  obtain ⟨_, _, oldWord, newWord, old, new⟩ := c.balances _ _ _ named
  cases h.symm.trans oldWord
  cases h'.symm.trans newWord
  rwa [← old, ← new]

/-- Read a credit back from the transition of the particular transaction.
The fee payer can be distinct from the named instruction account. -/
theorem Packet.Committed.gets_of_gain {p : Packet} {next : Svm.SlotBank} {W : World}
    {ns : List Passed} {to : Dg} {n cost : Nat} {sign write : Bool}
    (c : p.Committed next s.world W ns) (named : Passed.new to sign write ∈ ns)
    (gain : (p.bank.get (Ran.keyOfDg to)).lamports + n ≤ (next.get (Ran.keyOfDg to)).lamports + cost) :
    s.Gets to n cost W := by
  obtain ⟨a, b, was, now, prior, after_⟩ := c.balances _ _ _ named
  exact ⟨a, b, was, now, by rwa [prior, after_]⟩

/-- A path matching the settled batch root for a different exit at the
index of this instruction gives a clash on the named claim itself. -/
theorem clash_of_wrong_exit {K : List UInt8 → Nat → UInt64} {g : GuestMem} {c D v : Nat}
    {A : Nat → Nat} {Bs : List (List Exit)} {es : List Exit} {j : Nat}
    (batch : Bs[(wAt g (.ofNat (D + cSeq))).toNat]? = some es)
    (who : j < c) (index : claimAt g D < 256)
    (root :
      let key := keyOf_ g A v
      let seq := wAt g (.ofNat (D + cSeq))
      let i := claimAt g D
      let e := claimExit g D (keyOf_ g A j)
      climb (nodeH K) (sibsOf g D) i (K4 K (e.bytes key seq (.ofNat i))) =
        PanZk.Zkvm.SolanaSquared.Book.treeRoot (nodeH K) 8 (leaves K key seq es))
    (wrong : es[claimAt g D]? ≠ some (claimExit g D (keyOf_ g A j))) :
    Clash K g c A D v Bs := by
  refine ⟨es, keyOf_ g A j, batch, .inl ⟨j, who, rfl⟩, ?_⟩
  exact (exit_shown (by simp [sibsOf]) index root).resolve_right wrong

#assert_std_axioms Packet.Committed.gets_of_gain clash_of_wrong_exit

/-- In the same slot use the exact committed bank. At a later slot the
account store must still agree and the new slot must match the packet.
In particular the second packet cannot be run on the pre-freeze accounts. -/
def FollowsBank (mid b : Svm.SlotBank) : Prop :=
  b = mid ∨ (mid.slot < b.slot ∧ b.get = mid.get)

#tooth tooth_wrong_intermediate_balance : ∀ {mid b : Svm.SlotBank} {k : Svm.Pubkey},
    (mid.get k).lamports ≠ (b.get k).lamports → ¬ FollowsBank mid b := by
  rintro mid b k different (rfl | ⟨_, same⟩)
  · exact different rfl
  · exact different (by rw [same])

#assert_std_axioms tooth_wrong_intermediate_balance

/-- Both calls and the intermediate bank. The instruction and fee checks
are independent of the proof of the two model transitions. -/
def RoundTrip (s : Setup E ι M) (t u : Nat) (W W' : World) (record to payer : Dg) (n : Nat) : Prop :=
  let freeze := freezeSlots s.vault
  let reclaim := reclaimSlots s.vault record to payer
  ∀ p : Packet, Ran.ShowsW s.world p.bank.get → p.Names s.program freeze freezeData →
    p.Preflight t → p.Replay s.program freeze freezeData s.world W →
    ∃ mid, p.Committed mid s.world W freeze ∧
      ∀ q : Packet, FollowsBank mid q.bank → q.Names s.program reclaim reclaimData →
        q.OnKeys W reclaim → q.Preflight u → q.Replay s.program reclaim reclaimData W W' →
        ∃ next, q.Committed next W W' reclaim ∧
          (mid.get (Ran.keyOfDg to)).lamports + n ≤ (next.get (Ran.keyOfDg to)).lamports

theorem two_packets {t u n : Nat} {W W' : World} {record to payer : Dg}
    (gets : (s.next t (freezeSlots s.vault) freezeData W).Gets to n 0 W') :
    RoundTrip s t u W W' record to payer n := by
  intro p before named h b
  obtain ⟨mid, committed⟩ := p.realize_replay (p.onKeys before (freezeSlots s.vault)) named h b
  refine ⟨mid, committed, fun q following named' onKeys h' b' => ?_⟩
  obtain ⟨next, included⟩ := q.realize_replay onKeys named' h' b'
  have key : Passed.new to false true ∈ reclaimSlots s.vault record to payer := by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have paid := included.pays (s := s.next t (freezeSlots s.vault) freezeData W) key gets
  have same : q.bank.get = mid.get := following.elim (fun e => congrArg Svm.SlotBank.get e) And.right
  rw [same] at paid
  exact ⟨next, included, paid⟩


/-- Freeze and reclaim from signed bytes. The two machine traces belong
to the two distinct model transitions. No successful VM exit or payment
is supplied by the sender. The second pre-state must read the accounts
of the bank left by the first transaction. -/
def BothSubmitted (s : Setup E ι M) (t u : Nat) (W W' : World) (record to payer : Dg) (n : Nat) : Prop :=
  let f := freezeSlots s.vault
  let r := reclaimSlots s.vault record to payer
  ∃ h j v h' j' v',
    Packet.Machine s.day s.keccak s.asked s.program s.vaults s.file
      ⟨s.world, W, t, s.later t, inputOf s.world s.program f freezeData⟩ h j v ∧
    Packet.Machine s.day s.keccak s.asked s.program s.vaults s.file
      ⟨W, W', u, s.later u, inputOf W s.program r reclaimData⟩ h' j' v' ∧
    ∀ (bank : Svm.SlotBank) raw, bank.slot = t → Ran.ShowsW s.world bank.get →
      Packet.Supplied bank raw s.file h j s.program f freezeData s.world →
      ∃ p mid, Packet.prepare bank raw = some p ∧ p.bank = bank ∧ p.raw = raw ∧
        p.Names s.program f freezeData ∧ p.Committed mid s.world W f ∧
        ∀ (bank' : Svm.SlotBank) raw', bank'.slot = u → FollowsBank mid bank' →
          (∀ k sign write, Passed.new k sign write ∈ r → Ran.ShowsA (W k) (bank'.get (Ran.keyOfDg k))) →
          Packet.Supplied bank' raw' s.file h' j' s.program r reclaimData W →
          ∃ q next, Packet.prepare bank' raw' = some q ∧ q.bank = bank' ∧ q.raw = raw' ∧
            q.Names s.program r reclaimData ∧ q.Committed next W W' r ∧
            (mid.get (Ran.keyOfDg to)).lamports + n ≤ (next.get (Ran.keyOfDg to)).lamports

theorem both_submitted {t u n : Nat} {W W' : World} {record to payer : Dg}
    (first : Supposed (s.next t (freezeSlots s.vault) freezeData W))
    (second : Life s.day s.keccak s.asked s.program s.vaults s.file
      (⟨W, W', u, s.later u, inputOf W s.program (reclaimSlots s.vault record to payer) reclaimData⟩ ::
        (s.next t (freezeSlots s.vault) freezeData W).runs) u W')
    (gets : (s.next t (freezeSlots s.vault) freezeData W).Gets to n 0 W') :
    BothSubmitted s t u W W' record to payer n := by
  obtain ⟨h, j, v, before⟩ := Packet.machine_of_member first.life (List.mem_cons_self (a :=
    (⟨s.world, W, t, s.later t, inputOf s.world s.program (freezeSlots s.vault) freezeData⟩ : Past_)) (l := s.runs))
  obtain ⟨h', j', v', after⟩ := Packet.machine_of_member second List.mem_cons_self
  refine ⟨h, j, v, h', j', v', before, after, fun bank raw slot prior offer => ?_⟩
  obtain ⟨p, made, names, replay⟩ := exists_replay (Packet.available before offer)
  obtain ⟨b, bytes, ok⟩ := p.prepared made
  rw [slot] at ok
  obtain ⟨mid, done, rest⟩ := two_packets (record := record) (payer := payer) (u := u) gets p
    (b.symm ▸ prior) names ok replay
  refine ⟨p, mid, made, b, bytes, names, done, fun bank' raw' slot' follows shows offered => ?_⟩
  obtain ⟨q, made', names', replay'⟩ := exists_replay (Packet.available after offered)
  obtain ⟨b', bytes', ok'⟩ := q.prepared made'
  rw [slot'] at ok'
  obtain ⟨next, included, paid⟩ := rest q (b'.symm ▸ follows) names' (by unfold Packet.OnKeys; rw [b']; exact shows) ok' replay'
  exact ⟨q, next, made', b', bytes', names', included, paid⟩
where
  exists_replay {bank raw program ns data W W'} (h : Packet.Available bank raw program ns data W W') :
      ∃ p, Packet.prepare bank raw = some p ∧ p.Names program ns data ∧ p.Replay program ns data W W' := by
    obtain ⟨p, eq⟩ := Option.isSome_iff_exists.mp h.1
    exact ⟨p, eq, h.2 p eq⟩

/-- **An entry that no batch took comes back by two transactions that nobody else has to agree to**, from a vault that was opened to end some day. `sent` is the slot that the entry counts from; its sender knew it when it sent, and the
window, the lease, the slots after it, the key holders' slots `more` and the vault's `first` slot stand in the vault. At any slot `t` past them all, `freezeSlots` ends the vault; at any slot `u` from then on, `reclaimSlots` gives
the entry's lamports to whom it names. `E` is the address of the entry's record, which is there while no batch took the entry (`an_entry_has_its_record`), and `by_` is who paid for it. Or one of the four things happened that `Broke` says. -/
theorem an_entry_comes_back (a : Supposed s) (one : s.runs.length + 1 < 2 ^ 36) (iv : IsVault (s.world s.vault) s.program) :
    Broke s ∨ ∃ P Bs rent more first, s.Books s.world P Bs rent more ∧ s.OpenedAt first ∧ ∀ (i : Nat) (to : Dg) (n sent : Nat) (E by_ : Dg), P.v.frozen = false → P.v.wind ≠ 0 →
      P.v.inbox ≤ i → P.v.deposits[i]? = some (to, n) → P.sent[i]? = some sent → At s.day s.asked s.program s.vault .entry i E → (s.world E).w dKind ≠ some (.ofNat kAccount) → s.PaidBy E dPayer by_ →
      s.Apart to → s.Apart by_ → ∀ t, s.now ≤ t → t < 2 ^ 62 → max (sent + (P.window + more)) first + P.v.lease + P.v.wind < t → s.Fits t (freezeSlots s.vault) freezeData →
      ∃ W, let s' := s.next t (freezeSlots s.vault) freezeData W; Supposed s' ∧ ∀ u, t ≤ u → u < 2 ^ 62 → s'.Fits u (reclaimSlots s.vault E to by_) reclaimData →
        Broke s' ∨ ∃ W', Life s'.day s'.keccak s'.asked s'.program s'.vaults s'.file
          (⟨W, W', u, s'.later u, inputOf W s'.program (reclaimSlots s.vault E to by_) reclaimData⟩ :: s'.runs) u W' ∧
          s'.Gets to n 0 W' ∧ RoundTrip s t u W W' E to by_ n ∧ BothSubmitted s t u W W' E to by_ n := by
  by_cases ok : Broke s
  · exact .inl ok
  obtain ⟨P, Bs, rent, more, first, bk, opened, waits, nobody_, ends⟩ := a.ended ok one iv
  refine .inr ⟨P, Bs, rent, more, first, bk, opened, fun i to n sent E by_ live wind un is hs at_E kind paid to_ from_ t on small late fits => ?_⟩
  have before := waits i sent un hs
  -- Nothing was given back while the vault was alive.
  have none_ : i ∉ P.v.reclaimed := by rw [nobody_ live]; exact List.not_mem_nil
  have own := an_entry_has_its_record bk at_E un is none_
  obtain ⟨W, a', iv', same, P', Bs', rent', bk', e⟩ := ends live wind t on small (by omega) fits
  refine ⟨W, a', fun u hu small' fits' => ?_⟩
  rcases holds_of_life a' with b | h
  · exact .inl b
  refine .inr ?_
  -- The record is as it was, and says of the port that the statement gives what it said of this one.
  have EV : E ≠ s.vault := fun z => by
    have h1 := ((bk.recs E).says at_E own).1
    rw [z] at h1
    exact names_apart .entry vaultTag_ (by simp [otherNames]) (Option.some.inj (h1.symm.trans iv.tag))
  have wE : W E = s.world E := same E EV
  obtain ⟨P2, B2, r2, m2, f2, g, l, acts, b2, -, -, -, gets⟩ := h iv'
  have o := gets u hu small'
  have own2 : (W E).own s.program := by rw [wE]; exact own
  obtain ⟨-, r1⟩ := (bk.recs E).says at_E own
  obtain ⟨-, r3⟩ := (b2.recs E).says at_E own2
  obtain ⟨y1, n1, i1, w1, z1, v1, e1⟩ := EntryRec.back r1
  obtain ⟨y2, n2, i2, w2, z2, v2, e2⟩ := EntryRec.back r3
  have v2 : (W E).w dAmount = some z2 := v2
  have w2 : ∀ j, j < 4 → (W E).w (dBack + 8 * j) = some (y2 j) := w2
  rw [wE] at v2 w2
  have here : P2.v.deposits[i]? = some (to, n) := by
    rw [i2, ← is, i1, dg4_congr fun j hj => Option.some.inj ((w2 j hj).symm.trans (w1 j hj)), ← e2, ← e1]
    cases v1.symm.trans v2; rfl
  have b2 : BooksOf s.day s.keccak s.asked s.program W s.vault P2 B2 r2 m2 := b2
  obtain ⟨W', life, paid'⟩ := o.entry ((held_frozen b2.held bk'.held).trans (by rw [e])) i to n E by_ (by rw [word_one b2.held.inbox bk'.held.inbox, e]; exact un) here (EntryRec.fresh r3) at_E (by show (W E).w dKind ≠ _; rw [wE]; exact kind)
    (by obtain ⟨y, h1, h2⟩ := paid; exact ⟨y, fun j hj => by show (W E).w _ = _; rw [wE]; exact h1 j hj, h2⟩) to_ from_ fits'
  exact ⟨W', life, paid', two_packets paid', both_submitted a' life paid'⟩
end

#assert_std_axioms Packet.Committed.pays two_packets both_submitted
end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.Supposed.ended SolanaLift.SolanaSquared.Whole.an_entry_comes_back
