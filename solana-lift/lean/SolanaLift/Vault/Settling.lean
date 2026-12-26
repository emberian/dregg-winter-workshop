-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.SettleAccepted
import SolanaLift.Vault.Begun

/-!
# A batch settles by one transaction of whoever has its check

`Due` is what a settler reads off the chain and puts into its transaction, and `anyone_settles` that the transaction is then taken: it is one more step of the program's life, after which the vault's books are those of a port that one
settlement of the model led to. Nobody else signs, and nothing that others did to the vault's accounts before is among the premises but what is on the chain: how many entries there are, and the records of two of them, which nobody
can close or change before a batch has taken them. It is said of one batch, for that is enough: batches that come at once go no further than they would one by one.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life Settle
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

section
variable {S₀ S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {I : Dg} {Vs : Dg → Prop} {W : World} {ns : List Passed} {data : List UInt8} {h : SyscallHandler}

/-- **What is due is taken**: of the memory `g` that `SETTLE` begins with, its accounts at `A` and its data at `D`, for the port `P`, that account 7 is a finished check of the header's batch, which goes on from the vault as it is, takes in
entries up to the number `ib` with what they bring, leaves none behind that has waited too long, and pays no more than what was taken in. -/
structure Due (S : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (P : Port) (Bs : List (List Exit)) (more now : Nat) (per : UInt64) (g : GuestMem) (A : Nat → Nat) (D : Nat) (es : List Exit) (ib : UInt64) : Prop where
  header : GoesOn g (A 1) D
  batch : HeaderOf K g (A 1) D es
  check : Finished K (progOf g D 443) g (A 7) (A 1) D es
  inbox : wd g (D + hInbox) = some ib
  on : P.v.inbox ≤ ib.toNat
  resolved : ∃ x, dw g (A 1) vResolved = some x ∧ ib.toNat ≤ x.toNat
  last : P.v.inbox < ib.toNat → EntryHere S K Q (progOf g D 443) (keyOf_ g A 1) P Bs ⟨g, A 3⟩ (ib.toNat - 1) ∧ SameBytes g 32 (A 3 + (aData + dChain)) (D + hChain)
  none_ : ib.toNat = P.v.inbox → SameBytes g 32 (D + hChain) (A 1 + (aData + vInboxChain))
  left : ib.toNat < P.v.deposits.length → EntryHere S K Q (progOf g D 443) (keyOf_ g A 1) P Bs ⟨g, A 4⟩ ib.toNat ∧ ∀ u, P.sent[ib.toNat]? = some u → now ≤ u + P.window + more
  covers : amt P.v.exits + amt (Life.flows es) ≤ amt (P.v.deposits.take ib.toNat)
  sys : ∀ j, j < 4 → wd g (A 6 + (aKey + 8 * j)) = some 0
  others : Others A
  make : amt (Life.flows es) ≠ 0 → MakesBatch S Q (progOf g D 443) (keyOf_ g A 1) Bs.length g A per

/-- Exactly the settler signs. Repeated account references add no signer. -/
structure SoleSettler (ns : List Passed) (who : Dg) : Prop where
  first : ∃ w, ns[0]? = some (.new who true w)
  only : ∀ j k w, ns[j]? = some (.new k true w) → j = 0 ∧ k = who

/-- Account order for a checked settlement. Slot four can repeat the entry
from slot three. The only signer, the vault and the batch account may write. -/
def settleSlots (who vault batch last next sysvar proof : Dg) : List Passed :=
  [.new who true true, .new vault false true, .new batch false true, .new last false false,
    open Classical in if next = last then .again 3 else .new next false false,
    .new sysvar false false, .new Dg.zero false false, .new proof false false]

theorem settleSlots_signer (who vault batch last next sysvar proof : Dg) :
    SoleSettler (settleSlots who vault batch last next sysvar proof) who := by
  refine ⟨⟨true, rfl⟩, ?_⟩
  intro j k w e
  unfold settleSlots at e
  match j, e with
  | 0, e => cases e; exact ⟨rfl, rfl⟩
  | 1, e | 2, e | 3, e | 5, e | 6, e | 7, e => cases e
  | 4, e => split at e <;> cases e
  | j + 8, e => simp at e

/-- The serialized signer flag is set at slot zero. Any flagged account,
including a duplicate, has the same key as that slot. -/
structure SettlerSigned (m : GuestMem) (A : Nat → Nat) (c : Nat) (who : Dg) : Prop where
  key : keyOf_ m A 0 = who
  first : m.load .b1 (.ofNat (A 0 + aSigner)) = some 1
  only : ∀ i, i < c → m.load .b1 (.ofNat (A i + aSigner)) = some 1 → keyOf_ m A i = who

theorem SoleSettler.signed {m : GuestMem} {who : Dg}
    (one : SoleSettler ns who) (N : Allowed W ns) (d : data.length < 2 ^ 20)
    (B : Begins W I ns data m) : SettlerSigned m (headOf W ns) ns.length who := by
  obtain ⟨w, first⟩ := one.first
  refine ⟨(began_new N d B first).2.1, (began_flags N d B first).1, ?_⟩
  intro i hi flag
  obtain ⟨j, x, s, w', hj, _, key, sh, _⟩ := began_shows N d B hi
  cases s with
  | true => exact key.trans (one.only j x w' hj).2
  | false => exact absurd (Option.some.inj (sh.signs.symm.trans flag)) (by decide)

#tooth tooth_second_settler :
    ∀ {ns : List Passed} {who k : Dg} {w : Bool} {j : Nat}, j ≠ 0 →
      ns[j]? = some (.new k true w) → ¬ SoleSettler ns who :=
  fun nonzero extra only => nonzero (only.only _ _ _ extra).1

/-- The settlement of one checked batch has no intermediate sequence numbers. -/
theorem Due.step {m u : GuestMem} {A : Nat → Nat} {D l : Nat} {P : Port} {Bs : List (List Exit)}
    {rent more now : Nat} {per ib : UInt64} {es : List Exit} {Nt : Native Unit} {V : Dg}
    (due : Due S K Q P Bs more now per m A D es ib)
    (seat : Seat more P Bs m (A 1))
    (leaves : Settle.Leaves_ turbo Nt V S (WasTold K) K Q m u 8 A D l P Bs rent more now es) :
    let P' := settledPort P ib.toNat es (dgOf m (.ofNat (D + hPost))) now
    Acts turbo Q Nt V now (patient P more) [] (patient P' more) ∧ Mine P' ∧ Held P' rent u (A 1) ∧
      Seat more P' (Bs ++ [es]) u (A 1) ∧ TagSame m u ∧ Right S K Q m u 8 A D l 1 P' (Bs ++ [es]) ∧
      Beside S K Q m 8 A D l 1 P P' Bs (Bs ++ [es]) ∧ Foot S Q (WasTold K) m u 8 A D l 1 := by
  obtain ⟨i, q, n, hi, hq, hn, rest⟩ := leaves
  obtain ⟨x, hx, len⟩ := seat.seq
  obtain rfl := Option.some.inj (hi.symm.trans due.inbox)
  obtain rfl := Option.some.inj (hq.symm.trans (same_word due.header.seq hx))
  obtain rfl : n = 0 := by omega
  exact rest

/-- Walking the accounts cannot alter the post-root of the serialized header. -/
theorem Began.input_post {g m : GuestMem} {c D l : Nat} {A L : Nat → Nat}
    (B : Began g m c A L D l) :
    dgOf m (.ofNat (D + hPost)) = dgOf g (.ofNat (D + hPost)) := by
  have h0 : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have off : hPost = 99 := rfl
  have := B.walked.low
  have := B.walked.high
  exact B.kept.dg (fun y hy => by cases List.mem_singleton.1 hy; rw [lit_toNat (by omega)]; simp only; omega)
    (by rw [lit_toNat (by omega)]; omega)

/-- **Whoever holds a finished check of the next batch that takes what is due settles it**, by one transaction that nobody else signs. The new books append precisely this batch and carry the header's root and inbox. -/
theorem anyone_settles {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) {Nt : Native Unit} {rs : List Past_} {clock now : Nat} (life : Life S₀ K Q I Vs out rs clock W)
    (st : Stands S₀ (WasTold K) K Q Nt I Vs rs.length clock W) (on : clock ≤ now) (host : Host S₀ S K I h now) (Sv : Serves S) (Py : Pays S I) {rate years : UInt64} (Rn : Rents S rate years)
    {V : Dg} {s' w' : Bool} (N : Allowed W ns) (eight : ns.length = 8) (len : data.length = 443) (op : data[0]? = some (.ofNat Settle.opSettle)) (here : ns[1]? = some (Passed.new V s' w')) (iv : IsVault (W V) I)
    {P : Port} {Bs : List (List Exit)} {rent more slot : Nat} (le : slot ≤ clock) (since : Since turbo Q Nt V slot (Settle.patient P more)) (early : Early rs.length clock P) (bk : BooksOf S₀ K Q I W V P Bs rent more)
    (live : P.v.frozen = false) (numbers : Bs.length + 1 < 2 ^ 64) (alone : ∀ {m : GuestMem}, Begins W I ns data m → m.load .b1 (.ofNat (headOf W ns 1 + (aData + vEntries))) = some 1) {es : List Exit} {ib : UInt64}
    (due : ∀ {m : GuestMem}, Begins W I ns data m → Due S K Q P Bs more now (perByte rate years) m (headOf W ns) (dataOf W ns) es ib) {who : Dg}
    (signer : SoleSettler ns who) (quiet : Nowhere S₀ Q I Vs who)
    (free : ∀ (j : Nat) k s w, ns[j]? = some (Passed.new k s w) → (W k).nobodys → Nowhere S₀ Q I Vs k ∨ j = 2 ∧ amt (Life.flows es) ≠ 0 ∧ ∀ U, Vs U → ∀ (t : Kind) (n : Nat), At S₀ Q I U t n k → t = .batch)
    (heard : Heard S Q (inputOf W I ns data)) {vm : VmState} (En : Entry vm) (hm : vm.mem = inputOf W I ns data) {k : Nat} (pays : Affords out.prog h k vm) :
    ∃ g' m, Begins W I ns data m ∧ Thru S 1 Settle.settle m g' ∧ SettlerSigned m (headOf W ns) ns.length who ∧
      BatchWritten es g' (headOf W ns 2) ∧
      Life S₀ K Q I Vs out (⟨W, afterOf W ns g', now, S, inputOf W I ns data⟩ :: rs) now (afterOf W ns g') ∧
      Stands S₀ (WasTold K) K Q Nt I Vs (rs.length + 1) now (afterOf W ns g') ∧ IsVault (afterOf W ns g' V) I ∧
      let P' := settledPort P ib.toNat es (dgOf (inputOf W I ns data) (.ofNat (dataOf W ns + hPost))) now
      Acts turbo Q Nt V now (patient P more) [] (patient P' more) ∧
      (∃ rent', BooksOf S₀ K Q I (afterOf W ns g') V P' (Bs ++ [es]) rent' more) ∧
      Since turbo Q Nt V now (patient P' more) ∧ Early (rs.length + 1) now P' := by
  have T := host.tidy; have Y := host.system
  have d : data.length < 2 ^ 20 := by omega
  have run : ∀ {m : GuestMem}, Begins W I ns data m → Whole m (dataOf W ns) data.length →
      ∃ g', Thru S 1 Settle.settle m g' ∧ Ends m g' ∧ BatchWritten es g' (headOf W ns 2) := fun {m} B Wm => by
    have prog := began_prog N d B
    obtain ⟨-, k1, l1, b1⟩ := began_new N d B here
    have B' : Began (inputOf W I ns data) m 8 (headOf W ns) (lenOf W ns) (dataOf W ns) 443 := by have := B; unfold Begins at this; rwa [len, eight] at this
    rw [len] at Wm prog
    obtain ⟨z, hz, -⟩ := bk.held.lamports
    obtain ⟨r1, -, held⟩ := bk.held.like (st.sound _) (began_sound B' (i := 1) (by decide)) l1 iv.len ⟨z, z, hz, b1.trans hz, Nat.le_refl _⟩
    have u := due B
    exact settle_accepted Sv (by rw [show progOf m _ 443 = I from prog]; exact Py) Rn T Y host.hashes host.clock B' Wm (by rw [show progOf m _ 443 = I from prog]; exact IsVault.ours Wm B' (by decide) (iv.like l1)) held
      (bk.seat.like l1 iv.len) live (alone B) numbers u.header u.batch u.check u.inbox u.on u.resolved u.last u.none_ u.left u.covers (signer.signed N d B).first u.sys u.others u.make
  let post := fun m => settledPort P ib.toNat es (dgOf m (.ofNat (dataOf W ns + hPost))) now
  have signs : ∀ (j : Nat) k w, ns[j]? = some (Passed.new k true w) → Nowhere S₀ Q I Vs k :=
    fun j k w h => by rw [(signer.only j k w h).2]; exact quiet
  obtain ⟨g', m, B, Wm, t, _, result⟩ := one_more_using b names life st on host N d (op := Settle.opSettle) (v := 1) (s := Settle.settle)
    (C := fun _ _ _ _ _ => False) (by decide +kernel) (fun _ => by omega) op here iv signs heard (fun {m u} B Wm wk lv i hi no _ U hU t n a => by
      obtain ⟨j, x, s, w, h1, h2, h3, sh, fu⟩ := began_shows N d B hi
      rw [h3] at a
      rcases free j x s w h1 ((sh.like B.flat fu).1.nobodys_.1 no) with f | ⟨rfl, some_, f⟩
      · exact absurd a ((f U hU).2 t n)
      · obtain rfl := f U hU t n a
        obtain ⟨g', t', -, w'⟩ := run B Wm
        obtain rfl := left_by N d (op := Settle.opSettle) (s := Settle.settle) (by decide +kernel) op B wk t' lv
        have e2 : headOf W ns 2 = slotAt W ns 2 := by unfold headOf; rw [h1]
        rw [h2, ← e2]; exact (w'.of_paying ((exits_pay_iff es).1 some_)).1)
    (fun B Wm => by obtain ⟨g', t, E, -⟩ := run B Wm; exact ⟨g', t, E⟩) En hm pays le since early bk
    (fun m P' Bs' ps => P' = post m ∧ Bs' = Bs ++ [es] ∧ ps = [] ∧ Acts turbo Q Nt V now (patient P more) ps (patient P' more))
    (fun h => .inr h.2.2.2) (by
      intro m u n r B eval
      dsimp only
      intro setting _ tx held seat right
      have source : BatchSource K m ns.length (headOf W ns) (dataOf W ns) es :=
        .inr ⟨eight, (due B).check.told⟩
      have all := (settle_run T Y host.hashes (Tx := WasTold K) (fun _ h => h) B eval setting tx
        (fun seven => by omega) host.clock since bk.mine held seat right).2 es source
      rw [eight] at all
      obtain ⟨act, rest⟩ := (due B).step seat all
      refine .inr ⟨post m, Bs ++ [es], [], ⟨rfl, rfl, rfl, act⟩, ?_⟩
      rw [eight]
      exact rest)
  obtain ⟨next, still, stays, P', Bs', rent', ps, ⟨rfl, rfl, rfl, act⟩, books, _⟩ := result.resolve_left id
  obtain ⟨g2, t2, _, written⟩ := run B Wm
  obtain ⟨_, ev⟩ := t2.ok
  have sameRun := t.one ev
  subst g2
  refine ⟨g', m, B, t, signer.signed N d B, written, next, still, stays, ?_⟩
  rw [← B.input_post]
  exact ⟨act, ⟨rent', books⟩, .then_ now (Nat.le_trans le on) since act, early.acts on act⟩
end
#assert_std_axioms settleSlots_signer SoleSettler.signed tooth_second_settler Due.step Began.input_post anyone_settles
end SolanaLift.Vault
