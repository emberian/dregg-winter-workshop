-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.SettleAccepted
import SolanaLift.Vault.Begun

/-!
# A batch settles by one transaction of whoever has its check

`Due` is what a settler reads off the chain and puts into its transaction, and `anyone_settles` that the transaction is then taken: it is one more step of the program's life, after which the vault's books are those of a port that one
settlement of the model led to. Nobody else signs, and nothing that others did to the vault's accounts before is among the premises but what is on the chain: how many entries there are, and the records of two of them, which nobody
can close or change before a batch has taken them. It is said of one batch, for that is enough: batches that come at once go no further than they would one by one. The other outcome is two inputs with one digest among those of a claim, which this instruction is not; it is there because `Kept` has it for every instruction alike.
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
  signs : g.load .b1 (.ofNat (A 0 + aSigner)) = some 1
  sys : ∀ j, j < 4 → wd g (A 6 + (aKey + 8 * j)) = some 0
  others : Others A
  make : amt (Life.flows es) ≠ 0 → MakesBatch S (progOf g D 443) (keyOf_ g A 1) Bs.length g A per

/-- **Whoever holds a finished check of the next batch that takes what is due settles it**, by one transaction that nobody else signs. `named`: what is new at the address of a record is the batch's. -/
theorem anyone_settles {out : Assembled} (b : build = .ok out) (names : Names S₀ I Vs) {Nt : Native Unit} {rs : List Past_} {clock now : Nat} (life : Life S₀ K Q I Vs out rs clock W)
    (st : Stands S₀ (WasTold K) K Q Nt I Vs rs.length clock W) (hn : rs.length < 2 ^ 36) (ht : now < 2 ^ 62) (on : clock ≤ now) (host : Host S₀ S K I h now) (Sv : Serves S) (Py : Pays S I) {rate years : UInt64} (Rn : Rents S rate years)
    {V : Dg} {s' w' : Bool} (N : Allowed W ns) (eight : ns.length = 8) (len : data.length = 443) (op : data[0]? = some (.ofNat Settle.opSettle)) (here : ns[1]? = some (Passed.new V s' w')) (iv : IsVault (W V) I)
    {P : Port} {Bs : List (List Exit)} {rent more slot : Nat} (le : slot ≤ clock) (since : Since turbo Q Nt V slot (Settle.patient P more)) (early : Early rs.length clock P) (bk : BooksOf S₀ K Q I W V P Bs rent more)
    (live : P.v.frozen = false) (numbers : Bs.length + 1 < 2 ^ 64) (alone : ∀ {m : GuestMem}, Begins W I ns data m → m.load .b1 (.ofNat (headOf W ns 1 + (aData + vEntries))) = some 1) {es : List Exit} {ib : UInt64}
    (due : ∀ {m : GuestMem}, Begins W I ns data m → Due S K Q P Bs more now (perByte rate years) m (headOf W ns) (dataOf W ns) es ib) (signs : ∀ (j : Nat) k w, ns[j]? = some (Passed.new k true w) → Nowhere S₀ I Vs k)
    (free : ∀ (j : Nat) k s w, ns[j]? = some (Passed.new k s w) → (W k).nobodys → Nowhere S₀ I Vs k ∨ j = 2 ∧ amt (Life.flows es) ≠ 0 ∧ ∀ U, Vs U → ∀ (t : Kind) (n : Nat), At S₀ I U t n k → t = .batch)
    (heard : Heard S Q (inputOf W I ns data)) {vm : VmState} (En : Entry vm) (hm : vm.mem = inputOf W I ns data) {k : Nat} (pays : Affords out.prog h k vm) :
    ∃ g' m, Begins W I ns data m ∧ Thru S 1 Settle.settle m g' ∧ (Clash K m ns.length (headOf W ns) (dataOf W ns) 1 Bs ∨
      Life S₀ K Q I Vs out (⟨W, afterOf W ns g', now, S, inputOf W I ns data⟩ :: rs) now (afterOf W ns g') ∧ Stands S₀ (WasTold K) K Q Nt I Vs (rs.length + 1) now (afterOf W ns g') ∧ IsVault (afterOf W ns g' V) I ∧
        ∃ P' Bs' rent' ps, (P' = P ∨ Acts turbo Q Nt V now (Settle.patient P more) ps (Settle.patient P' more)) ∧ BooksOf S₀ K Q I (afterOf W ns g') V P' Bs' rent' more ∧
          ∃ slot', slot' ≤ now ∧ Since turbo Q Nt V slot' (Settle.patient P' more) ∧ Early (rs.length + 1) now P') := by
  have T := host.tidy; have Y := host.system
  have d : data.length < 2 ^ 20 := by omega
  have run : ∀ {m : GuestMem}, Begins W I ns data m → Whole m (dataOf W ns) data.length →
      ∃ g', Thru S 1 Settle.settle m g' ∧ Ends m g' ∧ (amt (Life.flows es) ≠ 0 → wd g' (headOf W ns 2 + aData) = some (Kit.word "SSQBATCH")) := fun {m} B Wm => by
    have prog := began_prog N d B
    obtain ⟨-, k1, l1, b1⟩ := began_new N d B here
    have B' : Began (inputOf W I ns data) m 8 (headOf W ns) (lenOf W ns) (dataOf W ns) 443 := by have := B; unfold Begins at this; rwa [len, eight] at this
    rw [len] at Wm prog
    obtain ⟨z, hz, -⟩ := bk.held.lamports
    obtain ⟨r1, -, held⟩ := bk.held.like (st.sound _) (began_sound B' (i := 1) (by decide)) l1 iv.len ⟨z, z, hz, b1.trans hz, Nat.le_refl _⟩
    have u := due B
    obtain ⟨g', t, E, w⟩ := settle_accepted Sv (by rw [show progOf m _ 443 = I from prog]; exact Py) Rn T Y host.hashes host.clock B' Wm (by rw [show progOf m _ 443 = I from prog]; exact IsVault.ours Wm B' (by decide) (iv.like l1)) held
      (bk.seat.like l1 iv.len) live (alone B) numbers u.header u.batch u.check u.inbox u.on u.resolved u.last u.none_ u.left u.covers u.signs u.sys u.others u.make
    exact ⟨g', t, E, fun z => (w z).1⟩
  obtain ⟨g', m, B, Wm, t, -, r⟩ := one_more b names life st hn ht on host N d (op := Settle.opSettle) (v := 1) (s := Settle.settle) (by decide +kernel) (fun _ => by omega) op here iv (by rw [eight]; exact settle_or T Y host.hashes)
    signs heard (fun {m u} B Wm wk lv i hi no _ U hU t n a => by
      obtain ⟨j, x, s, w, h1, h2, h3, sh, fu⟩ := began_shows N d B hi
      rw [h3] at a
      rcases free j x s w h1 ((sh.like B.flat fu).1.nobodys_.1 no) with f | ⟨rfl, some_, f⟩
      · exact absurd a ((f U hU).2 t n)
      · obtain rfl := f U hU t n a
        obtain ⟨g', t', -, w'⟩ := run B Wm
        obtain rfl := left_by N d (op := Settle.opSettle) (s := Settle.settle) (by decide +kernel) op B wk t' lv
        have e2 : headOf W ns 2 = slotAt W ns 2 := by unfold headOf; rw [h1]
        rw [h2, ← e2]; exact w' some_)
    (fun B Wm => by obtain ⟨g', t, E, -⟩ := run B Wm; exact ⟨g', t, E⟩) En hm pays le since early bk
  exact ⟨g', m, B, t, r⟩
end
#assert_std_axioms anyone_settles
end SolanaLift.Vault
