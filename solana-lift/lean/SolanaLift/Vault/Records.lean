-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Home
import SolanaLift.Vault.Lands
import SolanaLift.Vault.Returned
import SolanaLift.Vault.Settles

/-!
# What the program's records say

A vault has accounts beside its own, each at the address of a name, the vault and a number: of an entry, of a batch, of an account of the ledger that was paid, and of what left an account of a key. The last two numbers are
whole addresses (`slotOf`), so no account's record is another's. `Rec` says of an
account that, if it is at such an address and the program's, it says what the port and the vault's batches say; and if it is at one and not the program's, that it is nobody's. `Books`: so it is of every
account there is.

What an instruction takes for granted of the records that it is given follows (`entry_there`, `batch_there`, `places_there`, `went_there`). That the program's writes keep it so is `RecordsKept`.

* `Rec.other`: an instruction of the model changes what is to be said of one address at most. What another says stays true.
* `Addresses`: no two of a vault's addresses are one. There are about 2^65 of them and two for each address of the ledger whose place was hashed (`Kind.has`), of 2^256 that there are.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

open PanZk.Zkvm.SolanaSquared (Book.dgOf)

set_option autoImplicit false

/-! ## An account -/

/-- An account as a memory has it: its header is at `a`. -/
structure Acc where
  g : GuestMem
  a : Nat

/-- The word at `o` of its header, and of its data. -/
def Acc.hw (x : Acc) (o : Nat) : Option UInt64 := wd x.g (x.a + o)
def Acc.w (x : Acc) (o : Nat) : Option UInt64 := dw x.g x.a o
/-- Its length, as its header has it. -/
def Acc.len (x : Acc) : Nat := ((x.hw aLen).getD 0).toNat
/-- The program with this address owns it. -/
def Acc.own (x : Acc) (I : Dg) : Prop := ∃ y : Nat → UInt64, (∀ j, j < 4 → x.hw (aOwner + 8 * j) = some (y j)) ∧ dg4 y = I
/-- Nobody's: the System program owns it. -/
def Acc.nobodys (x : Acc) : Prop := ∀ j, j < 4 → x.hw (aOwner + 8 * j) = some 0

/-- `y` has the owner, the length and the data of `x`. Lamports are another matter. -/
structure Acc.Like (x y : Acc) : Prop where
  owner : ∀ j, j < 4 → y.hw (aOwner + 8 * j) = x.hw (aOwner + 8 * j)
  len : y.hw aLen = x.hw aLen
  data : ∀ o, o + 8 ≤ x.len → y.w o = x.w o
  byte : ∀ o, o < x.len → (memOf y.g).byte (.ofNat (y.a + (aData + o))) = (memOf x.g).byte (.ofNat (x.a + (aData + o)))

theorem Acc.Like.refl (x : Acc) : x.Like x := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Acc.Like.len_ {x y : Acc} (h : x.Like y) : y.len = x.len := by unfold Acc.len; rw [h.len]
theorem Acc.Like.own_ {x y : Acc} (h : x.Like y) {I : Dg} : y.own I ↔ x.own I :=
  ⟨fun ⟨z, a, b⟩ => ⟨z, fun j hj => (h.owner j hj).symm.trans (a j hj), b⟩, fun ⟨z, a, b⟩ => ⟨z, fun j hj => (h.owner j hj).trans (a j hj), b⟩⟩
theorem Acc.Like.trans_ {x y z : Acc} (h : x.Like y) (k : y.Like z) : x.Like z :=
  ⟨fun j hj => (k.owner j hj).trans (h.owner j hj), k.len.trans h.len, fun o ho => (k.data o (by rw [h.len_]; exact ho)).trans (h.data o ho), fun o ho => (k.byte o (by rw [h.len_]; exact ho)).trans (h.byte o ho)⟩
theorem Acc.Like.nobodys_ {x y : Acc} (h : x.Like y) : y.nobodys ↔ x.nobodys :=
  forall_congr' fun j => forall_congr' fun hj => by rw [h.owner j hj]

/-! ## The addresses -/

section
variable (S : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (I V : Dg)

/-- The four kinds of a vault's records. -/
inductive Kind where
  | entry | batch | places | went
  deriving DecidableEq

def Kind.tag : Kind → String
  | .entry => "SSQDEPST" | .batch => "SSQBATCH" | .places => "SSQESCAP" | .went => "SSQWENT1"
/-- What the address is of beside the name and the vault: eight bytes, or the whole address of an account of the ledger. -/
def Kind.seed : Kind → Nat → List UInt8
  | .entry, n | .batch, n => leB 8 (.ofNat n)
  | .places, n | .went, n => dgB (Book.dgOf n)
/-- **The numbers that there are.** Of the records that go by an account's address it is every address whose place was hashed, among the blocks `Q` that the ledger's hash was asked of. There are as many addresses of accounts as there
are addresses at all, so of all of them it could not be so that no two records have one. Whichever record the program makes or reads is of such an account: it is reached by an opening that has the account's record, whose first hash
is that place (`key_asked`; `escape_acts` and `Homed.asked` say it of the record that an account was paid, `Homed.way` of what left an instance). -/
def Kind.has (Q : Asked) : Kind → Nat → Prop
  | .entry, n | .batch, n => n < 2 ^ 64
  | .places, n | .went, n => n < 2 ^ 256 ∧ Q Dg.zero (Book.dgOf n)

/-- `x` is the address that the runtime gives for the record number `n` of a kind. -/
def At (k : Kind) (n : Nat) (x : Dg) : Prop := k.has Q n ∧ Derived S I [tagB k.tag, dgB V, k.seed n] x

/-- **No two of a vault's addresses are one**, and each number has one: the runtime computes them. -/
structure Addresses : Prop where
  one : ∀ {k : Kind} {n : Nat} {x y : Dg}, At S Q I V k n x → At S Q I V k n y → x = y
  two : ∀ {k l : Kind} {n m : Nat} {x : Dg}, At S Q I V k n x → At S Q I V l m x → k = l ∧ n = m

/-! ## What is there -/

/-- The record of the port's entry `i`. -/
structure EntryRec (P : Port) (x : Acc) (i : Nat) : Prop where
  size : depositLen ≤ x.len
  index : x.w dIndex = some (.ofNat i)
  here : i < P.v.deposits.length
  back : ∃ (y : Nat → UInt64) (n : Nat), P.v.deposits[i]? = some (dg4 y, n) ∧ (∀ j, j < 4 → x.w (dBack + 8 * j) = some (y j)) ∧ ∃ z, x.w dAmount = some z ∧ z.toNat = n
  sum : ∃ z, x.w dSum = some z ∧ z.toNat = amt (P.v.deposits.take (i + 1))
  slot : ∃ z, x.w dSlot = some z ∧ P.sent[i]? = some z.toNat
  fresh : i ∉ P.v.reclaimed

/-- The exits of the batches before number `s`: how many. -/
def before (Bs : List (List Exit)) (s : Nat) : Nat := ((Bs.take s).map List.length).sum

/-- The record of what left the account of a key with the number `i`. -/
structure WentRec (P : Port) (x : Acc) (i : Nat) : Prop where
  size : x.len = wentLen
  is : WentIs P x.g x.a i
  keyed : KeyAt Q P.v.root i

/-- What the record number `n` of a kind says, when it is the program's; and what is so when it is not. -/
def Says_ (P : Port) (Bs : List (List Exit)) (x : Acc) : Kind → Nat → Prop
  | .entry, i => EntryRec P x i
  | .batch, s => x.len = batchLen ∧ ∃ es, Bs[s]? = some es ∧ IsBatch K P x.g x.a V (.ofNat s) (before Bs s) es
  | .places, i => P.v.frozen = true ∧ x.len = 8 ∧ paidAt Q P.v i
  | .went, i => P.v.frozen = true ∧ WentRec Q P x i
/-- **The record that an account was paid is made when it is, and stays**: it is there exactly when the account was paid. So is that of what left an account of a key, made with the first. **An entry's is made with it, and goes only when a batch took the entry or it was given back**: so one that waits has its record.
**A batch's is made with it, if it pays anything, and goes when all that it paid was claimed**: so whoever has an exit still to come finds the record that it is claimed by. -/
def Unsaid (P : Port) (Bs : List (List Exit)) : Kind → Nat → Prop
  | .entry, i => i < P.v.deposits.length → i < P.v.inbox ∨ i ∈ P.v.reclaimed
  | .batch, s => ∀ es, Bs[s]? = some es → still (Life.flows es) (before Bs s) P.v.claimed = 0
  | .places, i => ¬ paidAt Q P.v i
  | .went, i => KeyAt Q P.v.root i → out P.v.escaped i = 0 ∧ ∀ c, stand P.v.went i c = c

/-- **What is to be said of the account `x` with the address `k`.** -/
structure Rec (P : Port) (Bs : List (List Exit)) (k : Dg) (x : Acc) : Prop where
  says : ∀ {t : Kind} {n : Nat}, At S Q I V t n k → x.own I → x.w 0 = some (Kit.word t.tag) ∧ Says_ K Q V P Bs x t n
  unsaid : ∀ {t : Kind} {n : Nat}, At S Q I V t n k → ¬ x.own I → x.nobodys ∧ Unsaid Q P Bs t n

/-! ## The same account -/

variable {S K Q I V}
variable {P P' : Port} {Bs Bs' : List (List Exit)} {k : Dg} {x y : Acc}

theorem Acc.Like.entry (h : x.Like y) {i : Nat} (r : EntryRec P x i) : EntryRec P y i := by
  have big : depositLen = 226 := rfl
  have z := r.size
  have same : ∀ {o}, o + 8 ≤ 226 → y.w o = x.w o := fun hz => h.data _ (by omega)
  obtain ⟨b, n, b1, b2, b3⟩ := r.back
  exact { size := by rw [h.len_]; exact r.size
          index := (same (by decide)).trans r.index
          here := r.here
          back := ⟨b, n, b1, fun j hj => (same (by simp only [dBack]; omega)).trans (b2 j hj), by rw [same (by decide)]; exact b3⟩
          sum := by rw [same (by decide)]; exact r.sum
          slot := by rw [same (by decide)]; exact r.slot
          fresh := r.fresh }

theorem bytes_like (h : x.Like y) {o n : Nat} (hn : o + n ≤ x.len) (bx : x.a + aData + o + n < 2 ^ 64) (by_ : y.a + aData + o + n < 2 ^ 64) :
    bytesAt y.g (.ofNat (y.a + (aData + o))) n = bytesAt x.g (.ofNat (x.a + (aData + o))) n := by
  unfold bytesAt
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  have e : ∀ a : Nat, a + aData + o + n < 2 ^ 64 → UInt64.ofNat (a + (aData + o)) + .ofNat i = .ofNat (a + (aData + (o + i))) := fun a _ => by
    rw [← UInt64.ofNat_add]; congr 1; omega
  rw [e _ bx, e _ by_]
  exact h.byte (o + i) (by omega)

theorem dg_like (h : x.Like y) {o : Nat} (hn : o + 32 ≤ x.len) (bx : x.a + aData + o + 32 < 2 ^ 64) (by_ : y.a + aData + o + 32 < 2 ^ 64) :
    dgOf y.g (.ofNat (y.a + (aData + o))) = dgOf x.g (.ofNat (x.a + (aData + o))) := by
  have := bytes_like h hn bx by_
  rw [bytes_dg, bytes_dg] at this; exact dgB_inj this

theorem dgAt4_wd (g : GuestMem) (p : Nat) : dgAt4 g (.ofNat p) = ⟨((wd g p).getD 0).toBitVec, ((wd g (p + 8)).getD 0).toBitVec, ((wd g (p + 16)).getD 0).toBitVec, ((wd g (p + 24)).getD 0).toBitVec⟩ := by
  unfold dgAt4 wd
  rw [UInt64.ofNat_add, UInt64.ofNat_add, UInt64.ofNat_add]; rfl

theorem Rec.map (h : ∀ {t : Kind} {n : Nat}, At S Q I V t n k → Says_ K Q V P Bs x t n → Says_ K Q V P' Bs' x t n) (u : ∀ {t : Kind} {n : Nat}, At S Q I V t n k → Unsaid Q P Bs t n → Unsaid Q P' Bs' t n)
    (r : Rec S K Q I V P Bs k x) : Rec S K Q I V P' Bs' k x :=
  ⟨fun a o => ⟨(r.says a o).1, h a (r.says a o).2⟩, fun a o => ⟨(r.unsaid a o).1, u a (r.unsaid a o).2⟩⟩

/-- Its lamports aside, an account that is as it was says what it said. -/
theorem Rec.like (h : x.Like y) (bx : x.a < 2 ^ 41) (by_ : y.a < 2 ^ 41) (r : Rec S K Q I V P Bs k x) : Rec S K Q I V P Bs k y := by
  refine ⟨fun {t n} a o => ?_, fun a o => ?_⟩
  · obtain ⟨tag, r⟩ := r.says a (h.own_.1 o)
    have word : ∀ {p : Nat}, p + 8 ≤ x.len → y.w p = x.w p := h.data _
    have ad : aData = 88 := rfl
    cases t with
    | entry => exact ⟨(word (by have : depositLen ≤ x.len := r.size; have : depositLen = 226 := rfl; omega)).trans tag, h.entry r⟩
    | batch =>
      obtain ⟨len, es, at_, b⟩ := r
      have bl : batchLen = 176 := rfl
      refine ⟨(word (by omega)).trans tag, h.len_.trans len, es, at_, ⟨b.few, b.run, ?_, fun j hj => ?_, ?_⟩⟩
      · exact (dg_like h (o := bExits) (by rw [len]; decide) (by simp only [bExits]; omega) (by simp only [bExits]; omega)).trans b.root
      · rw [← b.bits j hj]
        have := b.few
        have e : ∀ a : Nat, a + (sf bClaimed + j / 8) = a + (aData + (bClaimed + j / 8)) := fun a => by unfold sf; omega
        unfold Life.taken
        rw [e, e, h.byte (bClaimed + j / 8) (by rw [len, bl]; simp only [bClaimed]; omega)]
      · have : wd y.g (y.a + sf bLeft) = wd x.g (x.a + sf bLeft) := word (p := bLeft) (by rw [len]; decide)
        rw [this]; exact b.left
    | places =>
      obtain ⟨f, len, b⟩ := r
      exact ⟨(word (by omega)).trans tag, f, h.len_.trans len, b⟩
    | went =>
      obtain ⟨f, r⟩ := r
      have len := r.size
      have wl : wentLen = 64 := rfl
      refine ⟨(word (by omega)).trans tag, f, h.len_.trans len, ⟨fun z hz => r.is.paid z ?_, fun z hz => ?_⟩, r.keyed⟩
      · exact (word (p := 8) (by omega)).symm.trans hz
      · have := r.is.legs z ((word (p := 16) (by omega)).symm.trans hz)
        refine ⟨this.1, fun nz c => (this.2 nz c).trans ?_⟩
        have e : ∀ j, j < 4 → wd y.g (y.a + wStands + 8 * j) = wd x.g (x.a + wStands + 8 * j) := fun j hj => by
          have := word (p := 24 + 8 * j) (by omega)
          simpa only [Acc.w, dw, wStands, Nat.add_assoc] using this
        have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide)
        rw [dgAt4_wd, dgAt4_wd, show y.a + wStands = y.a + wStands + 8 * 0 from rfl, show x.a + wStands = x.a + wStands + 8 * 0 from rfl, e0]
        exact (by simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at e1 e2 e3 ⊢; rw [e1, e2, e3])
  · obtain ⟨n, u⟩ := r.unsaid a fun q => o (h.own_.2 q)
    exact ⟨h.nobodys_.2 n, u⟩

/-! ## What an instruction of the model leaves -/

theorem before_append {es : List Exit} {s : Nat} (h : s ≤ Bs.length) : before (Bs ++ [es]) s = before Bs s := by
  unfold before; rw [List.take_append_of_le_length h]

/-- The exits of batch `s` begin where those before it end. -/
theorem before_succ {es : List Exit} {s : Nat} (h : Bs[s]? = some es) : before Bs (s + 1) = before Bs s + es.length := by
  unfold before
  rw [List.take_add_one, h, Option.toList_some, List.map_append, List.sum_append]; simp
theorem begins_mono {s t : Nat} (h : s ≤ t) : before Bs s ≤ before Bs t := by
  induction t with
  | zero => obtain rfl : s = 0 := by omega
            exact Nat.le_refl _
  | succ t ih =>
    by_cases e : s = t + 1
    · rw [e]; exact Nat.le_refl _
    · refine Nat.le_trans (ih (by omega)) ?_
      cases q : Bs[t]? with
      | some es => rw [before_succ q]; omega
      | none =>
        have := List.getElem?_eq_none_iff.1 q
        unfold before; rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]; exact Nat.le_refl _
/-- No exit is of two batches. -/
theorem before_apart {es fs : List Exit} {s t i j : Nat} (h : Bs[s]? = some es) (h' : Bs[t]? = some fs) (hi : i < es.length) (hj : j < fs.length) (e : before Bs s + i = before Bs t + j) : s = t := by
  rcases Nat.lt_trichotomy s t with l | l | l
  · have := begins_mono (Bs := Bs) l; rw [before_succ h] at this; omega
  · exact l
  · have := begins_mono (Bs := Bs) l; rw [before_succ h'] at this; omega

theorem still_far {j : Nat} {m : List Nat} : ∀ (l : List (Dg × Nat)) (i : Nat), (∀ k, k < l.length → i + k ≠ j) → still l i (j :: m) = still l i m
  | [], _, _ => rfl
  | e :: l, i, h => by
    have h0 : i ≠ j := h 0 (by simp)
    simp only [still, List.mem_cons, h0, false_or]
    rw [still_far l (i + 1) fun k hk => by have := h (k + 1) (by simp; omega); omega]

/-- **An entry is sent**: what was said of the others stays so. Its own address is not one of theirs (`ne`). -/
theorem Rec.sent (ts : P.sent.length = P.v.deposits.length) {back : Dg} {n now : Nat} (r : Rec S K Q I V P Bs k x) (ne : ¬ At S Q I V .entry P.v.deposits.length k) : Rec S K Q I V (P.sends back n now) Bs k x := by
  refine r.map (fun {t m} _ h => ?_) fun {t m} a h => ?_
  · cases t with
    | entry =>
      have h : EntryRec P x m := h
      have lt := h.here
      refine ⟨h.size, h.index, by show m < (P.v.deposits ++ _).length; simp; omega, ?_, ?_, ?_, h.fresh⟩
      · obtain ⟨y, a, b1, b2⟩ := h.back
        exact ⟨y, a, (List.getElem?_append_left lt).trans b1, b2⟩
      · obtain ⟨z, a, b⟩ := h.sum
        exact ⟨z, a, by rw [b]; show _ = amt ((P.v.deposits ++ [(back, n)]).take (m + 1)); rw [List.take_append_of_le_length (by omega)]⟩
      · obtain ⟨z, a, b⟩ := h.slot
        exact ⟨z, a, (List.getElem?_append_left (by omega)).trans b⟩
    | batch => obtain ⟨l, es, a, b⟩ := h; exact ⟨l, es, a, ⟨b.few, b.run, b.root, b.bits, b.left⟩⟩
    | places => exact h
    | went => obtain ⟨f, a, b, c⟩ := h; exact ⟨f, a, ⟨b.paid, b.legs⟩, c⟩
  · cases t with
    | entry => exact fun lt => h (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (by simpa [PanZk.Zkvm.SolanaSquared.Book.Port.sends] using lt)) fun e => ne (e ▸ a))
    | batch => exact h
    | places | went => exact h

/-- **The vault is frozen.** -/
theorem Rec.froze (r : Rec S K Q I V P Bs k x) : Rec S K Q I V ⟨{ P.v with frozen := true }, P.sent, P.window, P.gap⟩ Bs k x := by
  refine r.map (fun {t m} _ h => ?_) fun {t m} _ h => ?_
  · cases t with
    | entry => have h : EntryRec P x m := h; exact ⟨h.size, h.index, h.here, h.back, h.sum, h.slot, h.fresh⟩
    | batch => obtain ⟨l, es, a, b⟩ := h; exact ⟨l, es, a, ⟨b.few, b.run, b.root, b.bits, b.left⟩⟩
    | places => exact ⟨rfl, h.2⟩
    | went => obtain ⟨f, a, b, c⟩ := h; exact ⟨rfl, a, ⟨b.paid, b.legs⟩, c⟩
  · cases t with
    | entry => exact h
    | batch => exact h
    | places | went => exact h

/-- **An entry goes back**: another's record says what it said. -/
theorem Rec.reclaimed {i m : Nat} (ne : ¬ At S Q I V .entry i k) (r : Rec S K Q I V P Bs k x) :
    Rec S K Q I V ⟨{ P.v with reclaimed := i :: P.v.reclaimed, lamports := P.v.lamports - m }, P.sent, P.window, P.gap⟩ Bs k x := by
  refine r.map (fun {t m} a h => ?_) fun {t m} _ h => ?_
  · cases t with
    | entry =>
      have h : EntryRec P x m := h
      refine ⟨h.size, h.index, h.here, h.back, h.sum, h.slot, fun q => ?_⟩
      rcases List.mem_cons.1 q with rfl | q
      · exact ne a
      · exact h.fresh q
    | batch => obtain ⟨l, es, a, b⟩ := h; exact ⟨l, es, a, ⟨b.few, b.run, b.root, b.bits, b.left⟩⟩
    | places => exact h
    | went => obtain ⟨f, a, b, c⟩ := h; exact ⟨f, a, ⟨b.paid, b.legs⟩, c⟩
  · cases t with
    | entry => exact fun lt => (h lt).imp id (List.mem_cons_of_mem _)
    | batch => exact h
    | places | went => exact h

/-- **An exit is claimed**: another batch's record says what it said. -/
theorem Rec.claimed_ {s i m : Nat} {es : List Exit} (his : Bs[s]? = some es) (hi : i < es.length) (ne : ¬ At S Q I V .batch s k) (r : Rec S K Q I V P Bs k x) :
    Rec S K Q I V (claimedPort P (before Bs s + i) m) Bs k x := by
  refine r.map (fun {t m} a h => ?_) fun {t m} a h => ?_
  · cases t with
    | entry => have h : EntryRec P x m := h; exact ⟨h.size, h.index, h.here, h.back, h.sum, h.slot, h.fresh⟩
    | batch =>
      obtain ⟨l, fs, at_, b⟩ := h
      have off : ∀ j, j < fs.length → before Bs m + j ≠ before Bs s + i := fun j hj e => ne (before_apart at_ his hj hi e ▸ a)
      refine ⟨l, fs, at_, ⟨b.few, b.run, b.root, fun j hj => (b.bits j hj).trans ?_, ?_⟩⟩
      · show _ ↔ _ ∈ (before Bs s + i) :: P.v.claimed
        rw [List.mem_cons]; exact ⟨.inr, fun q => q.resolve_left (off j hj)⟩
      · obtain ⟨z, a, e⟩ := b.left
        exact ⟨z, a, e.trans (still_far _ _ fun j hj => off j (by simpa [flows] using hj)).symm⟩
    | places => exact h
    | went => obtain ⟨f, a, b, c⟩ := h; exact ⟨f, a, ⟨b.paid, b.legs⟩, c⟩
  · cases t with
    | entry => exact h
    | batch => 
      intro fs at_
      have off : ∀ j, j < fs.length → before Bs m + j ≠ before Bs s + i := fun j hj e => ne (before_apart at_ his hj hi e ▸ a)
      exact (still_far _ _ fun j hj => off j (by simpa [flows] using hj)).trans (h fs at_)
    | places | went => exact h

/-- **A batch settles**, while nothing has left the vault. -/
theorem Rec.settled {inbox now : Nat} {es : List Exit} {root : Dg} (live : P.v.frozen = false) (kp : Kept' P.v) (went : P.v.went = []) (ex : P.v.exits.length = before Bs Bs.length) (on : P.v.inbox ≤ inbox)
    (made : ¬ At S Q I V .batch Bs.length k ∨ amt (Life.flows es) = 0) (r : Rec S K Q I V P Bs k x) : Rec S K Q I V (Settle.settledPort P inbox es root now) (Bs ++ [es]) k x := by
  have none_ := (kp.live live).2
  refine r.map (fun {t m} a h => ?_) fun {t m} a h => ?_
  · cases t with
    | entry => have h : EntryRec P x m := h; exact ⟨h.size, h.index, h.here, h.back, h.sum, h.slot, h.fresh⟩
    | batch =>
      obtain ⟨l, fs, at_, b⟩ := h
      have lt := (List.getElem?_eq_some_iff.1 at_).1
      refine ⟨l, fs, (List.getElem?_append_left lt).trans at_, ?_⟩
      rw [before_append (Nat.le_of_lt lt)]
      refine ⟨b.few, fun j e he => ?_, b.root, b.bits, b.left⟩
      have := b.run j e he
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1).trans this
    | places => exact absurd (live.symm.trans h.1) (by decide)
    | went => exact absurd (live.symm.trans h.1) (by decide)
  · cases t with
    | entry => exact fun lt => (h lt).imp (Nat.lt_of_lt_of_le · on) id
    | batch => 
      intro fs at_
      rcases Nat.lt_trichotomy m Bs.length with lt | e | lt
      · rw [before_append (Nat.le_of_lt lt)]
        exact h fs ((List.getElem?_append_left lt).symm.trans at_)
      · subst e
        rcases made with no | z
        · exact absurd a no
        · obtain rfl : es = fs := by simpa using at_
          have := gone_still (Life.flows es) (before (Bs ++ [es]) Bs.length) P.v.claimed
          show still _ _ P.v.claimed = 0
          omega
      · rw [List.getElem?_eq_none (by simp; omega)] at at_; cases at_
    | places => exact fun q => by have := q.1; simp [placed, Settle.settledPort, none_] at this
    | went => exact fun _ => ⟨by show out P.v.escaped m = 0; rw [none_]; rfl, fun c => by show stand P.v.went m c = c; rw [went]; rfl⟩

/-- **An account of the last state is paid**: what is said of others, and of accounts of a key, stays. -/
theorem Rec.escaped_ {p n : Nat} (plain : ¬ KeyAt Q P.v.root p) (ne : ¬ At S Q I V .places p k) (r : Rec S K Q I V P Bs k x) : Rec S K Q I V (leftPort P p n) Bs k x := by
  have off : ∀ {m c}, KeyAt Q P.v.root m → out ((p, c) :: P.v.escaped) m = out P.v.escaped m := fun {m c} h => by
    have : p ≠ m := fun e => plain (e ▸ h)
    simp [out, this]
  refine r.map (fun {t m} a h => ?_) fun {t m} a h => ?_
  · cases t with
    | entry => have h : EntryRec P x m := h; exact ⟨h.size, h.index, h.here, h.back, h.sum, h.slot, h.fresh⟩
    | batch => obtain ⟨l, es, a, b⟩ := h; exact ⟨l, es, a, ⟨b.few, b.run, b.root, b.bits, b.left⟩⟩
    | places => exact ⟨h.1, h.2.1, List.mem_cons_of_mem _ h.2.2.1, h.2.2.2⟩
    | went => obtain ⟨f, a, b, c⟩ := h; exact ⟨f, a, ⟨fun z hz => (b.paid z hz).trans (off c).symm, b.legs⟩, c⟩
  · cases t with
    | entry => exact h
    | batch => exact h
    | places => exact fun q => h ⟨(List.mem_cons.1 q.1).resolve_left fun (e : m = p) => ne (e ▸ a), q.2⟩
    | went => exact fun c => ⟨(off c).trans (h c).1, (h c).2⟩

theorem out_off {m : Nat} {l : List (Nat × Nat)} : ∀ {ds : List (Nat × Nat)}, (∀ d ∈ ds, d.1 ≠ m) → out (ds ++ l) m = out l m
  | [], _ => rfl
  | d :: ds, h => by
    simp only [List.cons_append, out, h d List.mem_cons_self, ite_false, Nat.zero_add]
    exact out_off fun e he => h e (List.mem_cons_of_mem _ he)

/-- **An account comes home**: of itself, whose number is `p`, and of the instance that it was in, more is said now; of nothing else. -/
theorem Rec.homed {p n : Nat} {ds : List (Nat × Nat)} {sh : List (Nat × Dg)} (plain : ¬ KeyAt Q P.v.root p) (at_ : ∀ d ∈ ds, d.1 = p ∨ KeyAt Q P.v.root d.1 ∧ ¬ At S Q I V .went d.1 k)
    (ne : ¬ At S Q I V .places p k) (r : Rec S K Q I V P Bs k x) : Rec S K Q I V (homePort P ds sh n) Bs k x := by
  have off : ∀ {m}, At S Q I V .went m k → KeyAt Q P.v.root m → out (ds ++ P.v.escaped) m = out P.v.escaped m := fun {m} a h => out_off fun d hd e => by
    rcases at_ d hd with q | ⟨-, q⟩
    · exact plain (q ▸ e ▸ h)
    · exact q (e ▸ a)
  have old : ∀ {m : Nat}, m ≠ p → paidAt Q (homePort P ds sh n).v m → paidAt Q P.v m := fun {m} hm q => by
    refine ⟨?_, q.2⟩
    have q1 : m ∈ (ds ++ P.v.escaped).map (·.1) := q.1
    rw [List.map_append] at q1
    rcases List.mem_append.1 q1 with q1 | q1
    · obtain ⟨d, hd, e⟩ := List.mem_map.1 q1
      rcases at_ d hd with e' | ⟨key, -⟩
      · exact absurd (by rw [← e, ← e']) hm
      · exact absurd (e ▸ key) q.2
    · exact q1
  have more : ∀ {m : Nat}, paidAt Q P.v m → paidAt Q (homePort P ds sh n).v m := fun q => ⟨by
    show _ ∈ (ds ++ P.v.escaped).map (·.1)
    rw [List.map_append]; exact List.mem_append_right _ q.1, q.2⟩
  refine r.map (fun {t m} a h => ?_) fun {t m} a h => ?_
  · cases t with
    | entry => have h : EntryRec P x m := h; exact ⟨h.size, h.index, h.here, h.back, h.sum, h.slot, h.fresh⟩
    | batch => obtain ⟨l, es, a, b⟩ := h; exact ⟨l, es, a, ⟨b.few, b.run, b.root, b.bits, b.left⟩⟩
    | places => exact ⟨h.1, h.2.1, more h.2.2⟩
    | went => obtain ⟨f, l, b, c⟩ := h; exact ⟨f, l, ⟨fun z hz => (b.paid z hz).trans (off a c).symm, b.legs⟩, c⟩
  · cases t with
    | entry => exact h
    | batch => exact h
    | places => exact fun q => h (old (fun e => ne (e ▸ a)) q)
    | went => exact fun c => ⟨(off a c).trans (h c).1, (h c).2⟩

end
#assert_std_axioms Acc.Like.entry bytes_like dg_like Rec.like Rec.sent Rec.froze Rec.reclaimed Rec.claimed_ Rec.settled Rec.escaped_ Rec.homed
end SolanaLift.Vault
