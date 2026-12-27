-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Accounts

/-!
# What a run did to each account that it was given

`Did` is all that anybody else's books have to know of a handler's run, of one account: it is as it was and has no less, or nothing was in it (`left`); it was this program's under a name, and still is or is
nobody's now (`kept`); it was nobody's and was made under a name (`made`); of these two a vault's record has no less than it had, and one that was made has lamports; or it was given to this program, or by it, and has no data (`given`, `back`); or it became a check (`check`), or an account of claims, or was one
(`claims`), and only an instruction of those does that; or it is another program's and was, as a token account that a call changed (`others`).
A name of a vault's record comes with the vault: `AtName`.

`foot_after` reads that off the last state of a handler, for all accounts of the transaction, by a check that is decided (`tidy`). `Setting` is what the runtime does for a run.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

def vaultTag_ : UInt64 := Kit.word "SSQVAULT"

/-- The instruction that runs is one of those on an account of claims. -/
def ByClaims (g : GuestMem) : Prop := ∃ x ∈ Shown.handled, wd g tagAt = some (.ofNat x.1)

/-- The runtime tells no other slot than this one. -/
def Tells (S : Runtime) (now : Nat) : Prop := ∀ t, Clock S t → t = now

section
variable (S : Runtime) (Q : Asked) (T : Acc → Prop) (I V k : Dg)

/-- A record with the name `u` at the address `k` is the vault `V`, or one of its records at the address of a number. -/
structure AtName (u : UInt64) : Prop where
  vault : u = vaultTag_ → k = V
  record : ∀ t : Kind, u = Kit.word t.tag → ∃ n, At S Q I V t n k
  /-- And it is not that of an account of claims. -/
  plain : u ≠ Settle.claimsTag

def Funded (x : Acc) : Prop := ∃ n, x.hw aLamports = some n ∧ n ≠ 0
/-- `y` has no fewer lamports than `x`. -/
def NoLess (x y : Acc) : Prop := ∃ m n, x.hw aLamports = some m ∧ y.hw aLamports = some n ∧ m.toNat ≤ n.toNat

/-- What became of the account `x` with the address `k`; `T`: it was told some exits. -/
inductive Did (x y : Acc) : Prop where
  | left (like : x.Like y) (more : x.len ≠ 0 → NoLess x y)
  | kept (u : UInt64) (own : x.own I) (tag : x.w 0 = some u) (here : AtName S Q I V k u) (told : u = Settle.checkTag → T x → y.own I → T y)
      (after : u ≠ vaultTag_ ∧ y.nobodys ∨ y.own I ∧ y.w 0 = some u ∧ (u = vaultTag_ → y.len = x.len) ∧ ∀ t : Kind, u = Kit.word t.tag → NoLess x y)
  | made (u : UInt64) (no : x.nobodys) (own : y.own I) (tag : y.w 0 = some u) (here : AtName S Q I V k u) (other : u ≠ Settle.checkTag) (paid : ∀ t : Kind, u = Kit.word t.tag → Priced S → Funded y)
  | given (signed : ∃ s, x.g.load .b1 (.ofNat (x.a + aSigner)) = some s ∧ s ≠ 0) (none_ : y.len = 0)
  | back (own : x.own I) (none_ : x.len = 0) (after : y.nobodys ∨ y.len = 0)
  | check (own : x.own I) (zero : x.w 0 = some 0) (own' : y.own I) (tag : y.w 0 = some Settle.checkTag) (told : T y)
  | claims (by_ : ByClaims x.g) (own : x.own I) (was : x.w 0 = some 0 ∨ x.w 0 = some Settle.claimsTag) (after : y.nobodys ∨ y.own I ∧ y.w 0 = some Settle.claimsTag)
  | others (no : ¬ x.own I) (some_ : ¬ x.nobodys) (still : ¬ y.own I)
end

/-- What the runtime does for a run from `g` to `g'`; the vault is account `v`. -/
structure Setting (S : Runtime) (Q : Asked) (g g' : GuestMem) (c : Nat) (A : Nat → Nat) (D l v : Nat) : Prop where
  whole : Whole g D l
  keys : ∀ i j, i < c → j < c → keyOf_ g A i = keyOf_ g A j → A i = A j
  addresses : Addresses S Q (progOf g D l) (keyOf_ g A v)
  /-- An account made at one of the vault's addresses has the name that the address is of: no other name and seeds have that address. -/
  made : ∀ i, i < c → (Acc.mk g (A i)).nobodys → (Acc.mk g' (A i)).own (progOf g D l) → ∀ {t : Kind} {n : Nat}, At S Q (progOf g D l) (keyOf_ g A v) t n (keyOf_ g A i) → (Acc.mk g' (A i)).w 0 = some (Kit.word t.tag)
  /-- The ledger's hash was asked of whatever the input can open: the blocks of an opening at any place of it, of a state that took in as many entries as a word of the input says. -/
  asked : ∀ o p y, input ≤ o → o < 2 ^ 41 → input ≤ p → wd g p = some y → ∀ b ∈ openBlocks g o y.toNat, Q b.1 b.2
  /-- Nobody signs for the address of a record: only the program could, and it calls nobody that comes back to it. -/
  signs : ∀ i, i < c → ∀ s, g.load .b1 (.ofNat (A i + aSigner)) = some s → s ≠ 0 → ∀ {t : Kind} {n : Nat}, ¬ At S Q (progOf g D l) (keyOf_ g A v) t n (keyOf_ g A i)

section
variable {S : Runtime} {T : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g g' : GuestMem} {c D l v : Nat} {A L : Nat → Nat} {who : Nat → Nat} {ε : Env} {U : List Nat}

/-- **What a run did to every account of its transaction**, by the vault that is account `v`. -/
def Foot (S : Runtime) (Q : Asked) (T : Acc → Prop) (g g' : GuestMem) (c : Nat) (A : Nat → Nat) (D l v : Nat) : Prop :=
  ∀ i, i < c → Did S Q T (progOf g D l) (keyOf_ g A v) (keyOf_ g A i) ⟨g, A i⟩ ⟨g', A i⟩

/-! ## The names -/

def kinds : List Kind := [.entry, .batch, .places, .went]
/-- The names of this program's records that are at none of a vault's numbered addresses. -/
def otherNames : List UInt64 := [vaultTag_, Settle.checkTag, shellTag, Stakers.stakerTag, Stakers.pageTag]
/-- Those that a handler makes at such an address. -/
def strangeNames : List UInt64 := [Kit.word "JSP2REV1", shellTag, Kit.word "SSQMOVER", Kit.word "SSQPRGRC", Stakers.stakerTag, Stakers.pageTag]

theorem kinds_all (t : Kind) : t ∈ kinds := by cases t <;> simp [kinds]
theorem names_check : (kinds.all fun t => (0 :: otherNames ++ strangeNames).all fun u => Kit.word t.tag != u) = true := by decide +kernel
theorem tags_check : (kinds.all fun t => kinds.all fun u => decide (t = u) || Kit.word t.tag != Kit.word u.tag) = true := by decide +kernel
theorem names_apart (t : Kind) (u : UInt64) (h : u ∈ 0 :: otherNames ++ strangeNames) : Kit.word t.tag ≠ u := bne_iff_ne.1 (List.all_eq_true.mp (List.all_eq_true.mp names_check t (kinds_all t)) u h)
theorem tags_apart (t u : Kind) (e : Kit.word t.tag = Kit.word u.tag) : t = u := by
  rcases Bool.or_eq_true_iff.1 (List.all_eq_true.mp (List.all_eq_true.mp tags_check t (kinds_all t)) u (kinds_all u)) with h | h
  · exact of_decide_eq_true h
  · exact absurd e (bne_iff_ne.1 h)
theorem others_apart : vaultTag_ ≠ Settle.checkTag ∧ vaultTag_ ≠ shellTag ∧ Settle.checkTag ≠ shellTag ∧ Kit.word "JSP2REV1" ≠ vaultTag_ ∧ Kit.word "JSP2REV1" ≠ Settle.checkTag ∧ Kit.word "SSQMOVER" ≠ vaultTag_ ∧ Kit.word "SSQMOVER" ≠ Settle.checkTag ∧ Kit.word "SSQPRGRC" ≠ vaultTag_ ∧ Kit.word "SSQPRGRC" ≠ Settle.checkTag := by decide +kernel

theorem claims_apart : Settle.claimsTag ≠ vaultTag_ ∧ Settle.claimsTag ≠ Settle.checkTag := by decide +kernel
theorem claims_check : (0 :: otherNames ++ strangeNames).all (· != Settle.claimsTag) = true ∧ (kinds.all fun t => Kit.word t.tag != Settle.claimsTag) = true := by decide +kernel
theorem claims_kind (t : Kind) : Kit.word t.tag ≠ Settle.claimsTag := bne_iff_ne.1 (List.all_eq_true.mp claims_check.2 t (kinds_all t))
theorem claims_other {u : UInt64} (h : u ∈ 0 :: otherNames ++ strangeNames) : u ≠ Settle.claimsTag := bne_iff_ne.1 (List.all_eq_true.mp claims_check.1 u h)

/-- Such a name is of no kind of record. -/
theorem unkind {p : Kind → Prop} {u : UInt64} (h : u ∈ 0 :: otherNames ++ strangeNames) (t : Kind) (e : u = Kit.word t.tag) : p t := absurd e.symm (names_apart t u h)

/-- What a handler makes under such a name is no vault and no check. -/
theorem strange_check : (strangeNames.all fun u => u != vaultTag_ && u != Settle.checkTag) = true := by decide +kernel
theorem strange_apart (u : UInt64) (h : u ∈ strangeNames) : u ≠ vaultTag_ ∧ u ≠ Settle.checkTag := by
  have := List.all_eq_true.mp strange_check u h
  simpa only [Bool.and_eq_true, bne_iff_ne] using this

/-- The name of a kind of record, and where that is. -/
theorem AtName.kind {I V k : Dg} {t : Kind} {n : Nat} (h : At S Q I V t n k) : AtName S Q I V k (Kit.word t.tag) :=
  ⟨fun e => absurd e (names_apart t _ (by simp [otherNames])), fun u e => by obtain rfl := tags_apart t u e; exact ⟨n, h⟩, claims_kind t⟩
theorem AtName.other {I V k : Dg} {u : UInt64} (h : u ∈ 0 :: otherNames ++ strangeNames) (ne : u ≠ vaultTag_) : AtName S Q I V k u :=
  ⟨fun e => absurd e ne, fun t e => absurd e.symm (names_apart t u h), claims_other h⟩
theorem AtName.vault_ {I V : Dg} : AtName S Q I V V vaultTag_ := ⟨fun _ => rfl, fun t e => absurd e.symm (names_apart t _ (by simp [otherNames])), claims_apart.1.symm⟩

/-! ## Lamports that are no fewer -/

/-- The word is what the account in place `r` had, and more. -/
def rises (r : Nat) (fs : List (List Fact)) : V → Bool
  | .old .b8 q o => q == r && o == aLamports
  | .bin .add x y => rises r fs x && decide ([(⟨.le, y, .bin .sub most x, true⟩ : Fact)] ∈ fs)
  | _ => false

theorem rises_more {s : Sym} {m : GuestMem} (H : Holds ε U s m) {r : Nat} : ∀ {x : V}, rises r s.facts x = true → ((V.old .b8 r aLamports).val ε).toNat ≤ (x.val ε).toNat
  | .old w q o, h => by
    unfold rises at h
    split at h <;> simp_all
  | .bin op x y, h => by
    unfold rises at h
    split at h
    · cases ‹V.bin op x y = _›
    · rename_i x' y' e
      cases e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := rises_more H h.1
      have f := H.fact h.2
      simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at f
      have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
      have := (x.val ε).toNat_lt; have := (y.val ε).toNat_lt
      rw [show (V.bin .sub most x).val ε = 0xffffffffffffffff - x.val ε from rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at f
      show _ ≤ (x.val ε + y.val ε).toNat
      rw [UInt64.toNat_add]; omega
    · cases h
  | .lit _, h => by simp [rises] at h
  | .ptr _ _, h => by simp [rises] at h
  | .new _, h => by simp [rises] at h
  | .low _ _, h => by simp [rises] at h

/-- The account had no data. -/
def bare (r : Nat) (o : Trail) : Bool := ([⟨.eq, .old .b8 r aLen, .lit 0, true⟩] : List Fact) ∈ o.at_.sym.facts
/-- It is as it was, and has no less, or had no data. -/
def plain (U : List Nat) (r : Nat) (o : Trail) : Bool :=
  tame U r o.at_.sym.cells && (bare r o || match Sym.look .b8 r aLamports o.at_.sym.cells with | some x => rises r o.at_.sym.facts x | none => false)

/-- Its owner and its first word are what they were. -/
def headKept (r : Nat) (o : Trail) : Bool :=
  (List.range 4).all (fun j => Sym.look .b8 r (aOwner + 8 * j) o.at_.sym.cells = some (.old .b8 r (aOwner + 8 * j))) && Sym.look .b8 r (aData + 0) o.at_.sym.cells = some (.old .b8 r (aData + 0))
def lenKept (r : Nat) (o : Trail) : Bool := Sym.look .b8 r aLen o.at_.sym.cells = some (.old .b8 r aLen)

/-- The account in place `r` was made by the event `e`, under this program. -/
def ownBy (r : Nat) (e : Ev) (o : Trail) : Bool :=
  (match e.act with
    | .create p t _ _ | .grow p t _ _ => t = r && e.notes = createNotes p r
    | _ => false) &&
  (List.range 4).all fun j => Sym.look .b8 rProg (8 * j) e.cells = some (.old .b8 rProg (8 * j)) && Sym.look .b8 r (aOwner + 8 * j) e.cells = some (.old .b8 r (aOwner + 8 * j)) &&
    Sym.look .b8 r (aOwner + 8 * j) o.at_.sym.cells = some (.new (e.given + 3 + j))
/-- It was made so, and has the lamports that it was made with. -/
def fundedBy (r : Nat) (o : Trail) : Bool := o.evs.any fun e => Sym.look .b8 r aLamports o.at_.sym.cells = some (.new e.given) && ownBy r e o
theorem fundedBy_own {r : Nat} {o : Trail} (h : fundedBy r o = true) : (o.evs.any fun e => ownBy r e o) = true := by
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true] at h
  exact List.any_eq_true.2 ⟨e, he, h.2⟩
/-- It has the lamports that it had. -/
def lamKept (r : Nat) (o : Trail) : Bool := Sym.look .b8 r aLamports o.at_.sym.cells = some (.old .b8 r aLamports)
/-- And under a name that no vault's address is of. -/
def strange (r : Nat) (o : Trail) : Bool := (o.evs.any fun e => ownBy r e o) && match Sym.look .b8 r (aData + 0) o.at_.sym.cells with | some (.lit u) => strangeNames.contains u | _ => false

/-- Its owner is what it was, and was another program. -/
def alien (r : Nat) (o : Trail) : Bool :=
  (List.range 4).all (fun j => Sym.look .b8 r (aOwner + 8 * j) o.at_.sym.cells = some (.old .b8 r (aOwner + 8 * j))) &&
  decide (((List.range 4).map fun j => (⟨.ne, .old .b8 r (aOwner + 8 * j), .old .b8 rProg (8 * j), true⟩ : Fact)) ∈ o.at_.sym.facts) &&
  decide (((List.range 4).map fun j => (⟨.ne, .old .b8 r (aOwner + 8 * j), .lit 0, true⟩ : Fact)) ∈ o.at_.sym.facts)
/-- The vault itself, in place `v`, or a shell; or an account of another program. -/
def familiar (v r : Nat) (o : Trail) : Bool := (r == v && named r vaultTag_ o && headKept r o && lenKept r o) || (named r shellTag o && (headKept r o || gone_ r o)) || alien r o

/-- **What is asked of each state that a handler comes to**, of the accounts that it writes: `spec` are those that it says more of itself. -/
def tidy (v : Nat) (Ks : List Nat) (who : Nat → Nat) (spec : Nat → Trail → Bool) (o : Trail) : Bool :=
  housed (regionsOf Ks who) o.at_.sym.cells && Ks.all fun i => who i != i || plain (regionsOf Ks who) (i + 1) o || (familiar v (i + 1) o || strange (i + 1) o || spec (i + 1) o)

/-! ## What the checks say -/

/-- An account of the transaction, and what a state says of it. -/
structure Place (ε : Env) (U : List Nat) (g : GuestMem) (A : Nat → Nat) (D l c j : Nat) : Prop where
  lt : j < c
  few : j < 32
  there : j + 1 ∈ U
  start : ε.g0 = g
  base : ε.base (j + 1) = A j
  prog : ε.base rProg = D + l

theorem Place.at_ (p : Place ε U g A D l c v) (o : Nat) : ε.at_ (v + 1) o = .ofNat (A v + o) := congrArg (fun a => UInt64.ofNat (a + o)) p.base
theorem Place.atp (p : Place ε U g A D l c v) (o : Nat) : ε.at_ rProg o = .ofNat (D + l + o) := congrArg (fun a => UInt64.ofNat (a + o)) p.prog
theorem Place.room (p : Place ε U g A D l c v) : room (v + 1) = 10328 := by
  have := p.few; unfold SolanaLift.Vault.room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl

/-- A word of the account after a run, or on the way. -/
theorem Place.word (p : Place ε U g A D l c v) (W : Whole g D l) (B : Began g0 g c A L D l) {s : Sym} {m : GuestMem} (H : Holds ε U s m) {o : Nat} {u : V} (ho : o + 8 ≤ 10328)
    (hl : Sym.look .b8 (v + 1) o s.cells = some u) : wd m (A v + o) = some (u.val ε) := by
  obtain ⟨x, hx⟩ := W.there B p.lt (o := o) ho
  have := H.field (w := .b8) p.there (by rw [p.room]; exact ho) hl (y := x) (by rw [p.start, p.at_]; exact hx)
  rwa [p.at_] at this
theorem Place.old (p : Place ε U g A D l c v) (W : Whole g D l) (B : Began g0 g c A L D l) {o : Nat} (ho : o + 8 ≤ 10328) : wd g (A v + o) = some ((V.old .b8 (v + 1) o).val ε) := by
  obtain ⟨x, hx⟩ := W.there B p.lt (o := o) ho
  rw [hx]; show _ = some ((ε.g0.load _ (ε.at_ _ _)).getD 0)
  rw [p.start, p.at_, show g.load .b8 _ = _ from hx]; rfl
/-- One that was not written, or put back. -/
theorem Place.same (p : Place ε U g A D l c v) (W : Whole g D l) (B : Began g0 g c A L D l) {s : Sym} {m : GuestMem} (H : Holds ε U s m) {o : Nat} (ho : o + 8 ≤ 10328)
    (hl : Sym.look .b8 (v + 1) o s.cells = some (.old .b8 (v + 1) o)) : wd m (A v + o) = wd g (A v + o) := (p.word W B H ho hl).trans (p.old W B ho).symm

theorem placeIn (B : Began g0 g c A L D l) (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) {Ks : List Nat} {j : Nat} (hj : j < c) (m : j ∈ Ks) (w : who j = j) : Place ε (regionsOf Ks who) g A D l c j := by
  have few := B.walked.few
  exact ⟨hj, by omega, mem_regionsOf.2 (.inr (.inr (.inr ⟨j, m, w, rfl⟩))), e0, by rw [eb]; exact base_acct (by omega), by rw [eb]; rfl⟩

section
variable {o : Trail} (W : Whole g D l) (B : Began g0 g c A L D l) (H : Holds ε U o.at_.sym g') {j : Nat} (p : Place ε U g A D l c j)
include W B H p

theorem headKept_ok (h : headKept (j + 1) o = true) (own : (Acc.mk g (A j)).own (progOf g D l)) {u : UInt64} (tag : (Acc.mk g (A j)).w 0 = some u) :
    (Acc.mk g' (A j)).own (progOf g D l) ∧ (Acc.mk g' (A j)).w 0 = some u := by
  simp only [headKept, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨y, a, b⟩ := own
  exact ⟨⟨y, fun i hi => (p.same W B H (by simp only [aOwner]; omega) (h.1 i hi)).trans (a i hi), b⟩, (p.same W B H (by decide) h.2).trans tag⟩

omit W B H p in
theorem ne_clause {U' : List Nat} (H : Holds ε U' o.at_.sym g') {a b : Nat → V} (h : ((List.range 4).map fun j => (⟨.ne, a j, b j, true⟩ : Fact)) ∈ o.at_.sym.facts) : ∃ i, i < 4 ∧ (a i).val ε ≠ (b i).val ε := by
  obtain ⟨f, hf, q⟩ := H.facts _ h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
  exact ⟨i, List.mem_range.1 hi, by simpa [Fact.holds, evalJcc64] using q⟩

/-- **Another program's account is none of this one's**, before the run and after it, nor was it nobody's. -/
theorem alien_ok (h : alien (j + 1) o = true) : ¬ (Acc.mk g (A j)).own (progOf g D l) ∧ ¬ (Acc.mk g (A j)).nobodys ∧ ¬ (Acc.mk g' (A j)).own (progOf g D l) := by
  simp only [alien, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have ow : ∀ {i}, i < 4 → aOwner + 8 * i + 8 ≤ 10328 := fun hi => by simp only [aOwner]; omega
  have no : ¬ (Acc.mk g (A j)).own (progOf g D l) := fun q => by
    obtain ⟨i, hi, n⟩ := ne_clause H h2
    obtain ⟨y, hy⟩ := W.prog B hi
    have e1 := p.old W B (ow hi)
    refine n (((own_iff W B p.lt).1 q i hi _ e1 y hy).trans ?_)
    show y = (ε.g0.load .b8 (ε.at_ rProg (8 * i))).getD 0
    rw [p.start, p.atp, show g.load .b8 _ = _ from hy]; rfl
  refine ⟨no, fun q => ?_, fun ⟨y, a, b⟩ => no ⟨y, fun i hi => (p.same W B H (ow hi) (h1 i hi)).symm.trans (a i hi), b⟩⟩
  obtain ⟨i, hi, n⟩ := ne_clause H h3
  exact n (Option.some.inj ((p.old W B (ow hi)).symm.trans (q i hi)))

theorem lenKept_ok (h : lenKept (j + 1) o = true) : (Acc.mk g' (A j)).len = (Acc.mk g (A j)).len := by
  unfold Acc.len Acc.hw; rw [p.same W B H (by decide) (of_decide_eq_true h)]

theorem lamKept_ok (h : lamKept (j + 1) o = true) : NoLess ⟨g, A j⟩ ⟨g', A j⟩ := by
  obtain ⟨x, hx⟩ := W.there B p.lt (o := aLamports) (by decide)
  exact ⟨x, x, hx, (p.same W B H (by decide) (of_decide_eq_true h)).trans hx, Nat.le_refl _⟩

omit W B H in
/-- What the event did that made it. -/
theorem ownBy_made (evs : ∀ e ∈ o.evs, e.holds S ε U) {e : Ev} (he : e ∈ o.evs) (h : ownBy (j + 1) e o = true) : ∃ ge me q ks sz, Holds ε U ⟨e.cells, [], e.given⟩ ge ∧ Created S (ε.base q) (A j) (D + l) ks sz ge me ∧
    e.notes = createNotes q (j + 1) ∧ ∀ i r p, e.notes[i]? = some (r, p) → ε.gave (e.given + i) = (me.load .b8 (ε.at_ r p)).getD 0 := by
  simp only [ownBy, Bool.and_eq_true] at h
  have act := h.1
  obtain ⟨ge, me, He, does, gave⟩ := evs e he
  cases ea : e.act with
  | create q t ks n =>
    rw [ea] at act does; simp only [Bool.and_eq_true, decide_eq_true_eq] at act; obtain ⟨rfl, nt⟩ := act
    have cr : Created S (ε.base q) (ε.base (j + 1)) (ε.base rProg) ks n ge me := does
    rw [p.base, p.prog] at cr; exact ⟨ge, me, q, ks, n, He, cr, nt, gave⟩
  | grow q t ks n =>
    rw [ea] at act does; simp only [Bool.and_eq_true, decide_eq_true_eq] at act; obtain ⟨rfl, nt⟩ := act; obtain ⟨sz, -, -, cr⟩ := does
    rw [p.base, p.prog] at cr; exact ⟨ge, me, q, ks, sz, He, cr, nt, gave⟩
  | permute | count | piece => rw [ea] at act; cases act

/-- **It has lamports**, where a byte costs some. -/
theorem fundedBy_ok (evs : ∀ e ∈ o.evs, e.holds S ε U) (h : fundedBy (j + 1) o = true) (P : Priced S) : Funded ⟨g', A j⟩ := by
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ge, me, q, ks, sz, -, cr, nts, gave⟩ := ownBy_made p evs he h.2
  obtain ⟨z, hz, nz⟩ := cr.funds P
  refine ⟨z, (p.word W B H (o := aLamports) (by decide) h.1).trans (congrArg some ?_), nz⟩
  show ε.gave e.given = z
  have := gave 0 (j + 1) aLamports (by rw [nts]; rfl)
  rw [Nat.add_zero, p.at_, show me.load .b8 _ = _ from hz] at this
  exact this

/-- **An account that was made is this program's**, and was nobody's. -/
theorem made_own (hP : rProg ∈ U) (evs : ∀ e ∈ o.evs, e.holds S ε U) (h : (o.evs.any fun e => ownBy (j + 1) e o) = true) : (Acc.mk g (A j)).nobodys ∧ (Acc.mk g' (A j)).own (progOf g D l) := by
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
  obtain ⟨ge, me, q, ks, sz, He, cr, nts, gave⟩ := ownBy_made p evs he h
  simp only [ownBy, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨-, k⟩ := h
  have ow : ∀ {i}, i < 4 → aOwner + 8 * i + 8 ≤ 10328 := fun hi => by simp only [aOwner]; omega
  refine ⟨fun i hi => ((p.same W B He (ow hi) (k i hi).1.2).symm.trans (cr.nobody i hi)), ?_⟩
  have ch : ∀ i, ∃ x, i < 4 → wd g (D + l + 8 * i) = some x ∧ wd g' (A j + (aOwner + 8 * i)) = some x := fun i => by
    by_cases hi : i < 4
    · obtain ⟨x, hx⟩ := W.prog B hi
      have pg : wd ge (D + l + 8 * i) = some x := by
        have := He.field (w := .b8) (r := rProg) hP (by show 8 * i + 8 ≤ 65536; omega) (k i hi).1.1 (y := x) (by rw [p.start, p.atp]; exact hx)
        rw [p.atp] at this
        exact this.trans (congrArg some (by show (ε.g0.load _ (ε.at_ _ _)).getD 0 = x; rw [p.start, p.atp, show g.load .b8 _ = _ from hx]; rfl))
      have nw := cr.now.owner i hi
      rw [pg] at nw
      refine ⟨x, fun _ => ⟨hx, (p.word W B H (ow hi) (k i hi).2).trans (congrArg some ?_)⟩⟩
      show ε.gave (e.given + 3 + i) = x
      rw [Nat.add_assoc, gave (3 + i) (j + 1) (aOwner + 8 * i) (by rw [nts]; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl), p.at_, show me.load .b8 _ = _ from nw]; rfl
    · exact ⟨0, fun z => absurd z hi⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice ch
  exact ⟨f, fun i hi => (hf i hi).2, (dgOf_load B.flat fun i hi => by rw [← UInt64.ofNat_add]; exact (hf i hi).1).symm⟩

theorem strange_ok (hP : rProg ∈ U) (evs : ∀ e ∈ o.evs, e.holds S ε U) (h : strange (j + 1) o = true) :
    (Acc.mk g (A j)).nobodys ∧ (Acc.mk g' (A j)).own (progOf g D l) ∧ ∃ u ∈ strangeNames, (Acc.mk g' (A j)).w 0 = some u := by
  simp only [strange, Bool.and_eq_true] at h
  obtain ⟨m, t⟩ := h
  obtain ⟨a, b⟩ := made_own W B H p hP evs m
  split at t
  · rename_i u e
    exact ⟨a, b, u, List.contains_iff_mem.1 t, p.word W B H (o := aData + 0) (by decide) e⟩
  · cases t

/-- As it was, and no less in it. -/
theorem plain_more (h : (bare (j + 1) o || match Sym.look .b8 (j + 1) aLamports o.at_.sym.cells with | some x => rises (j + 1) o.at_.sym.facts x | none => false) = true) (nz : (Acc.mk g (A j)).len ≠ 0) :
    ∃ m n, (Acc.mk g (A j)).hw aLamports = some m ∧ (Acc.mk g' (A j)).hw aLamports = some n ∧ m.toNat ≤ n.toNat := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exfalso
    have f := H.fact (of_decide_eq_true h)
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
    apply nz
    unfold Acc.len Acc.hw
    rw [p.old W B (o := aLen) (by decide), f]; rfl
  · split at h
    · rename_i x e
      exact ⟨_, _, p.old W B (by decide), p.word W B H (by decide) e, rises_more H h⟩
    · cases h
end

/-- **An account that such a run was not given to write has the lamports that it had.** -/
theorem beside_lam (B : Began g0 g c A L D l) {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) {i : Nat} (hi : i < c) (apart : ∀ q ∈ U, ε.base q + ε.ext q ≤ A i ∨ A i + aData + L i + growth ≤ ε.base q)
    (h : housed U o.at_.sym.cells = true) : wd g' (A i + aLamports) = wd g (A i + aLamports) := by
  have s := B.small hi
  have K := H.frame
  rw [e0] at K
  have am : aLamports = 72 := rfl
  have ad : aData = 88 := rfl
  refine K.wd B.flat (by omega) fun w hw => ?_
  obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hw
  have ok := List.all_eq_true.mp h cl hc
  have far : ∀ {q p n : Nat}, U.contains q = true → p + n ≤ room q → (A i + aData + L i + growth ≤ ε.base q + p ∨ ε.base q + p + n ≤ A i) := fun {q p n} hq hp => by
    have := apart q (List.contains_iff_mem.1 hq); have := H.lay.wide _ (List.contains_iff_mem.1 hq); omega
  cases cl with
  | word w q p v => simp only [Cell.tame, Bool.and_eq_true, decide_eq_true_eq] at ok; have := far ok.1.1 ok.1.2; simp only [Cell.range]; omega
  | gone q p n => simp only [Cell.tame, Bool.and_eq_true, decide_eq_true_eq] at ok; have := far ok.1.1 ok.1.2; simp only [Cell.range]; omega
  | tail q p =>
    simp only [Cell.tame, Bool.and_eq_true, decide_eq_true_eq] at ok
    have := H.lay.wide _ (List.contains_iff_mem.1 ok.1.1); have := apart q (List.contains_iff_mem.1 ok.1.1)
    simp only [Cell.range]; omega

/-- **What a run did to all the accounts of its transaction**, by the last state it came to. Of those that `spec` names, `h` says what was done. -/
theorem foot_after (B : Began g0 g c A L D l) (W : Whole g D l) {Ks : List Nat} (lt : ∀ i ∈ Ks, i < c) (q : SameOf Ks A who) {o : Trail} (H : Holds ε (regionsOf Ks who) o.at_.sym g') (e0 : ε.g0 = g)
    (eb : ε.base = baseOf A D l) (ex : ε.ext = extOf L) (evs : ∀ e ∈ o.evs, e.holds S ε (regionsOf Ks who)) {v : Nat} (hv : v ∈ Ks) {spec : Nat → Trail → Bool} (t : tidy (who v + 1) Ks who spec o = true)
    (h : ∀ j ∈ Ks, who j = j → spec (j + 1) o = true → Did S Q T (progOf g D l) (keyOf_ g A v) (keyOf_ g A j) ⟨g, A j⟩ ⟨g', A j⟩) : Foot S Q T g g' c A D l v := fun i hi => by
  have few := B.walked.few
  simp only [tidy, Bool.and_eq_true] at t
  have hP : rProg ∈ regionsOf Ks who := mem_regionsOf.2 (.inr (.inr (.inl rfl)))
  have tt : ∀ j ∈ Ks, who j = j → plain (regionsOf Ks who) (j + 1) o = true ∨ (familiar (who v + 1) (j + 1) o || strange (j + 1) o || spec (j + 1) o) = true := fun j hj wj => by
    have := List.all_eq_true.mp t.2 j hj
    simpa only [Bool.or_eq_true, bne_iff_ne, wj, ne_eq, not_true, false_or] using this
  have t2 : (Ks.all fun i => who i != i || tame (regionsOf Ks who) (i + 1) o.at_.sym.cells || (familiar (who v + 1) (i + 1) o || strange (i + 1) o || spec (i + 1) o)) = true := List.all_eq_true.mpr fun j hj => by
    by_cases wj : who j = j
    · rcases tt j hj wj with h | h
      · simp only [plain, Bool.and_eq_true] at h; simp [h.1]
      · rw [Bool.or_eq_true]; exact .inr h
    · simp [wj]
  -- One of `Ks`, by its first number.
  have one : ∀ j ∈ Ks, who j = j → Did S Q T (progOf g D l) (keyOf_ g A v) (keyOf_ g A j) ⟨g, A j⟩ ⟨g', A j⟩ := fun j hj wj => by
    have p := placeIn (who := who) B e0 eb (lt j hj) hj wj
    rcases tt j hj wj with s | s
    · simp only [plain, Bool.and_eq_true] at s
      have like : (Acc.mk g (A j)).Like (Acc.mk g' (A j)) := by
        refine tame_like B H e0 (lt j hj) (r := j + 1) (.inr p.base) (fun q' hq' ne => ?_) s.1
        rw [eb, ex]
        have sm := B.small (lt j hj)
        have h0 : heap + 32768 ≤ input := by decide
        rcases mem_regionsOf.1 hq' with rfl | rfl | rfl | ⟨k, hk, wk, rfl⟩
        · left; show heap + 32768 ≤ A j; omega
        · right; show _ ≤ D; omega
        · right; show _ ≤ D + l; omega
        · have ck := lt k hk
          have rd : rData = 33 := rfl
          have rp : rProg = 34 := rfl
          rw [base_acct (by omega), show extOf L (k + 1) = span (L k) by unfold extOf; rw [ite_eq_right (by omega)]; rfl]
          rcases B.walked.walk.apart j k (lt j hj) ck with x | x | x
          · exact absurd x.1 (q.apart j hj k hk wj wk fun e => ne (by rw [e]))
          · right; simp only [span] at x; omega
          · left; exact x
      exact .left like (plain_more W B H p s.2)
    · simp only [Bool.or_eq_true] at s
      rcases s with (s | s) | s
      · simp only [familiar, Bool.or_eq_true, Bool.and_eq_true] at s
        rcases s with s | al
        rotate_left
        · obtain ⟨a1, a2, a3⟩ := alien_ok W B H p al
          exact .others a1 a2 a3
        rcases s with ⟨⟨⟨e, n⟩, k⟩, ln⟩ | ⟨n, k⟩
        · obtain rfl : j = who v := by have := eq_of_beq e; omega
          obtain ⟨own, tag⟩ := named_ok W B H e0 eb p.lt n
          obtain ⟨own', tag'⟩ := headKept_ok W B H p k own tag
          have kv : keyOf_ g A (who v) = keyOf_ g A v := by unfold keyOf_; rw [← (q.first v hv).2.2]
          exact .kept _ own tag (kv ▸ AtName.vault_) (fun e => absurd e others_apart.1) (.inr ⟨own', tag', fun _ => lenKept_ok W B H p ln, unkind (by simp [otherNames])⟩)
        · obtain ⟨own, tag⟩ := named_ok W B H e0 eb p.lt n
          refine .kept _ own tag (.other (by simp [otherNames]) others_apart.2.1.symm) (fun e => absurd e others_apart.2.2.1.symm) ?_
          rcases k with k | k
          · obtain ⟨own', tag'⟩ := headKept_ok W B H p k own tag
            exact .inr ⟨own', tag', fun e => absurd e.symm others_apart.2.1, unkind (by simp [otherNames])⟩
          · exact .inl ⟨others_apart.2.1.symm, gone_ok W B H e0 eb p.lt p.there k⟩
      · obtain ⟨no, own, u, hu, tag⟩ := strange_ok W B H p hP evs s
        have := strange_apart u hu
        have mem : u ∈ 0 :: otherNames ++ strangeNames := by simp only [List.mem_append]; exact .inr hu
        exact .made u no own tag (.other mem this.1) this.2 (unkind mem)
      · exact h j hj wj s
  by_cases hk : ∃ j ∈ Ks, A i = A j
  · obtain ⟨j', hj', e'⟩ := hk
    obtain ⟨f1, f2, f3⟩ := q.first j' hj'
    have e := e'.trans f3
    have := one _ f1 f2
    rwa [← e, show keyOf_ g A (who j') = keyOf_ g A i by unfold keyOf_; rw [e]] at this
  · rcases accounts_after B lt q H e0 eb ex t2 t.1 i hi with like | ⟨j, hj, -, e, -⟩
    · refine .left like fun _ => ?_
      obtain ⟨x, hx⟩ := W.there B hi (o := aLamports) (by decide)
      refine ⟨x, x, hx, ?_, Nat.le_refl _⟩
      refine (beside_lam B H e0 hi (fun q' hq' => ?_) t.1).trans hx
      rw [eb, ex]
      have sm := B.small hi
      have h0 : heap + 32768 ≤ input := by decide
      rcases mem_regionsOf.1 hq' with rfl | rfl | rfl | ⟨k, hk', wk, rfl⟩
      · left; show heap + 32768 ≤ A i; omega
      · right; show _ ≤ D; omega
      · right; show _ ≤ D + l; omega
      · have ck := lt k hk'
        have rd : rData = 33 := rfl
        have rp : rProg = 34 := rfl
        rw [base_acct (by omega), show extOf L (k + 1) = span (L k) by unfold extOf; rw [ite_eq_right (by omega)]; rfl]
        rcases B.walked.walk.apart i k hi ck with x | x | x
        · exact absurd x.1 fun e => hk ⟨k, hk', e⟩
        · right; simp only [span] at x; omega
        · left; exact x
    · exact absurd ⟨j, hj, e⟩ hk

end
#assert_std_axioms lamKept_ok fundedBy_ok made_own strange_ok foot_after
end SolanaLift.Vault
