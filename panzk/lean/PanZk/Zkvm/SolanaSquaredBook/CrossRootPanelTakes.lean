-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ArbiterPanel
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramWords

/-!
# What the program of a panel's account accepts

* `panel_go`: the program (`CrossRootPanel.panelCode`), read as what it asks of the words on its tapes.
* `panel_takes`: with the book's reading of the symbols (`bookInterp`), what it accepts is one of four legs (`Takes`): somebody added to the account; it paid the payee what its key says by a certificate of a
  commit, released a payer-signed amount by a fail certificate, or allowed the payer to take what remained. The refund theorem in
  `CrossRootPanelSound` links the payer's signed disposition to the credit in the recipient account.
* `PanelCert`: the certificate is of a panel whose root the key has, with `m < 2 l`, and `l` places of it have sealed one outcome in one view.

A hash that a run did not ask is no word of the machine (`bookH`), so each digest that the program compares with a word was asked (`bookH_asked`), and so was all that it was made of.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.CrossRoot

open PanZk.ZkLean.AgileVerifier (Tm Fm Code Interp accepts tapeOf tapesC pushC pushTC zerosC loopGo bitsVal alu64)
open PanZk.Zkvm.ArbiterPanel (count Outcome)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## The program, read -/

section
variable (I : Interp) (tp : Nat → Nat → Nat)

/-- What a place's turn of the loop asks. -/
def SeatOk (vote j : Nat) : Prop :=
  tp 5 (j + 13) = 0 ∨ (tp 5 (j + 13) = 1 ∧ I.alu 4 j (tp 5 0) = 1 ∧ I.H vote j = tp 5 (j + 21) ∧ I.sg (tp 5 (j + 5)) (tp 5 (j + 21)) (tp 5 2) 0 = 1)

/-- The registers of a turn that it is given from outside the loop. -/
structure Given (vote : Nat) (st : Nat → Nat) : Prop where
  vote : st 3 = vote
  view : st 4 = tp 5 2
  m : st 5 = tp 5 0
  l : st 6 = tp 5 1
  outcome : st 7 = tp 5 3

/-- The registers after a turn: those before stay below what it read. -/
def next (st : Nat → Nat) : Nat → Nat :=
  pushC (st 0 + 1) (pushC (I.H (st 1) (tp 5 (st 0 + 5))) (pushC (st 2 + tp 5 (st 0 + 13)) (pushC (st 3) (pushC (st 4) (pushC (st 5) (pushC (st 6) (pushC (st 7)
    (pushC (tp 5 (st 0 + 21)) (pushC (tp 5 (st 0 + 5)) (pushC (tp 5 (st 0 + 13)) st))))))))))

theorem seat_go {vote : Nat} {st : Nat → Nat} (g : Given tp vote st) : ((seatCode.go I tp st).1 = true ↔ SeatOk I tp vote (st 0)) ∧ (seatCode.go I tp st).2 = next I tp st := by
  refine ⟨?_, rfl⟩
  unfold SeatOk
  rw [← g.vote, ← g.view, ← g.m]
  show (true && (true && (true && ((_ == _ || (_ == _ && (_ == _ && (_ == _ && _ == _)))) && (true && (true && (true && (true && (true && (true && (true && true))))))))))) = true ↔ _
  simp only [Bool.and_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact Iff.rfl

theorem Given.next {vote : Nat} {st : Nat → Nat} (g : Given tp vote st) : Given tp vote (next I tp st) := ⟨g.vote, g.view, g.m, g.l, g.outcome⟩

/-- The root and the count after `k` places. -/
def rootN : Nat → Nat
  | 0 => I.H (tp 5 0) (tp 5 1)
  | k + 1 => I.H (rootN k) (tp 5 (k + 5))

def countN : Nat → Nat
  | 0 => 0
  | k + 1 => countN k + tp 5 (k + 13)

theorem loop_go (vote : Nat) : ∀ (n k : Nat) (st : Nat → Nat), st 0 = k → st 1 = rootN I tp k → st 2 = countN tp k → Given tp vote st →
    ((loopGo (seatCode.go I tp) n st).1 = true ↔ ∀ j, k ≤ j → j < k + n → SeatOk I tp vote j) ∧
      (loopGo (seatCode.go I tp) n st).2 1 = rootN I tp (k + n) ∧ (loopGo (seatCode.go I tp) n st).2 2 = countN tp (k + n) ∧ Given tp vote (loopGo (seatCode.go I tp) n st).2
  | 0, k, st, _, h1, h2, h3 => ⟨⟨fun _ j a b => absurd b (by omega), fun _ => rfl⟩, h1, h2, h3⟩
  | n + 1, k, st, h0, h1, h2, h3 => by
    obtain ⟨a, b⟩ := seat_go I tp h3
    obtain ⟨c, d, e, f⟩ := loop_go vote n (k + 1) (next I tp st) (by show st 0 + 1 = _; rw [h0])
      (by show I.H (st 1) (tp 5 (st 0 + 5)) = _; rw [h0, h1]; rfl) (by show st 2 + tp 5 (st 0 + 13) = _; rw [h0, h2]; rfl) (h3.next I tp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((seatCode.go I tp st).1 && (loopGo (seatCode.go I tp) n (seatCode.go I tp st).2).1) = true ↔ _
      rw [Bool.and_eq_true, a, b, c, h0]
      refine ⟨fun ⟨x, y⟩ j lo hi => ?_, fun x => ⟨x k (Nat.le_refl _) (by omega), fun j lo hi => x j (by omega) (by omega)⟩⟩
      rcases Nat.eq_or_lt_of_le lo with rfl | lo
      · exact x
      · exact y j lo (by omega)
    · show (loopGo (seatCode.go I tp) n (seatCode.go I tp st).2).2 1 = _
      rw [b, d, show k + 1 + n = k + (n + 1) by omega]
    · show (loopGo (seatCode.go I tp) n (seatCode.go I tp st).2).2 2 = _
      rw [b, e, show k + 1 + n = k + (n + 1) by omega]
    · show Given tp vote (loopGo (seatCode.go I tp) n (seatCode.go I tp st).2).2
      rw [b]; exact f

def voteN : Nat := I.H (tp 0 1) (I.H (tp 5 2) (I.H (tp 5 3) tag))

def SignedN (k : Nat) : Prop := I.sg (tp 0 k) (tp 1 2) (tp 5 4) 0 = 1

def NoneIn : Prop := tp 2 0 = 0 ∧ tp 2 1 = 0

def FundN : Prop := tp 1 0 = tp 1 1 ∧ tp 3 0 = 0 ∧ tp 3 1 = 0

def RestN : Prop := tp 1 0 = done ∧ tp 1 1 = done ∧ NoneIn tp ∧ SignedN I tp 3

def QuorumN : Prop :=
  I.alu 0 (tp 5 0) 0 = tp 5 0 ∧ I.alu 0 (tp 5 1) 0 = tp 5 1 ∧ I.alu 0 (tp 5 2) 0 = tp 5 2 ∧ rootN I tp seats = tp 0 0 ∧ I.alu 4 (tp 5 0) (seats + 1) = 1 ∧
    I.alu 4 (tp 5 0) (tp 5 1) = 0 ∧ I.alu 4 (tp 5 0) (tp 5 1 + tp 5 1) = 1 ∧ I.alu 4 (countN tp seats) (tp 5 1) = 0

def PaysN : Prop := (tp 5 3 = commit ∧ tp 3 0 = tp 0 4 ∧ tp 3 1 = tp 0 5 ∧ SignedN I tp 2) ∨ (tp 5 3 = fail ∧ SignedN I tp 3)

/-- **What the program asks**, on the tapes. -/
theorem panel_go : (panelCode.go I tp zerosC).1 = true ↔ (∀ j, j < seats → SeatOk I tp (voteN I tp) j) ∧
    (FundN tp ∨ RestN I tp ∨ (tp 1 0 = open_ ∧ tp 1 1 = done ∧ NoneIn tp ∧ QuorumN I tp ∧ PaysN I tp)) := by
  let st : Nat → Nat := pushC 0 (pushC (I.H (tp 5 0) (tp 5 1)) (pushC 0 (pushC (voteN I tp) (pushC (tp 5 2) (pushC (tp 5 0) (pushC (tp 5 1) (pushC (tp 5 3) zerosC)))))))
  obtain ⟨a, b, c, d⟩ := loop_go I tp (voteN I tp) seats 0 st rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [Nat.zero_add] at a b c
  show ((startCode.go I tp zerosC).1 && ((loopGo (seatCode.go I tp) seats st).1 && ((readCode.go I tp (loopGo (seatCode.go I tp) seats st).2).1 &&
    (Fm.or fundFm (.or restFm takeFm)).check I tp (readCode.go I tp (loopGo (seatCode.go I tp) seats st).2).2))) = true ↔ _
  rw [show (startCode.go I tp zerosC).1 = true from rfl, Bool.true_and, Bool.and_eq_true, a]
  refine and_congr ⟨fun h j hj => h j (Nat.zero_le _) hj, fun h j _ hj => h j hj⟩ ?_
  generalize (loopGo (seatCode.go I tp) seats st).2 = r at b c d
  rw [show (readCode.go I tp r).1 = true from rfl, Bool.true_and]
  unfold QuorumN PaysN
  rw [← b, ← c, ← d.view, ← d.m, ← d.l, ← d.outcome]
  simp only [fundFm, restFm, takeFm, noneIn, signed, quorumFm, paysFm, short, below, Fm.check, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact Iff.rfl

end


/-! ## What is sealed -/

/-- A word of 64 bits as a digest. -/
def wd (x : Word) : Dg := ⟨x, 0#64, 0#64, 0#64⟩

def code : Outcome → Nat
  | .commit => commit
  | .fail => fail

/-- What all who are of one mind in one view seal, but for the place. -/
def voteD (H : Comp) (step : Dg) (v : Word) (o : Outcome) : Dg := H step (H (wd v) (H (wd (BitVec.ofNat 64 (code o))) (wd 21#64)))

/-- What the arbiter at place `i` seals. -/
def sealD (H : Comp) (step : Dg) (v : Word) (o : Outcome) (i : Nat) : Dg := H (voteD H step v o) (wd (BitVec.ofNat 64 i))

/-- Its blocks were asked. -/
def SealIn (H : Comp) (Q : Asked) (step : Dg) (v : Word) (o : Outcome) (i : Nat) : Prop :=
  Q (wd (BitVec.ofNat 64 (code o))) (wd 21#64) ∧ Q (wd v) (H (wd (BitVec.ofNat 64 (code o))) (wd 21#64)) ∧
    Q step (H (wd v) (H (wd (BitVec.ofNat 64 (code o))) (wd 21#64))) ∧ Q (voteD H step v o) (wd (BitVec.ofNat 64 i))

/-- **The arbiter with the tree `key` sealed that it accepts `o` in view `v` of `step`, at place `i`**: a signature by the one-time key whose number is the view. -/
def Sealed (H : Comp) (Q : Asked) (key step : Dg) (v : Word) (o : Outcome) (i : Nat) : Prop :=
  SealIn H Q step v o i ∧ ∃ s path, SigOk H Q key v.toNat (sealD H step v o i) s path

/-- The panel's root after `k` places. -/
def rootAt (H : Comp) (m l : Word) (keys : Nat → Dg) : Nat → Dg
  | 0 => H (wd m) (wd l)
  | k + 1 => H (rootAt H m l keys k) (keys k)

def RootIn (H : Comp) (Q : Asked) (m l : Word) (keys : Nat → Dg) : Nat → Prop
  | 0 => Q (wd m) (wd l)
  | k + 1 => RootIn H Q m l keys k ∧ Q (rootAt H m l keys k) (keys k)

/-- **A panel's certificate**, as the lane has checked it: the root is of a panel of which any two decisions share an arbiter, and `l` of its arbiters, each at its own place, sealed one
outcome in one view. -/
def PanelCert (H : Comp) (Q : Asked) (root step : Dg) (v : Word) (o : Outcome) : Prop :=
  ∃ (m l : Word) (keys : Nat → Dg) (s : Nat → Bool), root = rootAt H m l keys seats ∧ RootIn H Q m l keys seats ∧ m.toNat ≤ seats ∧ l.toNat ≤ m.toNat ∧
    m.toNat < 2 * l.toNat ∧ l.toNat ≤ count m.toNat s ∧ ∀ i, i < m.toNat → s i = true → Sealed H Q (keys i) step v o i

/-- The holder of `key` signed `y`, with some one-time key of its. -/
def SignedBy (H : Comp) (Q : Asked) (key y : Dg) : Prop := ∃ (n : Word) (s : Sig) (path : List Dg), SigOk H Q key n.toNat y s path

/-- What the key of such an account says. -/
structure Terms where
  root : Dg
  step : Dg
  payee : Dg
  payer : Dg
  lamports : Word
  amount : Word

def Terms.words (t : Terms) : List Dg := [t.root, t.step, t.payee, t.payer, wd t.lamports, wd t.amount]

/-- The key. -/
def panelKey (H : Comp) (asset : Word) (t : Terms) : Dg := programKey H 2 asset t.words

/-- **What a leg of such an account is**: `i0`, `i1` came in and `o0`, `o1` went out. -/
inductive Takes (H : Comp) (Q : Asked) (t : Terms) (before com y : Dg) (i0 i1 o0 o1 : Word) : Prop where
  /-- Somebody added to it. -/
  | fund (stays : before = com) (n₀ : o0 = 0#64) (n₁ : o1 = 0#64)
  /-- After it paid, its payer took what was left. -/
  | rest (b : before = wd 2#64) (c : com = wd 2#64) (n₀ : i0 = 0#64) (n₁ : i1 = 0#64) (by_ : SignedBy H Q t.payer y)
  /-- It paid the payee what the key says, by a commit. -/
  | commits (v : Word) (b : before = wd 1#64) (c : com = wd 2#64) (n₀ : i0 = 0#64) (n₁ : i1 = 0#64) (cert : PanelCert H Q t.root t.step v .commit)
      (p₀ : o0 = t.lamports) (p₁ : o1 = t.amount) (by_ : SignedBy H Q t.payee y)
  /-- On failure the payer signs the disposition of both outputs. -/
  | fails (v : Word) (b : before = wd 1#64) (c : com = wd 2#64) (n₀ : i0 = 0#64) (n₁ : i1 = 0#64) (cert : PanelCert H Q t.root t.step v .fail) (by_ : SignedBy H Q t.payer y)

/-! ## From the tapes to digests -/

theorem wd_nat (x : Word) : (wd x).nat = x.toNat := nat_word x

theorem bookH_of {a b : Dg} (q : Q a b) : bookH H Q a.nat b.nat = (H a b).nat := by
  unfold bookH
  rw [cellOf_nat, cellOf_nat, ite_eq_left ⟨a.nat_lt_two_pow, b.nat_lt_two_pow, q⟩]

/-- A value of the book's hash that is a word of the machine is of a block that was asked. -/
theorem bookH_asked {x y : Nat} (h : bookH H Q x y < 2 ^ 256) : ∃ a b : Dg, x = a.nat ∧ y = b.nat ∧ Q a b ∧ bookH H Q x y = (H a b).nat := by
  by_cases c : x < 2 ^ 256 ∧ y < 2 ^ 256 ∧ Q (cellOf x) (cellOf y)
  · exact ⟨cellOf x, cellOf y, (nat_cellOf c.1).symm, (nat_cellOf c.2.1).symm, c.2.2, by unfold bookH; rw [ite_eq_left c]⟩
  · unfold bookH at h
    rw [ite_eq_right c] at h
    exact absurd h (Nat.not_lt.2 (Nat.le_add_right _ _))

open Classical in
theorem sg_of {k m : Dg} {r z : Nat} (h : (bookInterp H Q).sg k.nat m.nat r z = 1) : ∃ s path, SigOk H Q k (r % 2 ^ 64) m s path := by
  have h : (if ∃ s path, SigOk H Q (cellOf k.nat) (r % 2 ^ 64) (cellOf m.nat) s path then 1 else 0) = 1 := h
  rw [cellOf_nat, cellOf_nat] at h
  split at h
  · assumption
  · exact absurd h (by decide)

open Classical in
theorem of_sg {k m : Dg} {n : Word} {z : Nat} (h : ∃ s path, SigOk H Q k n.toNat m s path) : (bookInterp H Q).sg k.nat m.nat n.toNat z = 1 := by
  show (if ∃ s path, SigOk H Q (cellOf k.nat) (n.toNat % 2 ^ 64) (cellOf m.nat) s path then 1 else 0) = 1
  rw [cellOf_nat, cellOf_nat, Nat.mod_eq_of_lt n.isLt]
  exact ite_eq_left h

theorem alu_lt (a b : Nat) : alu64 4 a b = if a % 2 ^ 64 < b % 2 ^ 64 then 1 else 0 := by
  show (if (BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat then 1#64 else 0#64 : BitVec 64).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  split <;> rfl

theorem alu_short (a : Nat) : alu64 0 a 0 = a % 2 ^ 64 := by
  show (BitVec.ofNat 64 a + BitVec.ofNat 64 0).toNat = _
  simp

theorem lt_of_alu {a b : Nat} (h : alu64 4 a b = 1) : a % 2 ^ 64 < b % 2 ^ 64 := by
  rw [alu_lt] at h; split at h
  · assumption
  · exact absurd h (by decide)

theorem le_of_alu {a b : Nat} (h : alu64 4 a b = 0) : b % 2 ^ 64 ≤ a % 2 ^ 64 := by
  rw [alu_lt] at h; split at h
  · exact absurd h (by decide)
  · omega

/-- A digest that is its low word. -/
theorem short_of {x : Dg} (h : alu64 0 x.nat 0 = x.nat) : x = wd x.a := by
  rw [alu_short, ← nat_low] at h
  exact nat_inj (h.symm.trans (wd_nat _).symm)

theorem count_succ (m : Nat) (p : Nat → Bool) : count (m + 1) p = count m p + if p m = true then 1 else 0 := by
  unfold count PanZk.Zkvm.Samasika.Finality.weight
  rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
  cases h : p m <;> simp [h]

theorem count_trim {m : Nat} {p : Nat → Bool} : ∀ {n : Nat}, m ≤ n → (∀ i, i < n → p i = true → i < m) → count n p = count m p
  | 0, h, _ => by rw [Nat.le_zero.1 h]
  | n + 1, h, a => by
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · rfl
    · rw [count_succ, count_trim (Nat.lt_succ_iff.1 h) fun i hi => a i (by omega), ite_eq_right fun e => absurd (a n (by omega) e) (by omega), Nat.add_zero]

theorem count_mono {p q : Nat → Bool} : ∀ {m : Nat}, (∀ i, i < m → p i = true → q i = true) → count m p ≤ count m q
  | 0, _ => Nat.le_refl _
  | m + 1, h => by
    rw [count_succ, count_succ]
    have := count_mono (m := m) fun i hi => h i (by omega)
    have := h m (by omega)
    cases hp : p m <;> cases hq : q m <;> simp_all <;> omega

/-- A root that is a word of the machine is of blocks that were asked. -/
theorem root_asked {m l : Word} {keys : Nat → Dg} {tp : Nat → Nat → Nat} (h0 : tp 5 0 = (wd m).nat) (h1 : tp 5 1 = (wd l).nat) (hk : ∀ i, tp 5 (i + 5) = (keys i).nat) :
    ∀ {k : Nat}, rootN (bookInterp H Q) tp k < 2 ^ 256 → RootIn H Q m l keys k ∧ rootN (bookInterp H Q) tp k = (rootAt H m l keys k).nat
  | 0, h => by
    have h : bookH H Q (tp 5 0) (tp 5 1) < 2 ^ 256 := h
    show _ ∧ bookH H Q (tp 5 0) (tp 5 1) = _
    rw [h0, h1] at h ⊢
    obtain ⟨a, b, ea, eb, q, e⟩ := bookH_asked h
    obtain rfl := nat_inj ea
    obtain rfl := nat_inj eb
    exact ⟨q, e⟩
  | k + 1, h => by
    have h : bookH H Q (rootN (bookInterp H Q) tp k) (tp 5 (k + 5)) < 2 ^ 256 := h
    show _ ∧ bookH H Q (rootN (bookInterp H Q) tp k) (tp 5 (k + 5)) = _
    rw [hk] at h ⊢
    obtain ⟨a, b, ea, eb, q, e⟩ := bookH_asked h
    obtain rfl := nat_inj eb
    obtain ⟨r, e'⟩ := root_asked h0 h1 hk (k := k) (by rw [ea]; exact a.nat_lt_two_pow)
    obtain rfl := nat_inj (ea.symm.trans e')
    exact ⟨⟨r, q⟩, e⟩

theorem root_to {m l : Word} {keys : Nat → Dg} {tp : Nat → Nat → Nat} (h0 : tp 5 0 = (wd m).nat) (h1 : tp 5 1 = (wd l).nat) :
    ∀ {k : Nat}, (∀ i, i < k → tp 5 (i + 5) = (keys i).nat) → RootIn H Q m l keys k → rootN (bookInterp H Q) tp k = (rootAt H m l keys k).nat
  | 0, _, q => by show bookH H Q (tp 5 0) (tp 5 1) = _; rw [h0, h1]; exact bookH_of q
  | k + 1, hk, q => by
    show bookH H Q (rootN (bookInterp H Q) tp k) (tp 5 (k + 5)) = _
    rw [root_to h0 h1 (fun i hi => hk i (by omega)) q.1, hk k (by omega)]
    exact bookH_of q.2

/-- What a place sealed, from the tapes. -/
theorem sealed_of {tp : Nat → Nat → Nat} {step : Dg} {v : Word} {o : Outcome} {j : Nat} {k d : Dg} (hj : j < 2 ^ 64) (hs : tp 0 1 = step.nat) (hv : tp 5 2 = (wd v).nat)
    (ho : tp 5 3 = code o) (hk : tp 5 (j + 5) = k.nat) (hd : tp 5 (j + 21) = d.nat) (e : (bookInterp H Q).H (voteN (bookInterp H Q) tp) j = tp 5 (j + 21))
    (sg : (bookInterp H Q).sg (tp 5 (j + 5)) (tp 5 (j + 21)) (tp 5 2) 0 = 1) : Sealed H Q k step v o j := by
  have co : code o = (wd (BitVec.ofNat 64 (code o))).nat := by cases o <;> rfl
  have ct : tag = (wd 21#64).nat := rfl
  have cj : j = (wd (BitVec.ofNat 64 j)).nat := by rw [wd_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]
  have e : bookH H Q (bookH H Q (tp 0 1) (bookH H Q (tp 5 2) (bookH H Q (tp 5 3) tag))) j = tp 5 (j + 21) := e
  rw [hs, hv, ho, co, ct, hd] at e
  obtain ⟨a, b, ea, eb, q₁, e₁⟩ := bookH_asked (by rw [e]; exact d.nat_lt_two_pow)
  obtain ⟨a₂, b₂, ea₂, eb₂, q₂, e₂⟩ := bookH_asked (by rw [ea]; exact a.nat_lt_two_pow)
  obtain ⟨a₃, b₃, ea₃, eb₃, q₃, e₃⟩ := bookH_asked (by rw [eb₂]; exact b₂.nat_lt_two_pow)
  obtain ⟨a₄, b₄, ea₄, eb₄, q₄, e₄⟩ := bookH_asked (by rw [eb₃]; exact b₃.nat_lt_two_pow)
  obtain rfl := nat_inj ea₄
  obtain rfl := nat_inj eb₄
  obtain rfl := nat_inj ea₃
  obtain rfl := nat_inj (eb₃.symm.trans e₄)
  obtain rfl := nat_inj ea₂
  obtain rfl := nat_inj (eb₂.symm.trans e₃)
  obtain rfl := nat_inj (ea.symm.trans e₂)
  obtain rfl := nat_inj (cj.symm.trans eb)
  obtain rfl := nat_inj (e.symm.trans e₁)
  refine ⟨⟨q₄, q₃, q₂, q₁⟩, ?_⟩
  rw [hk, hd, hv, wd_nat] at sg
  have := sg_of sg
  rwa [Nat.mod_eq_of_lt v.isLt] at this

/-! ## What the program accepts -/

/-- The tapes of a leg. -/
def legTapes (t : Terms) (before com y : Dg) (i0 i1 o0 o1 : Word) (msg : List Dg) : Nat → Nat → Nat :=
  tapesC (tapeOf (t.words.map Dg.nat)) (tapeOf [before.nat, com.nat, y.nat]) (tapeOf [i0.toNat, i1.toNat]) (tapeOf [o0.toNat, o1.toNat]) zerosC
    (pushTC (tapeOf (msg.map Dg.nat)) fun _ => zerosC)

theorem msg_word (t : Terms) (before com y : Dg) (i0 i1 o0 o1 : Word) (msg : List Dg) (i : Nat) :
    legTapes t before com y i0 i1 o0 o1 msg 5 i = (msg.getD i Dg.zero).nat := by
  show (msg.map Dg.nat).getD i 0 = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases msg[i]? <;> rfl

theorem signedBy_of {tp : Nat → Nat → Nat} {k y w : Dg} {i : Nat} (hk : tp 0 i = k.nat) (hy : tp 1 2 = y.nat) (hw : tp 5 4 = w.nat) (h : SignedN (bookInterp H Q) tp i) : SignedBy H Q k y := by
  unfold SignedN at h
  rw [hk, hy, hw] at h
  obtain ⟨s, p, o⟩ := sg_of h
  exact ⟨w.a, s, p, by rwa [nat_low]⟩

/-- **The certificate**, from any tapes. -/
theorem cert_of {tp : Nat → Nat → Nat} {root step : Dg} {msg : Nat → Dg} {m l v : Word} {o : Outcome} (each : ∀ j, j < seats → SeatOk (bookInterp H Q) tp (voteN (bookInterp H Q) tp) j)
    (hr : tp 0 0 = root.nat) (hs : tp 0 1 = step.nat) (w : ∀ i, 5 ≤ i → tp 5 i = (msg i).nat) (w0 : tp 5 0 = (wd m).nat) (w1 : tp 5 1 = (wd l).nat) (w2 : tp 5 2 = (wd v).nat)
    (ho : tp 5 3 = code o) (is : rootN (bookInterp H Q) tp seats = tp 0 0) (small : alu64 4 (tp 5 0) (seats + 1) = 1) (le : alu64 4 (tp 5 0) (tp 5 1) = 0)
    (major : alu64 4 (tp 5 0) (tp 5 1 + tp 5 1) = 1) (enough : alu64 4 (countN tp seats) (tp 5 1) = 0) : PanelCert H Q root step v o := by
  have m64 := m.isLt
  have l64 := l.isLt
  rw [w0, wd_nat] at small le major
  rw [w1, wd_nat] at le major enough
  have small := lt_of_alu small
  have le := le_of_alu le
  have major := lt_of_alu major
  have enough := le_of_alu enough
  rw [Nat.mod_eq_of_lt m64] at small le major
  rw [Nat.mod_eq_of_lt l64] at le enough
  have small : m.toNat < seats + 1 := small
  obtain ⟨rin, req⟩ := root_asked (H := H) (Q := Q) (keys := fun i => msg (i + 5)) w0 w1 (fun i => w (i + 5) (by omega)) (k := seats) (by rw [is, hr]; exact root.nat_lt_two_pow)
  have here : ∀ i, i < seats → tp 5 (i + 13) = 1 → i < m.toNat ∧ Sealed H Q (msg (i + 5)) step v o i := fun i hi one => by
    rcases each i hi with z | ⟨_, x, e, sg⟩
    · rw [one] at z; exact absurd z (by decide)
    · have i64 : i < 2 ^ 64 := Nat.lt_of_lt_of_le hi (by decide)
      refine ⟨?_, sealed_of i64 hs w2 ho (w (i + 5) (by omega)) (w (i + 21) (by omega)) e sg⟩
      have x : alu64 4 i (tp 5 0) = 1 := x
      rw [w0, wd_nat] at x
      have := lt_of_alu x
      rwa [Nat.mod_eq_of_lt i64, Nat.mod_eq_of_lt m64] at this
  let s : Nat → Bool := fun i => decide (tp 5 (i + 13) = 1)
  have cnt : ∀ k, k ≤ seats → countN tp k = count k s := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [count_succ, ← ih (by omega)]
      show _ + tp 5 (k + 13) = _ + if decide (tp 5 (k + 13) = 1) = true then 1 else 0
      rcases each k (by omega) with z | ⟨x, _⟩
      · rw [z]; rfl
      · rw [x]; rfl
  refine ⟨m, l, fun i => msg (i + 5), s, nat_inj (hr.symm.trans (is.symm.trans req)), rin, by omega, le, ?_, ?_, fun i hi hs => (here i (by omega) (of_decide_eq_true hs)).2⟩
  · have := Nat.mod_le (l.toNat + l.toNat) (2 ^ 64); omega
  · rw [← count_trim (n := seats) (by omega) fun i hi hs => (here i hi (of_decide_eq_true hs)).1, ← cnt seats (Nat.le_refl _)]
    exact Nat.le_trans enough (Nat.mod_le _ _)

/-- **What the program accepts is a leg of the account.** -/
theorem panel_takes {t : Terms} {before com y : Dg} {i0 i1 o0 o1 : Word} {msg : List Dg}
    (acc : accepts (bookInterp H Q) panelCode (tapeOf (t.words.map Dg.nat)) 0 (tapeOf [before.nat, com.nat, y.nat]) (tapeOf [i0.toNat, i1.toNat]) (tapeOf [o0.toNat, o1.toNat])
      y.nat [msg.map Dg.nat] = true) : Takes H Q t before com y i0 i1 o0 o1 := by
  have acc : (panelCode.go (bookInterp H Q) (legTapes t before com y i0 i1 o0 o1 msg) zerosC).1 = true := acc
  have w := msg_word t before com y i0 i1 o0 o1 msg
  obtain ⟨each, fin⟩ := (panel_go _ _).1 acc
  have zero : ∀ {x : Word}, x.toNat = 0 → x = 0#64 := fun h => BitVec.eq_of_toNat_eq h
  have sigP : SignedN (bookInterp H Q) (legTapes t before com y i0 i1 o0 o1 msg) 3 → SignedBy H Q t.payer y := signedBy_of rfl rfl (w 4)
  have sigE : SignedN (bookInterp H Q) (legTapes t before com y i0 i1 o0 o1 msg) 2 → SignedBy H Q t.payee y := signedBy_of rfl rfl (w 4)
  rcases fin with ⟨a, b, c⟩ | ⟨a, b, ⟨c, d⟩, e⟩ | ⟨a, b, ⟨c, d⟩, q, pays⟩
  · exact .fund (nat_inj a) (zero b) (zero c)
  · exact .rest (nat_inj a) (nat_inj b) (zero c) (zero d) (sigP e)
  have a : before = wd 1#64 := nat_inj a
  have b : com = wd 2#64 := nat_inj b
  obtain ⟨sm, sl, sv, root, small, le, major, enough⟩ := q
  rw [w] at sm sl sv
  have hm := short_of sm
  have hl := short_of sl
  have hv := short_of sv
  generalize (msg.getD 0 Dg.zero).a = m at hm
  generalize (msg.getD 1 Dg.zero).a = l at hl
  generalize (msg.getD 2 Dg.zero).a = v at hv
  have w0 := (w 0).trans (congrArg Dg.nat hm)
  have w1 := (w 1).trans (congrArg Dg.nat hl)
  have w2 := (w 2).trans (congrArg Dg.nat hv)
  have m64 := m.isLt
  have l64 := l.isLt
  have cert : ∀ o, legTapes t before com y i0 i1 o0 o1 msg 5 3 = code o → PanelCert H Q t.root t.step v o := fun o ho =>
    cert_of (root := t.root) (step := t.step) (msg := fun i => msg.getD i Dg.zero) each (by rfl) (by rfl) (fun i _ => w i) w0 w1 w2 ho root small le major enough
  have num : ∀ {x y : Word}, x.toNat = (wd y).nat → x = y := fun h => BitVec.eq_of_toNat_eq (h.trans (wd_nat _))
  rcases pays with ⟨o, p₀, p₁, by_⟩ | ⟨o, by_⟩
  · exact .commits v a b (zero c) (zero d) (cert .commit o) (num p₀) (num p₁) (sigE by_)
  · exact .fails v a b (zero c) (zero d) (cert .fail o) (sigP by_)

end PanZk.Zkvm.SolanaSquared.Book.CrossRoot
