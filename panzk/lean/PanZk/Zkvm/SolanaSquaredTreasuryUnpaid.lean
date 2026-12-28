-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredTreasury
import PanZk.Zkvm.SolanaSquaredBook.RunEscape
import PanZk.Zkvm.SolanaSquaredBook.StepWindOut
import PanZk.Zkvm.SolanaSquaredBook.Holder

/-!
# The outstanding payment of the bound treasury after freeze

An isolated rule for the history in `multi_node/unpaid.rs`. The paired contract
payment credits the owner's empty port. The owner's last key directs exactly
that credit to L1. Only the contract is charged in the frozen vault.

The rule consumes decoded pages and signatures, the frozen vault and the
manifest and descriptor pins. It gives no new constructor of `Book.Moves`.
In particular a contract's paired transaction is different from the single
`exitTx` of `Moves.leave`. This file does not change the vault program.
-/

namespace PanZk.Zkvm.SolanaSquared.Treasury.Unpaid

open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract
open PanZk.ZkLean.TreasuryPolicy (Policy)
open PanZk.ZkLean.ParetoBountyAccount (Contract)
open PanZk.ZkLean.ParetoRatchetFloor (Ratchets cost cost_pay)
open PanZk.ZkLean.VkRefinement (CircuitDesc Gates)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.ZkLean.SemVmBookSound (exprHashBlocks)
open PanZk.ZkLean.RatchetFloorEnv (circuitE gatesE)

set_option autoImplicit false

/-! ## The archived opening and the original circuit -/

def policy : Policy := ⟨999_999, 4, 3, false⟩
def folded : CircuitDesc := { policy with sharePred := 9, rowsPred := 1 }.first
def principal : Nat := 20_000_000
def bounty : Nat := 60_000_000
def terms (owner : Dg) := termsOf policy owner 10_000_000 0
def funded : Contract := ⟨policy.first, 0, principal, bounty⟩
def unpaid : Contract := ⟨folded, 0, principal, 0⟩
def paid : Contract := ⟨folded, principal, 0, 0⟩
def history (finder : Dg) : List Move := [.fund principal bounty, .improve folded finder]

/-- The funding witness is still usable after the replacement. Each row
contains the private wire, then the released count at the end of the row. -/
def rows : List (List Nat × Nat) :=
  [([5_000_000], 5_000_000), ([5_000_000], 10_000_000),
   ([5_000_000], 15_000_000), ([5_000_000], 20_000_000)]

theorem original : evalCircuit policy.first 0 principal rows = true := by decide +kernel

theorem improvement : Ratchets (.mk policy.first folded) :=
  PanZk.ZkLean.ParetoRatchetFloor.Proofs.fold_ratchets 1_000_000 5 4 10 2 1 20 rfl rfl rfl

theorem costs : cost policy.first = 12 ∧ cost folded = 6 :=
  ⟨cost_pay 1_000_000 5 4, cost_pay 1_000_000 10 2⟩

theorem reward (owner : Dg) : prize (terms owner) funded folded = bounty := by
  change min bounty (10_000_000 * (cost policy.first - cost folded)) = bounty
  rw [costs.1, costs.2]
  decide

/-- A witness of a history ending at the opened commitment. The final
commitment alone does not tell us who actually submitted the improvement. -/
theorem produce (owner finder : Dg) :
    Step (terms owner) (fresh policy) (.fund principal bounty) funded ∧
    Step (terms owner) funded (.improve folded finder) unpaid ∧
    Run (terms owner) (fresh policy) (history finder) unpaid ∧
    prize (terms owner) funded folded = bounty ∧
    Effect policy.floor (terms owner) funded unpaid (.improve folded finder) ∧
    Capacity unpaid := by
  have f : Step (terms owner) (fresh policy) (.fund principal bounty) funded :=
    .fund principal bounty (.inr ⟨by decide, principal, by decide, Nat.dvd_refl _, .inr (evalCircuit_sat original)⟩)
      (.inr ⟨by decide, by
        change bounty ≤ 10_000_000 * cost policy.first
        rw [costs.1]
        decide⟩)
  have i : Step (terms owner) funded (.improve folded finder) unpaid := by
    have st := Step.improve (T := terms owner) (s := funded) folded finder improvement
    rw [reward] at st
    exact st
  have u := Run.nil.snoc f
  exact ⟨f, i, u.snoc i, reward owner, effect_of_step u i, treasury_capacity (u.snoc i)⟩

private def gates : Gates := match policy.first with | .mk _ gs => gs

def queries (H : Sponge64) (x : Block64) : Prop :=
  x ∈ exprHashBlocks H .empty (circuitE policy.first) ∨
  x ∈ exprHashBlocks H .empty (circuitE folded) ∨
  x ∈ exprHashBlocks H .empty (gatesE gates)

private theorem read_rows {H : Sponge64} {Q : Block64 → Prop} {d : Dg} {gs : Gates}
    (hash : Nm H Q d (gatesE gs)) :
    ∀ {rs : List (List Nat × Nat)} {i o : Nat}, rowsOk gs rs i o = true →
      Rows H Q d rs.length i o
  | [], i, o, ok => by
    have h : i = o := by simpa [rowsOk] using ok
    rw [h]
    exact .done _
  | (w, m) :: rs, _, _, ok => by
    simp only [rowsOk, Bool.and_eq_true] at ok
    exact .row gs _ hash (gatesOk_sat ok.1) (read_rows hash ok.2)

/-- The same rows produce the entry predicates of the initial Fund and
the later Pay with the first flag set. Improve uses the ratchet proof. -/
theorem entry (H : Sponge64) :
    let a := nm H (circuitE policy.first)
    let b := nm H (circuitE folded)
    let Q := queries H
    Whole H Q a a 0 (w64 principal) ∧ Earned H Q a 10_000_000 (w64 bounty) ∧
    Bettered H Q a b 10_000_000 (w64 bounty) (w64 bounty) ∧
    PaidBy H Q a (w64 unpaid.released) (w64 paid.released) := by
  have ha : Nm H (queries H) (nm H (circuitE policy.first)) (circuitE policy.first) :=
    ⟨rfl, fun _ h => .inl h⟩
  have hb : Nm H (queries H) (nm H (circuitE folded)) (circuitE folded) :=
    ⟨rfl, fun _ h => .inr (.inl h)⟩
  have hg : Nm H (queries H) (nm H (gatesE gates)) (gatesE gates) :=
    ⟨rfl, fun _ h => .inr (.inr h)⟩
  have pay : PaidBy H (queries H) (nm H (circuitE policy.first)) 0 (w64 principal) :=
    paidBy_of_rows (rows := 4) (by decide) ha hg
      (read_rows hg (rs := rows) (i := 0) (o := principal) (by decide +kernel))
  exact ⟨⟨w64 principal, 1, 1, rfl, by decide, by decide, pay⟩,
    ⟨_, ha, by rw [costs.1]; decide⟩,
    ⟨_, _, ha, hb, .inr improvement, by rw [costs.1, costs.2]; decide⟩, pay⟩

private theorem exhausted {t : Terms} {u : Contract} (empty : u.principal = 0) :
    ∀ n s, ¬ Step t u (.pay n) s := by
  intro n s h
  cases h with
  | pay _ pos _ has =>
    rw [empty] at has
    exact Nat.not_lt_of_ge has pos

/-- The released counter is reserved at funding. No part of the bounty
is an input to the payment. -/
theorem discharge (owner finder : Dg) :
    Run (terms owner) (fresh policy) (history finder ++ [.pay principal]) paid ∧
    PaymentFits (terms owner) unpaid principal paid ∧
    Effect policy.floor (terms owner) unpaid paid (.pay principal) ∧ Capacity paid ∧
    paid.released = total Move.paid (history finder ++ [.pay principal]) ∧
    paid.principal + paid.released = total Move.toPrincipal (history finder ++ [.pay principal]) ∧
    paid.bounty + prize (terms owner) funded folded = total Move.toBounty (history finder) ∧
    ∀ n s, ¬ Step (terms owner) paid (.pay n) s := by
  have run := (produce owner finder).2.2.1
  have st : Step (terms owner) unpaid (.pay principal) paid := by
    have move := Step.pay (T := terms owner) (s := unpaid) principal
      (by decide) (.inr (evalCircuit_sat original)) (Nat.le_refl _)
    change Step _ _ _ ⟨folded, 0 + principal, principal - principal, 0⟩ at move
    rw [Nat.zero_add, Nat.sub_self] at move
    exact move
  have done := run.snoc st
  have bal := treasury_books done
  refine ⟨done, payment_fits (treasury_capacity run) st, effect_of_step run st, treasury_capacity done,
    bal.2.1, (congrArg (paid.principal + ·) bal.2.1).trans bal.1, ?_, exhausted rfl⟩
  exact (Nat.zero_add _).trans (reward owner)

#assert_std_axioms original improvement costs reward produce read_rows entry exhausted discharge

/-! ## The receiver

The pins come from the manifest, the strict contract artifacts, and the
address kept at funding. The two paths and both signatures can be untrusted.
The caller supplies the destination separately from the signed receipt. -/

structure Pins where
  vault : Dg
  inst : Dg
  plain : Dg
  better : Dg
  key : Dg
  ownerVk : Dg

def plain : Dg := ⟨1, 0, 0, 0⟩

def owner (H : Sponge64) (p : Pins) : Dg :=
  chain (comp H) (homeOf false p.ownerVk Dg.zero plain 0)

def verifier (H : Sponge64) (p : Pins) : Dg :=
  Closing.boundKey (comp H) (chain (comp H) [p.plain, p.better]) ((terms (owner H p)).hash H) 0

def address (H : Sponge64) (p : Pins) : Dg :=
  chain (comp H) (homeOf false (verifier H p) Dg.zero (Contract.held H (fresh policy)) 0)

def treasuryRecord (H : Sponge64) (p : Pins) : List Dg :=
  [p.key, verifier H p, ⟨tagPlain, 2, 0, 0⟩, Dg.zero, Contract.held H unpaid, ⟨1, w64 principal, 0, 0⟩]

def ownerRecord (H : Sponge64) (p : Pins) : List Dg :=
  [owner H p, p.ownerVk, ⟨tagPlain, 1, 0, 0⟩, Dg.zero, plain, plain]

/-- Rust `contract::place`, with the contract first and the owner second.
The salt commits to the *current* contract opening and its post-state. -/
def place (H : Sponge64) (p : Pins) (slot : Word) : Place :=
  let salt := portSalt H p.key (verifier H p) (Contract.held H unpaid) (Contract.held H paid) 2 (0 - w64 principal)
  ⟨chain (comp H) [comp H salt Dg.zero, p.key, owner H p], 2, slot, p.key, p.inst⟩

def credit (H : Sponge64) (p : Pins) (slot : Word) : Dg :=
  chain (comp H) (legOf (place H p slot).tx (owner H p) plain (w64 principal) 0 0
    plain p.ownerVk p.inst 1 slot)

def consent (H : Sponge64) (p : Pins) (to : Dg) : Dg :=
  consentFor (comp H) p.vault (owner H p) to

/-- Start with the funding signature at nonce zero in the restored journal.
The ordinary credit is next, and the separate consent uses the reserved key.
This is a signing plan, not evidence that a lost journal can be recreated. -/
theorem journal (H : Sponge64) (p : Pins) (slot : Word) (to funding : Dg) :
    planned 1 (some [0]) 0 0 = some (none, 1) ∧
    Signs [⟨p.inst, lastKey, consent H p to⟩, ⟨p.inst, 1, credit H p slot⟩,
      ⟨p.inst, 0, funding⟩] ∧ lastKey = 1023 := by
  refine ⟨by decide, .next (.next (.next .nothing _ ?_) _ ?_) _ ?_, by decide⟩
  · simp
  · intro y hy _
    rcases List.mem_singleton.mp hy with rfl
    exact Nat.zero_lt_one
  · intro y hy _
    rcases List.mem_cons.mp hy with rfl | h
    · exact (by decide : 1 < lastKey)
    · rcases List.mem_singleton.mp h with rfl
      exact (by decide : 0 < lastKey)

theorem paired (H : Sponge64) (p : Pins) (slot : Word) :
    (Move.pay principal).agreed H (terms (owner H p)) (place H p slot)
      (Contract.held H unpaid) (Contract.held H paid)
      (BitVec.ofInt 64 ((Move.pay principal).gain (terms (owner H p)) unpaid)) :=
  ⟨verifier H p, .inl rfl⟩

structure Request where
  treasury : Page
  holder : Page
  other : Dg
  amount : Nat
  to : Dg
  signed : Sig
  path : List Dg
  last : Sig
  lastPath : List Dg

/-- Decoded shape and header of `wind_out::account_at`, including the eight-tree
limit. The inbox is supplied by the vault, the slot by the committed sums. -/
def readPage (C : Comp) (v : Book.Vault) (slot : Word) (record : List Dg) (a : Page) : Bool :=
  decide (a.record = record ∧ a.counts.b.toNat = v.inbox ∧ a.counts.c = 0 ∧
    a.counts.d = 0 ∧ a.sums.b = slot ∧ a.sums.d = 0 ∧ 0 < a.siblings.length ∧
    a.siblings.length ≤ 8 ∧ (∀ path ∈ a.siblings, path.length = 32) ∧ a.root C = v.root)

/-- Every other escape also counts against this place. A state-only leg or
a prior showing prevents the use of the original opening. -/
def available (v : Book.Vault) (key : Dg) (n : Nat) : Bool :=
  let i := slotOf key
  decide (v.frozen = true ∧ out v.escaped i + n ≤ principal ∧
    (∀ e ∈ v.went, e.1 ≠ i) ∧ (∀ e ∈ v.shown, e.1 ≠ i) ∧
    v.left + n ≤ v.taken - amt v.exits ∧ n ≤ v.lamports)

/-- A state-only withdrawal from the empty owner port would make the
nonce and commitment stale in the abstract wind-out model. -/
def current (v : Book.Vault) (key : Dg) : Bool :=
  let i := slotOf key
  decide (out v.escaped i = 0 ∧ (∀ e ∈ v.went, e.1 ≠ i) ∧ (∀ e ∈ v.shown, e.1 ≠ i))

/-- The only supported payment uses the original four rows. -/
def payment (n : Nat) : Bool :=
  decide (0 < n ∧ n ≤ unpaid.principal ∧ unpaid.released + unpaid.principal < lim ∧
    unpaid.bounty < lim) && evalCircuit policy.first unpaid.released (unpaid.released + n) rows

theorem payment_iff (n : Nat) : payment n = true ↔ n = principal := by
  constructor
  · intro h
    simp only [payment, Bool.and_eq_true] at h
    have sat := evalCircuit_sat h.2
    have eq := (exact_pays (p := policy) rfl _ _).1 sat
    rw [PanZk.ZkLean.TreasuryPolicy.cap] at eq
    exact Nat.add_left_cancel eq
  · rintro rfl
    decide +kernel

def check (H : Sponge64) (p : Pins) (v : Book.Vault) (to : Dg) (r : Request) : Bool :=
  let slot := r.treasury.sums.b
  decide (r.to = to ∧ r.other = owner H p ∧ p.key ≠ r.other ∧ p.key = address H p ∧
    payment r.amount = true ∧ available v p.key r.amount = true ∧
    current v r.other = true ∧
    readPage (comp H) v slot (treasuryRecord H p) r.treasury = true ∧
    readPage (comp H) v slot (ownerRecord H p) r.holder = true ∧
    CrossRoot.checkOpening (comp H) p.ownerVk 1 (credit H p slot) r.signed r.path = true ∧
    CrossRoot.checkOpening (comp H) p.ownerVk (w64 lastKey) (consent H p to) r.last r.lastPath = true)

def charge (H : Sponge64) (v : Book.Vault) (key : Dg) : Book.Vault :=
  { v with escaped := (slotOf key, principal) :: v.escaped,
           went := (slotOf key, Contract.held H paid) :: v.went, lamports := v.lamports - principal }

/-- There is one outgoing transfer. The intermediate owner credit is consumed
in the same operation and never added to the frozen ledger. -/
def release (H : Sponge64) (p : Pins) (v : Book.Vault) (to : Dg) (r : Request) :
    Option (List (Dg × Nat) × Book.Vault) :=
  if check H p v to r then some ([(to, principal)], charge H v p.key) else none

/-! ## Queries of the two account paths and two one-time keys -/

private def paths (C : Comp) (i : Nat) (x : Dg) : Nat → List (List Dg) → Queries
  | _, [] => []
  | q, [s] => CrossRoot.climbInputs C s (digit q (placeOf C i)) x
  | q, s :: t :: ts =>
    let y := climbs C i x (q+1) (t :: ts)
    (Dg.zero, y) :: (CrossRoot.climbInputs C s (digit q (placeOf C i)) (C Dg.zero y) ++
      paths C i x (q+1) (t :: ts))

private def pageInputs (C : Comp) (a : Page) : Queries :=
  chainInputs C Dg.zero a.record ++
    (paths C a.place (chain C a.record) 0 a.siblings ++
      headerInputs C (a.accounts C) a.done a.counts a.registry a.sums)

def inputs (H : Sponge64) (p : Pins) (to : Dg) (r : Request) : Queries :=
  let C := comp H
  let slot := r.treasury.sums.b
  pageInputs C r.treasury ++ (pageInputs C r.holder ++
    (CrossRoot.signatureInputs C 1 (credit H p slot) r.signed r.path ++
      CrossRoot.signatureInputs C (w64 lastKey) (consent H p to) r.last r.lastPath))

private theorem path_in_log {C : Comp} {Q : Asked} :
    ∀ {s : List Dg} {i x}, Covers Q (CrossRoot.climbInputs C s i x) → ClimbIn C Q s i x
  | [], _, _, _ => trivial
  | _ :: s, i, _, h => by
    by_cases b : i % 2 = 1 <;>
      simp only [CrossRoot.climbInputs, ClimbIn, b, ↓reduceIte] at h ⊢ <;>
      exact ⟨h _ _ List.mem_cons_self, path_in_log (s := s) (i := i / 2)
        fun _ _ m => h _ _ (List.mem_cons_of_mem _ m)⟩

private theorem paths_in_log {C : Comp} {Q : Asked} {i x} :
    ∀ {q : Nat} {l : List (List Dg)}, 0 < l.length → (∀ path ∈ l, path.length = 32) →
      Covers Q (paths C i x q l) → ClimbsIn C Q i x q l
  | _, [], pos, _, _ => by cases pos
  | _, [_], _, lengths, h =>
    ⟨lengths _ List.mem_cons_self, path_in_log h⟩
  | q, s :: t :: ts, _, lengths, h => by
    rw [paths] at h
    have rest := Covers.split
      (xs := CrossRoot.climbInputs C s (digit q (placeOf C i))
        (C Dg.zero (climbs C i x (q+1) (t :: ts))))
      (ys := paths C i x (q+1) (t :: ts))
      (Q := Q) (fun a b m => h a b (List.mem_cons_of_mem _ m))
    exact ⟨lengths _ List.mem_cons_self, h _ _ List.mem_cons_self, path_in_log rest.1,
      paths_in_log (by simp) (fun _ m => lengths _ (List.mem_cons_of_mem _ m)) rest.2⟩

private theorem read_opens {C : Comp} {Q : Asked} {v : Book.Vault} {slot : Word}
    {k : Dg} {tail : List Dg} {a : Page} (size : 1 ≤ tail.length)
    (log : Covers Q (pageInputs C a)) (ok : readPage C v slot (k :: tail) a = true) :
    Opens C Q v.root (slotOf k) (k :: tail) ∧ Clock C Q v.root slot := by
  simp only [readPage, decide_eq_true_eq] at ok
  obtain ⟨record, _, _, _, atSlot, z, pos, _, lengths, root⟩ := ok
  have shown : a.Shows C Q v.root :=
    ⟨by rw [record, List.length_cons]; omega, ⟨log.split.1.chain,
      paths_in_log pos lengths log.split.2.split.1, log.split.2.split.2.split.1.chain,
      log.split.2.split.2.split.2.chain⟩, root⟩
  have key : a.place = slotOf k := by rw [Page.place, record]; rfl
  have top : a.sums = ⟨a.sums.a, slot, a.sums.c, 0#64⟩ := by
    change a.sums.d = 0#64 at z
    rw [← atSlot, ← z]
  refine ⟨by simpa only [key, record] using shown.opens,
    chain C [a.accounts C, a.done, a.counts], a.registry, a.sums.a, a.sums.c, ?_, ?_⟩
  · rw [← top]
    exact shown.asked.2.2.2
  · rw [← top]
    exact root.symm

/-! ## What a release establishes -/

/-- The public words compared by `ProgramCall::registration` on the Rust side.
The VM proof itself is checked by that caller. Here the exact circuit is
evaluated directly. -/
def frame (H : Sponge64) (p : Pins) (slot : Word) : Nat → Word :=
  Closing.statementAt ((terms (owner H p)).hash H) (Contract.held H unpaid) (Contract.held H paid)
    (outs (0 - w64 principal) (place H p slot).tx 2 slot p.key p.inst)

def beforeOwner (p : Pins) : VkAccount :=
  ⟨wide p.ownerVk, none, wide plain, [(native, 0)], 1⟩

def afterOwner (p : Pins) : VkAccount :=
  ⟨wide p.ownerVk, none, wide plain, [(native, principal)], 2⟩

def beforeKey (H : Sponge64) (p : Pins) : VkAccount :=
  ⟨wide (verifier H p), none, wide (Contract.held H unpaid), [(native, principal)], 2⟩

def afterKey (H : Sponge64) (p : Pins) : VkAccount :=
  ⟨wide (verifier H p), none, wide (Contract.held H paid), [(native, 0)], 3⟩

structure Authorized (H : Sponge64) (Q : Asked) (p : Pins) (v : Book.Vault) (to : Dg) (r : Request) : Prop where
  frozen : v.frozen = true
  home : p.key = address H p
  separate : p.key ≠ owner H p
  counterparty : r.other = owner H p
  destination : r.to = to
  exactAmount : r.amount = principal
  treasury : Opens (comp H) Q v.root (slotOf p.key) (treasuryRecord H p)
  holder : Opens (comp H) Q v.root (slotOf (owner H p)) (ownerRecord H p)
  clock : Clock (comp H) Q v.root r.treasury.sums.b
  originalPaid : PaidBy H (queries H) (nm H (circuitE policy.first)) (w64 unpaid.released) (w64 paid.released)
  gains : Closing.Gains (frame H p r.treasury.sums.b) (Contract.held H unpaid) (Contract.held H paid)
    ((terms (owner H p)).hash H) (0 - w64 principal) 0
  where_ : Closing.Where (frame H p r.treasury.sums.b) (place H p r.treasury.sums.b).tx
    p.key p.inst 2 r.treasury.sums.b
  agreed : (Move.pay principal).agreed H (terms (owner H p)) (place H p r.treasury.sums.b)
    (Contract.held H unpaid) (Contract.held H paid) (0 - w64 principal)
  signed : SigOk (comp H) Q p.ownerVk 1 (credit H p r.treasury.sums.b) r.signed r.path
  last : LastSigns (comp H) Q p.ownerVk (consent H p to) r.last r.lastPath
  noCharge : out v.escaped (slotOf p.key) = 0
  unchanged : ∀ e ∈ v.went, e.1 ≠ slotOf p.key
  unshown : ∀ e ∈ v.shown, e.1 ≠ slotOf p.key
  ownerFresh : out v.escaped (slotOf (owner H p)) = 0
  ownerUnmoved : ∀ e ∈ v.went, e.1 ≠ slotOf (owner H p)
  ownerUnshown : ∀ e ∈ v.shown, e.1 ≠ slotOf (owner H p)
  within : v.left + principal ≤ v.taken - amt v.exits
  rich : principal ≤ v.lamports

variable {H : Sponge64} {p : Pins} {v w : Book.Vault} {to : Dg} {r : Request}
  {Q : Asked} {ps : List (Dg × Nat)}

theorem authorize (log : Covers Q (inputs H p to r)) (ok : check H p v to r = true) :
    Authorized H Q p v to r := by
  simp only [check, decide_eq_true_eq, payment_iff] at ok
  obtain ⟨dest, other, ne, home, amt, avail, live, contract, holder, signed, last⟩ := ok
  rw [other] at ne live
  simp only [current, decide_eq_true_eq] at live
  rw [amt] at avail
  simp only [available, decide_eq_true_eq] at avail
  obtain ⟨fr, fits, untouched, unshown, within, rich⟩ := avail
  have op := read_opens (k := p.key) (tail := (treasuryRecord H p).tail)
    (by change 1 ≤ (5 : Nat); decide) log.split.1 contract
  have own := read_opens (k := owner H p) (tail := (ownerRecord H p).tail)
    (by change 1 ≤ (5 : Nat); decide) log.split.2.split.1 holder
  have sig := (CrossRoot.checkOpening_iff log.split.2.split.2.split.1).mp signed
  have ls := (CrossRoot.checkOpening_iff log.split.2.split.2.split.2).mp last
  exact ⟨fr, home, ne, other, dest, amt, op.1, own.1, op.2, (entry H).2.2.2,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, paired H p _, sig,
    ⟨lastKey, rfl, ls⟩, by omega, untouched, unshown, live.1, live.2.1, live.2.2, within, rich⟩

theorem released (h : release H p v to r = some (ps, w)) :
    ps = [(to, principal)] ∧ w = charge H v p.key ∧
    Authorized H (fun a b => (a,b) ∈ inputs H p to r) p v to r := by
  unfold release at h
  split at h
  · rename_i ok
    cases h
    exact ⟨rfl, rfl, authorize (fun _ _ m => m) ok⟩
  · cases h

private theorem lookup {e : Key × Account} : ∀ {l : Ledger},
    l.Pairwise (fun a b => Book.slot a.1 ≠ Book.slot b.1) → e ∈ l → get e.1 l = some e.2
  | (j, a) :: _, distinct, mem => by
    obtain ⟨ne, rest⟩ := List.pairwise_cons.mp distinct
    rcases List.mem_cons.mp mem with rfl | m
    · simp [get]
    · have diff : j ≠ e.1 := fun h => ne e m (congrArg Book.slot h)
      simp only [get, diff, ite_false]
      exact lookup rest m

private theorem account {s : L2State} (nb : ¬ Book.Broken (comp H) Q) (u : Under (comp H) Q v s)
    {k : Dg} {b : VkAccount} {record : List Dg} (good : GoodVk b)
    (encoded : enc (wide k) (.vk b) = record) (op : Opens (comp H) Q v.root (slotOf k) record) :
    get (wide k) s.accounts = some (.vk b) := by
  obtain ⟨⟨j, x⟩, mem, atKey, rec⟩ := opens_account nb u op
  have same : j = wide k := slot_inj (u.good.ledger.keys _ mem) (narrow_wide k)
    (by rw [slot_wide]; exact atKey)
  subst j
  have eq : x = .vk b := enc_inj (u.good.ledger.accounts _ mem) (.vk b good) (rec.trans encoded.symm)
  subst x
  exact lookup u.good.ledger.slots mem

/-- The signed credit actually runs in the kernel. WindOut's one-time
rule takes the whole resulting credit, to the independently signed address.
The empty owner record is never submitted as a source of vault funds. -/
theorem Authorized.owner_leg {M : Type} (N : Native M) (a : Authorized H Q p v to r)
    {s : L2State} (nb : ¬ Book.Broken (comp H) Q) (u : Under (comp H) Q v s) :
    let k := wide (owner H p)
    let slot := r.treasury.sums.b
    let tx := wide (place H p slot).tx
    let l := put (wide p.key) (.vk (afterKey H p)) s.accounts
    get (wide p.key) s.accounts = some (.vk (beforeKey H p)) ∧
    get k s.accounts = some (.vk (beforeOwner p)) ∧
    leg (sigBackend (comp H) Q p.inst) tx slot.toNat l
      ⟨k, wide plain, deltasOf (w64 principal) 0 0, (r.signed, r.path), 0⟩ =
        some (put k (.vk (afterOwner p)) l) ∧
    (∀ other, other ≠ p.key → other ≠ owner H p →
      get (wide other) (put k (.vk (afterOwner p)) l) = get (wide other) s.accounts) ∧
    Takes (comp H) Q N p.vault (enc k (.vk (afterOwner p))) 0
      (some (.oneTime r.last r.lastPath)) to principal := by
  intro k slot tx l
  have own : get k s.accounts = some (.vk (beforeOwner p)) := by
    refine account nb u ?_ ?_ a.holder
    · exact ⟨narrow_wide _, (fun _ h => by cases h), narrow_wide _,
        by change 1 < 2 ^ 64; decide, .one 0 (by decide)⟩
    · simp [nar_wide, beforeOwner, enc, ownerRecord, portW, plain, w64]
  refine ⟨?_, own, ?_, ?_, ?_⟩
  · refine account nb u ?_ ?_ a.treasury
    · exact ⟨narrow_wide _, (fun _ h => by cases h), narrow_wide _,
        by change 2 < 2 ^ 64; decide, .one principal (by decide)⟩
    · simp [nar_wide, beforeKey, enc, treasuryRecord, portW, w64, principal]
  · have ne : wide p.key ≠ k := fun h => a.separate (wide_inj h)
    have g : get k l = some (.vk (beforeOwner p)) := by
      dsimp only [l]; rw [get_put, ite_eq_right ne]; exact own
    have step := a_leg_is_taken (H := comp H) (Q := Q) (inst := p.inst)
      (tx := (place H p slot).tx) (k := owner H p) (com := plain) (cm := plain)
      (x := p.ownerVk) (n := 1) (d0 := w64 principal) (a := 0) (d1 := 0)
      (slot := slot) (u := slot) g rfl rfl (Nat.le_refl _) rfl (by decide)
      (by decide) (by change solvent (adjust [(native, 0)] (ofDeltas (deltasOf (w64 principal) 0 0))) = true; decide)
      (Nat.le_refl _) a.signed
    exact step
  · intro other ne no
    have diff : k ≠ wide other := fun h => no (wide_inj h.symm)
    have distinct : wide p.key ≠ wide other := fun h => ne (wide_inj h.symm)
    dsimp only [l]
    rw [get_put, ite_eq_right diff, get_put, ite_eq_right distinct]
  · simp only [k, afterOwner, enc, nar_wide, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, Option.map_none, Option.getD_none, portW]
    exact .oneTime _ _ _ _ _ _ _ 0 _ _ (.inl rfl) a.last

/-- Charge the account authenticated by the opening, using exactly the same
outstanding balances and total as `StepWindOut.Books.others`. -/
theorem Authorized.books {s : L2State} (a : Authorized H Q p v to r)
    (nb : ¬ Book.Broken (comp H) Q) (u : Under (comp H) Q v s) (b : StepWindOut.Books s v) :
    StepWindOut.Books s (charge H v p.key) ∧
    Under (comp H) Q (charge H v p.key) s ∧ r.treasury.sums.b.toNat = s.slot := by
  obtain ⟨e, m, slot, rec⟩ := opens_account nb u a.treasury
  have fit : out v.escaped (Book.slot e.1) + principal ≤ lam e.2 := by
    rw [slot, a.noCharge, ← lamportsOf_enc (k := e.1) (u.good.ledger.accounts _ m), rec]
    exact Nat.le_refl _
  exact ⟨b.charge u.good m fit ⟨rfl, rfl, rfl, rfl, rfl⟩ (by rw [slot]; rfl)
      (Nat.sub_add_cancel a.rich), ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩,
    clock_true nb u a.clock⟩

/-- The account count changes from two to three. The frozen ledger never
receives that update, so we also check the persistent charge and commitment. -/
theorem Authorized.debit (a : Authorized H Q p v to r) (finder : Dg) :
    let u := charge H v p.key
    let move : Leg Unit := ⟨wide p.key, wide (Contract.held H paid), deltasOf (0 - w64 principal) 0 0, (), 0⟩
    enc (wide p.key) (.vk (beforeKey H p)) = treasuryRecord H p ∧
    (beforeKey H p).after move = afterKey H p ∧
    Run (terms (owner H p)) (fresh policy) (history finder ++ [.pay r.amount]) paid ∧
    PaymentFits (terms (owner H p)) unpaid r.amount paid ∧ Capacity paid ∧
    out u.escaped (slotOf p.key) = principal ∧
    stand u.went (slotOf p.key) (Contract.held H unpaid) = Contract.held H paid ∧
    u.lamports + principal = v.lamports ∧ u.left = v.left + principal ∧
    ∀ other, other ≠ p.key → out u.escaped (slotOf other) = out v.escaped (slotOf other) := by
  intro u move
  have done := discharge (owner H p) finder
  rw [a.exactAmount]
  refine ⟨?_, rfl, done.1, done.2.1, done.2.2.2.1, ?_, ?_, Nat.sub_add_cancel a.rich, ?_, ?_⟩
  · simp only [enc, beforeKey, nar_wide, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, Option.map_none, Option.getD_none, portW]
    rfl
  · simp [u, charge, out, a.noCharge]
  · simp [u, charge, stand]
  · simp [u, charge, Book.Vault.left, Nat.add_comm]
  · intro other ne
    have neq : slotOf p.key ≠ slotOf other := fun eq => ne (slotOf_inj eq.symm)
    simp [u, charge, out, neq]

/-! ## Constructing the request

The public reader supplies header fields and two paths. Construct the exact
records from the original pins, including the folded commitment. All values
of the counters and both transaction messages are determined before signing. -/

structure Trail where
  done : Dg
  registry : Dg
  fees : Word
  reserve : Word
  slot : Word
  bond : Word
  contractPath : List (List Dg)
  ownerPath : List (List Dg)

def Trail.page (t : Trail) (inbox : Nat) (record : List Dg) (siblings : List (List Dg)) : Page :=
  ⟨record, siblings, t.done, t.registry, ⟨t.fees, w64 inbox, 0, 0⟩, ⟨t.reserve, t.slot, t.bond, 0⟩⟩

def request (H : Sponge64) (p : Pins) (inbox : Nat) (t : Trail) (to : Dg)
    (s : Sig) (path : List Dg) (last : Sig) (lastPath : List Dg) : Request :=
  ⟨t.page inbox (treasuryRecord H p) t.contractPath,
   t.page inbox (ownerRecord H p) t.ownerPath, owner H p, principal, to, s, path, last, lastPath⟩

private theorem read_trail {C : Comp} {t : Trail} {record : List Dg} {siblings : List (List Dg)}
    (size : v.inbox < 2 ^ 64) (trees : 0 < siblings.length ∧ siblings.length ≤ 8)
    (lengths : ∀ s ∈ siblings, s.length = 32)
    (root : (t.page v.inbox record siblings).root C = v.root) :
    readPage C v t.slot record (t.page v.inbox record siblings) = true :=
  decide_eq_true ⟨rfl, w64_toNat size, rfl, rfl, rfl, rfl, trees.1, trees.2, lengths, root⟩

/-- For a reachable frozen vault whose original contract is untouched,
the books supply both liquidity inequalities. The caller supplies actual
path and signature evidence, never a hypothesis that any exit succeeds. -/
theorem from_follower {M : Type} {N : Native M} {s : L2State} (t : Trail)
    (sig : Sig) (path : List Dg) (last : Sig) (lastPath : List Dg)
    (nb : ¬ Book.Broken (comp H) Q) (u : Under (comp H) Q v s) (reached : Reached (comp H) Q N p.vault v)
    (fr : v.frozen = true) (empty : out v.escaped (slotOf p.key) = 0)
    (unmoved : ∀ e ∈ v.went, e.1 ≠ slotOf p.key) (unshown : ∀ e ∈ v.shown, e.1 ≠ slotOf p.key)
    (ownerClean : current v (owner H p) = true)
    (home : p.key = address H p) (separate : p.key ≠ owner H p) (size : v.inbox < 2 ^ 64)
    (trees : 0 < t.contractPath.length ∧ t.contractPath.length ≤ 8)
    (trees' : 0 < t.ownerPath.length ∧ t.ownerPath.length ≤ 8)
    (lengths : ∀ l ∈ t.contractPath ++ t.ownerPath, l.length = 32)
    (root : (t.page v.inbox (treasuryRecord H p) t.contractPath).root (comp H) = v.root)
    (root' : (t.page v.inbox (ownerRecord H p) t.ownerPath).root (comp H) = v.root)
    (leg : SigOk (comp H) Q p.ownerVk 1 (credit H p t.slot) sig path)
    (dest : SigOk (comp H) Q p.ownerVk lastKey (consent H p to) last lastPath)
    (log : Covers Q (inputs H p to (request H p v.inbox t to sig path last lastPath))) :
    let r := request H p v.inbox t to sig path last lastPath
    release H p v to r = some ([(to, principal)], charge H v p.key) ∧
    Authorized H Q p v to r ∧ StepWindOut.Books s (charge H v p.key) := by
  intro r
  have fst := read_trail size trees (fun _ m => lengths _ (List.mem_append_left _ m)) root
  have snd := read_trail size trees' (fun _ m => lengths _ (List.mem_append_right _ m)) root'
  have op := read_opens (k := p.key) (tail := (treasuryRecord H p).tail)
    (by change 1 ≤ (5 : Nat); decide) log.split.1 fst
  obtain ⟨e, m, slot, rec⟩ := opens_account nb u op.1
  have b := StepWindOut.Books.reached nb reached u
  have has : principal + out v.escaped (Book.slot e.1) ≤ lam e.2 := by
    rw [slot, empty, ← lamportsOf_enc (k := e.1) (u.good.ledger.accounts _ m), rec]
    exact Nat.le_refl _
  obtain ⟨rich, within⟩ := b.enough u m has
  have avail : available v p.key principal = true :=
    decide_eq_true ⟨fr, by rw [empty, Nat.zero_add]; exact Nat.le_refl _, unmoved, unshown, within, rich⟩
  have ok : check H p v to r = true :=
    decide_eq_true ⟨rfl, rfl, separate, home, (payment_iff _).2 rfl, avail, ownerClean, fst, snd,
      (CrossRoot.checkOpening_iff log.split.2.split.2.split.1).mpr leg,
      (CrossRoot.checkOpening_iff log.split.2.split.2.split.2).mpr dest⟩
  have a := authorize log ok
  exact ⟨by simp only [release, ok, ↓reduceIte], a, (a.books nb u b).1⟩

/-! ## Refusals and controls -/

private theorem out_prefix (i : Nat) (old : List (Nat × Nat)) :
    ∀ xs, out old i ≤ out (xs ++ old) i
  | [] => Nat.le_refl _
  | _ :: xs => Nat.le_trans (out_prefix i old xs) (Nat.le_add_left _ _)

private theorem later_out {M : Type} {C : Comp} {N : Native M} {vault : Dg}
    (l : Later C Q N vault v w) (i : Nat) : out v.escaped i ≤ out w.escaped i := by
  induction l with
  | here => exact Nat.le_refl _
  | then_ _ _ m ih =>
    apply Nat.le_trans ih
    cases m with
    | home => exact out_prefix _ _ _
    | escape | leave | note | below => exact Nat.le_add_left _ _
    | _ => exact Nat.le_refl _

theorem refused (bad : v.frozen = false ∨ 0 < out v.escaped (slotOf p.key) ∨
    r.to ≠ to ∨ r.other ≠ owner H p ∨ r.amount ≠ principal ∨ p.key ≠ address H p ∨
    r.treasury.record ≠ treasuryRecord H p ∨ r.holder.record ≠ ownerRecord H p ∨
    r.treasury.root (comp H) ≠ v.root ∨ r.holder.root (comp H) ≠ v.root) :
    release H p v to r = none := by
  unfold release
  split
  · rename_i ok
    have a := authorize (Q := fun x y => (x,y) ∈ inputs H p to r) (fun _ _ m => m) ok
    simp only [check, decide_eq_true_eq, readPage] at ok
    obtain ⟨_, _, _, _, _, _, _, ⟨rec, _, _, _, _, _, _, _, _, root⟩, ⟨rec', _, _, _, _, _, _, _, _, root'⟩, _⟩ := ok
    rcases bad with b|b|b|b|b|b|b|b|b|b
    · rw [a.frozen] at b; cases b
    · rw [a.noCharge] at b; cases b
    · exact absurd a.destination b
    · exact absurd a.counterparty b
    · exact absurd a.exactAmount b
    · exact absurd a.home b
    · exact absurd rec b
    · exact absurd rec' b
    · exact absurd root b
    · exact absurd root' b
  · rfl

theorem refused_authority
    (bad : current v (owner H p) = false ∨
      CrossRoot.checkOpening (comp H) p.ownerVk 1 (credit H p r.treasury.sums.b) r.signed r.path = false ∨
      CrossRoot.checkOpening (comp H) p.ownerVk (w64 lastKey) (consent H p to) r.last r.lastPath = false) :
    release H p v to r = none := by
  unfold release
  split
  · rename_i ok
    simp only [check, decide_eq_true_eq] at ok
    obtain ⟨_, other, _, _, _, _, live, _, _, leg, last⟩ := ok
    rw [other] at live
    rcases bad with b | b | b
    · rw [live] at b; cases b
    · rw [leg] at b; cases b
    · rw [last] at b; cases b
  · rfl

/-- No later recipient or fresh proof can draw this principal again,
even after arbitrary ordinary WindOut instructions. -/
theorem no_replay {M : Type} {N : Native M} {z : Book.Vault}
    (h : release H p v to r = some (ps, w)) (l : Later (comp H) Q N p.vault w z)
    (to' : Dg) (r' : Request) :
    release H p z to' r' = none ∧
    ∀ n, out z.escaped (slotOf p.key) + n ≤ lamportsOf (treasuryRecord H p) → n = 0 := by
  obtain ⟨_, rfl, a⟩ := released h
  have low := later_out l (slotOf p.key)
  simp only [charge, out, ↓reduceIte, a.noCharge, Nat.add_zero] at low
  refine ⟨refused (.inr (.inl (Nat.lt_of_lt_of_le (by decide : 0 < principal) low))), ?_⟩
  intro n fits
  change out z.escaped (slotOf p.key) + n ≤ principal at fits
  omega

/-- The paired transaction cannot be the transaction required by the
existing single-account leave instruction, unless two queried chains clash. -/
theorem different_transaction (H : Sponge64) (p : Pins) (to : Dg) (slot : Word) :
    let C := comp H
    let salt := portSalt H p.key (verifier H p) (Contract.held H unpaid) (Contract.held H paid) 2 (0 - w64 principal)
    let log := chainInputs C Dg.zero [C salt Dg.zero, p.key, owner H p] ++
      chainInputs C Dg.zero [p.vault, p.key, to, ⟨12, 0, 0, 0⟩]
    (place H p slot).tx ≠ exitTx C p.vault p.key to ∨ Book.Broken C (fun x y => (x,y) ∈ log) := by
  intro C salt log
  by_cases nb : Book.Broken C (fun x y => (x,y) ∈ log)
  · exact .inr nb
  left
  intro eq
  have cov : Covers (fun x y => (x,y) ∈ log) log := fun _ _ m => m
  have len := congrArg List.length (chain_eq nb cov.split.1.chain cov.split.2.chain eq)
  cases len

/-- A control with a single deposit, the root supplied by settlement, and
the lease and wind-out intervals elapsed. Settlement in this model records
the root. Its authentication and the account pages are separate inputs. -/
def frozenAt (back root : Dg) : Book.Vault :=
  ⟨[(back, principal + bounty)], 1, [], root, 1, 1, 1, true, [], [], [], [], principal + bounty, []⟩

theorem freeze {M : Type} (N : Native M) (C : Comp) (Q : Asked) (vault back root : Dg) :
    Reached C Q N vault (frozenAt back root) := by
  have opened : Reached C Q N vault ⟨[], 0, [], Dg.zero, 0, 1, 1, false, [], [], [], [], 0, []⟩ :=
    .opened Dg.zero 0 1 1
  have funded := opened.then_ 0 (.deposit _ back (principal + bounty) rfl)
  have settled := funded.then_ 1 (.settle _ 1 [] root rfl (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_le _))
  exact settled.then_ 4 (.windOut _ rfl (by change 1 + 1 + 1 < 4; decide))

/-- Run the complete check on the single-deposit control. No predicate on
the ledger, its hash function or a VM proof is needed for evaluation.
Both paths must reach the recorded root and both real openings must verify. -/
theorem from_archive (back root : Dg) (t : Trail)
    (sig : Sig) (path : List Dg) (last : Sig) (lastPath : List Dg)
    (home : p.key = address H p) (separate : p.key ≠ owner H p)
    (trees : 0 < t.contractPath.length ∧ t.contractPath.length ≤ 8)
    (trees' : 0 < t.ownerPath.length ∧ t.ownerPath.length ≤ 8)
    (lengths : ∀ l ∈ t.contractPath ++ t.ownerPath, l.length = 32)
    (first : (t.page 1 (treasuryRecord H p) t.contractPath).root (comp H) = root)
    (second : (t.page 1 (ownerRecord H p) t.ownerPath).root (comp H) = root)
    (leg : CrossRoot.checkOpening (comp H) p.ownerVk 1 (credit H p t.slot) sig path = true)
    (dest : CrossRoot.checkOpening (comp H) p.ownerVk (w64 lastKey) (consent H p to) last lastPath = true) :
    let r := request H p 1 t to sig path last lastPath
    let v := frozenAt back root
    release H p v to r = some ([(to, principal)], charge H v p.key) ∧
    (charge H v p.key).lamports = bounty ∧
    release H p (charge H v p.key) to r = none := by
  intro r v
  have size : v.inbox < 2 ^ 64 := by change 1 < 2 ^ 64; decide
  have fst := read_trail (C := comp H) (t := t) (record := treasuryRecord H p)
    size trees (fun _ m => lengths _ (List.mem_append_left _ m)) first
  have snd := read_trail (C := comp H) (t := t) (record := ownerRecord H p)
    size trees' (fun _ m => lengths _ (List.mem_append_right _ m)) second
  have avail : available v p.key principal = true := by
    simp [v, frozenAt, available, Book.Vault.left, Book.Vault.taken, amt, out, principal, bounty]
  have live : current v (owner H p) = true := by simp [current, v, frozenAt, out]
  have ok : check H p v to r = true :=
    decide_eq_true ⟨rfl, rfl, separate, home, (payment_iff _).2 rfl, avail, live, fst, snd, leg, dest⟩
  refine ⟨by simp only [release, ok, ↓reduceIte], Nat.add_sub_cancel_left principal bounty, refused (.inr (.inl ?_))⟩
  simp [v, frozenAt, charge, out, principal]

/-- Exercise both signs of the amount, duplicate, book and liquidity tests
without choosing a toy signature verifier. -/
theorem controls :
    let v : Book.Vault :=
      ⟨[(plain, principal + bounty)], 1, [], Dg.zero, 1, 1, 1, true, [], [], [], [], principal + bounty, []⟩
    payment principal = true ∧ payment (principal - 1) = false ∧ payment 0 = false ∧
    payment (principal + bounty) = false ∧
    available v plain principal = true ∧ current v Dg.zero = true ∧
    current { v with went := [(slotOf Dg.zero, plain)] } Dg.zero = false ∧
    available { v with frozen := false } plain principal = false ∧
    available { v with escaped := [(slotOf plain, 1)] } plain principal = false ∧
    available { v with went := [(slotOf plain, plain)] } plain principal = false ∧
    available { v with shown := [(slotOf plain, plain)] } plain principal = false ∧
    available { v with lamports := principal - 1 } plain principal = false ∧
    available { v with exits := [(plain, bounty + 1)] } plain principal = false := by
  decide +kernel

#assert_std_axioms journal paired payment_iff path_in_log paths_in_log read_opens authorize released
#assert_std_axioms lookup account Authorized.owner_leg Authorized.books Authorized.debit read_trail from_follower
#assert_std_axioms out_prefix later_out refused refused_authority no_replay different_transaction freeze from_archive controls

end PanZk.Zkvm.SolanaSquared.Treasury.Unpaid
