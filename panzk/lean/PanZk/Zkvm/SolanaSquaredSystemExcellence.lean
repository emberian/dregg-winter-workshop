-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import PanZk.Zkvm.SolanaSquaredSecurityCapstone
import PanZk.Zkvm.FinancialNonGriefdomCapstone
import PanZk.Zkvm.SolanaSquaredBook.StepWindOut
import PanZk.Zkvm.AutopoieticVenue
import PanZk.Zkvm.NoStarvationClearing
import PanZk.Zkvm.TicketLease
import PanZk.Zkvm.ObliviousDirectoryAccount
import PanZk.Zkvm.SovereignAgent
import PanZk.Zkvm.TokenHomes
import PanZk.ZkLean.SkewRatchetBounty

/-!
# What survives settlement and wind-out

A pool note is a claim **on** a reserve. Adding it to the ledger balance
that backs it would count the same money twice. We first bound the liabilities
within each reserve, then charge each account once against the physical vault.

There are two different record formats. A signed ordinary port is opened by
`FrozenSubAssetUnwind`. A Step claim opens a pair of registered cells and
uses `StepWindOut.History`. Each history allows the ordinary vault exits
under its own interference checks. A Step book bridges only lamports
(`BookCfg.bridged`). For other assets the ledger proves a flow equation.
A token account uses the per-mint reserve of TokenHomes. Its key and
contents must agree with the bridge records for the same settlement.

The time bounds below concern actions available on L1. The payer can exercise
the refund at the advertised slot without any further desk activity. A log
that stops advancing does not execute the refund by itself.
-/

namespace PanZk.Zkvm.SolanaSquaredSystemExcellence

set_option autoImplicit false
open SolanaSquared SolanaSquared.Book
open PanZk.ZkLean
open FinancialNonGriefdom
open StepRightsBook (Cell)
open PanZk.Bushel.UnimodularClearing (sumGoods)

variable {M P : Type} {H : Comp} {Q : Asked} {N : Native M} {addr : Dg}
  {cfg : Config} {be : Backend P} {start s : L2State} {v : Vault}

/-! ## Live batches -/

/-- Extend the replay by the actions extracted from the L1 proof. The
prefix and the new batch use the same configuration, instance and backend. -/
theorem append_closed_batch {perm : Permutation} {inst post : Dg} {n : Word}
    {ds es : List Crossing} {bs : List (List (Action Seal))}
    (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg)
    (ran : applyAll cfg (closedBackend H Q perm inst) start bs.flatten = some s)
    (g : Book.Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    (nd : NextDeposits H Q cfg s.inbox ds)
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (proof : ClosedStep H Q perm (rootOf H s) inst post
      (n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)))) :
    ∃ acts t, applyAll cfg (closedBackend H Q perm inst) start (bs ++ [acts]).flatten = some t ∧
      rootOf H t = post ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map (·.pays H) ∧
      ∀ before x after, acts = before ++ .exec x :: after → x.writes ≠ [] →
        ∃ m o, applyAll cfg (closedBackend H Q perm inst) s before = some m ∧
          RanAt H perm cfg inst m x o := by
  obtain ⟨acts, t, run, postRoot, count, outflow, orders⟩ :=
    (closed_settles_on_l1 bc hd he proof g w ri rfl nd).resolve_left nb
  refine ⟨acts, t, ?_, postRoot, count, outflow, orders⟩
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  generalize bs.flatten = xs at ran ⊢
  induction xs generalizing start with
  | nil => cases ran; exact run
  | cons a xs ih =>
    simp only [applyAll, List.cons_append] at ran ⊢
    split at ran
    · contradiction
    · exact ih ran

/-- Physical token custody is an observation at the bridge. The statement
relates *changes* in that observation to the ledger vault, permitting surplus. -/
def Tracks (s t : L2State) (a : Asset) (initial final : Nat) : Prop :=
  net s.vault a ≤ (initial : Int) ∧
  net t.vault a - net s.vault a ≤ (final : Int) - initial

/-- A single column of a balance sheet. The first number is a liability,
the second is the budget charged for it. Splitting a column adds both budgets. -/
inductive Charge : Nat → Nat → Prop where
  | cash (n : Nat) : Charge n n
  | add {x y a b} (left : Charge x a) (right : Charge y b) : Charge (x + y) (a + b)
  | dealer {p : ScoringDealer.Potential} {k k' den legs i : Nat} {deposit : Int}
      {fills : List ScoringDealer.FillWithFee}
      (ok : checkFills p k k' den (ScoringDealer.founded deposit legs) fills = true)
      (leg : i < (ScoringDealer.run (ScoringDealer.founded deposit legs)
        (fills.map (·.effectiveFill))).inventory.length) :
      Charge (deposit - (ScoringDealer.run (ScoringDealer.founded deposit legs)
        (fills.map (·.effectiveFill))).wealth i + (fees fills : Int)).toNat (p.subsidy legs).toNat
  | margin {sets salt salt' : Word} {q witness : Nat → Word} {ω}
      (ok : PolytopeVault.bandCircuit.Sat
        (sets :: PolytopeVault.bandCommit (q 0) (q 1) (q 2) (q 3) salt salt') witness)
      (bound : ¬ PolytopeVault.BandBreak q salt salt' witness)
      (possible : PolytopeVault.JointAttainable 4 PolytopeVault.ladder ω) :
      Charge (-(sumGoods 4 fun m => PolytopeVault.rowAt (PolytopeVault.ladder m)
        (PolytopeVault.soldBands (fun j => (q j).toNat) m) (ω m))).toNat (sets.toNat * 100)
  | lp {E F : Type} {T : AutopoieticVenue.Terms E F} {a b d} {r : Nat}
      (run : AutopoieticVenue.Run T a d b) (good : AutopoieticVenue.Good T a)
      (depth : 0 < b.vault.depth) (notes : AutopoieticVenue.Cohort → List Nat)
      (issued : ∀ c ∈ b.vault.cohorts, (notes c).sum ≤ c.shares) (reserve : r ∈ b.vault.reserves) :
      Charge (((b.vault.cohorts.flatMap notes).map fun n => n * r / b.vault.depth).sum) r
  | gauge {E F : Type} {T : AutopoieticVenue.Terms E F} {a b d}
      (run : AutopoieticVenue.Run T a d b) (good : AutopoieticVenue.Good T a) :
      Charge (min a.endowment T.floor + b.paidOut) (a.endowment + a.paidOut + b.funded - a.funded)
  | rebate {E F : Type} (T : AutopoieticVenue.Terms E F) (a : AutopoieticVenue.Venue) (t fee : Nat) :
      Charge (a.rebate T t fee + AutopoieticVenue.lpPart T fee) fee
  | vector (last : Nat) (to : Key) (ds : List (Asset × Nat)) (a : Asset) :
      Charge (Sovereign.assetOwedAt (Sovereign.assetDuesOf last [.payVec to ds]) a)
        (Sovereign.deltaSumAt ds a)
  | upgrade {W fns limits rate a b ms paid}
      (run : SkewRatchetBounty.Run W fns limits rate a ms paid b) :
      Charge (b.principal + b.bounty + paid + SkewRatchetBounty.sumOf SkewRatchetBounty.Move.back ms +
        SkewRatchetBounty.sumOf SkewRatchetBounty.Move.paid ms)
        (a.principal + a.bounty + SkewRatchetBounty.sumOf SkewRatchetBounty.Move.toPrincipal ms +
          SkewRatchetBounty.sumOf SkewRatchetBounty.Move.toBounty ms)

theorem Charge.bound {n budget : Nat} (h : Charge n budget) : n ≤ budget := by
  induction h with
  | cash => exact Nat.le_refl _
  | add _ _ left right => exact Nat.add_le_add left right
  | dealer ok leg =>
    have := orders_take_the_subsidy_less_the_fees _ _ _ _ _ _ _ (filled_of_checks ok) _ leg
    omega
  | margin ok bind possible =>
    have := ((PolytopeVault.registered_bands_covered ok).resolve_left bind) _ possible
    omega
  | lp r g pos notes issued reserve =>
    exact (AutopoieticVenue.notes_are_covered (r.kept g).good.shares pos notes issued).1 _ reserve
  | gauge r g =>
    obtain ⟨⟨floor, _, books, _⟩, _⟩ :=
      AutopoieticVenue.autopoietic_endowment_conservation_and_reserve_floor r g
    omega
  | rebate => exact AutopoieticVenue.own_trade_never_profits _ _ _ _
  | vector last to ds a =>
    have h := Sovereign.assetDuesOf_paid last [.payVec to ds] a
    simp only [Sovereign.paidAssets, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    exact Nat.le_of_eq h
  | upgrade run =>
    obtain ⟨p, b⟩ := SkewRatchetBounty.books run
    omega

/-- Each slot occurs once in the authenticated ledger. Charge only its
remaining balance. Unallocated reserves can be left as a cash line. -/
inductive Allocation (paid : List (Nat × Nat)) : Ledger → Nat → Prop where
  | nil : Allocation paid [] 0
  | cons {l : Ledger} {e : Key × Account} {n b rest : Nat}
      (row : Charge n b) (fits : b + out paid (slot e.1) ≤ lam e.2)
      (tail : Allocation paid l rest) : Allocation paid (e :: l) (n + rest)

theorem Allocation.bound {l : Ledger} {paid : List (Nat × Nat)} {n : Nat}
    (a : Allocation paid l n) : n ≤ stays l paid := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons row fits _ ih =>
    have := row.bound
    rw [stays]
    omega

def CashSafe (s : L2State) (v : Vault) : Prop :=
  still v.untaken v.inbox v.reclaimed + still v.exits 0 v.claimed + stays s.accounts v.escaped ≤
    v.lamports ∧ ∀ e ∈ s.accounts, out v.escaped (slot e.1) ≤ lam e.2

theorem cash_of_books (u : Under H Q v s) (books : StepWindOut.Books s v) : CashSafe s v := by
  have a := gone_still v.untaken v.inbox v.reclaimed
  have b := gone_still v.exits 0 v.claimed
  have c := outOf_stays u.good.ledger.accounts books.low
  have d := amt_take_drop v.deposits v.inbox
  have e := u.backed
  have f := u.vault
  have g := books.sum
  have l := books.left
  refine ⟨?_, books.low⟩
  unfold Backed supply at e
  simp only [ite_true] at e
  simp only [Vault.untaken, Vault.taken] at *
  omega

/-! ## The same physical balance sheet for both unwind relations -/

abbrev Authorization := List Dg → List Dg → StepWindOut.Claim → Prop

inductive Snapshot where
  | port (k : Key) (w : VkAccount) (rates : Terms) (x : Frozen)
  | step (h : Dg) (w : VkAccount) (auth : Authorization) (cells : List Cell)
      (x : StepWindOut.Frozen) (left : List StepWindOut.Claim)

def Snapshot.vault : Snapshot → Vault
  | .port _ _ _ x => x.v
  | .step _ _ _ _ x _ => x.vault

/-- All assets in an ordinary issuer's rate table and all outstanding
claims in a Step history refer to this very settlement. -/
inductive Unwound (H : Comp) (Q : Asked) (N : Native M) (addr : Dg) (cfg : Config)
    (start s : L2State) (v : Vault) : Snapshot → Prop where
  | port {k w rates x} (opening : Beneath H Q v s)
      (venue : Venue H Q N cfg addr s k w rates)
      (funded : Covers cfg k w rates ⟨v, [], []⟩)
      (past : Unwinds H Q N cfg addr ⟨v, [], []⟩ x) :
      Unwound H Q N addr cfg start s v (.port k w rates x)
  | step {h w auth cells x cs ds} (opening : Under H Q v s)
      (once : (cells.map fun c : Cell => (c.vk.a, c.owner)).Nodup)
      (checked : StepRightsBook.Checked cfg H cells start s)
      (venue : (wide h, .vk w) ∈ s.accounts)
      (has : ∀ c ∈ cs, StepWindOut.Held H s auth h w c)
      (funded : StepWindOut.CoveredBy H s h w ⟨v, fun _ => 0, [], fun _ => 0⟩ cs)
      (past : StepWindOut.History H Q N auth addr h ⟨v, fun _ => 0, [], fun _ => 0⟩ cs x ds) :
      Unwound H Q N addr cfg start s v (.step h w auth cells x ds)

def RightsSafe (H : Comp) (Q : Asked) (cfg : Config) (start s : L2State) : Snapshot → Prop
  | .port k w rates x =>
    Covers cfg k w rates x ∧ ∀ kind ∈ rates.kinds,
      let a := cfg.subAsset k kind
      (redeemed a x.burnt : Int) ≤ bearerCirculating k s.accounts a ∧
      bearerCirculating k s.accounts a = -net w.port a
  | .step h w auth cells x ds =>
    (∀ k a, isHomeSubAsset cfg k a = true → net (StepRightsBook.balances H start cells) a = 0 →
      StepRightsBook.heldOutside H s cells k a + StepRightsBook.issuerBalance H s cells k a = 0) ∧
    StepWindOut.CoveredBy H s h w x ds ∧
    (∀ c ∈ ds, StepWindOut.Redeem H Q auth h x c) ∧
    ∀ order, ds.Perm order → ∃ y, StepWindOut.Redeemed H Q auth h x order y ∧
      y.vault.lamports + StepWindOut.total ds = x.vault.lamports ∧
      (∀ a, y.received a = x.received a + StepWindOut.dueTo ds a) ∧
      ∀ i, y.burnt i = x.burnt i + StepWindOut.unitsAt h ds i

/-- Retain the accounting invariant as claims leave. In particular this
lets the *whole remaining list* exit together after any prefix. -/
theorem remaining_claims {h w auth x y cs ds}
    (nb : ¬ Broken H Q) (u : Under H Q (x : StepWindOut.Frozen).vault s)
    (venue : (wide h, .vk w) ∈ s.accounts)
    (has : ∀ c ∈ cs, StepWindOut.Held H s auth h w c)
    (cover : StepWindOut.CoveredBy H s h w x cs)
    (past : StepWindOut.History H Q N auth addr h x cs y ds) :
    Under H Q y.vault s ∧ StepWindOut.CoveredBy H s h w y ds ∧
      ∀ c ∈ ds, StepWindOut.Held H s auth h w c := by
  induction past with
  | here => exact ⟨u, cover, has⟩
  | redeem _ order _ ih =>
    obtain ⟨u', covered, held⟩ := ih
    obtain ⟨_, _, _, _, _, _, _, u'', next⟩ := StepWindOut.unilateral nb u' venue
      (held _ (order.mem_iff.mpr List.mem_cons_self)) (StepWindOut.reorder covered order)
    exact ⟨u'', next, fun c hc => held c (order.mem_iff.mpr (List.mem_cons_of_mem _ hc))⟩
  | other _ m apart places marks ih =>
    obtain ⟨u', covered, held⟩ := ih
    obtain ⟨u'', next⟩ := StepWindOut.others_paid nb u' covered m apart places marks
    exact ⟨u'', next, held⟩

/-- Ordinary port redemption remains executable for the entire quantity
of any fresh, positively valued burn that fits the remaining pool record.
The updated issuer still covers every other unredeemed unit. -/
def PortExit (H : Comp) (Q : Asked) (N : Native M) (addr : Dg)
    (cfg : Config) (s : L2State) : Snapshot → Prop
  | .step .. => True
  | .port k w rates x =>
    ∀ {kp wp}, (kp, .vk wp) ∈ s.accounts →
    ∀ {to nf₀ nf₁ kind q n},
      N.proves (nar wp.vk) (rightBurn H addr (nar kp) (nar k) to
        (stand x.v.went (slot kp) (nar wp.commitment)) nf₀ nf₁ kind q n) = true →
      N.proves (nar w.vk) (rightPays H addr (nar kp) (nar k) to (nar w.commitment)
        nf₀ nf₁ kind q n) = true →
      q < 2 ^ 64 ∧ n < 2 ^ 64 →
      (slot kp, nf₀) ∉ x.marks ++ x.v.shown ∧ (slot kp, nf₁) ∉ x.marks ++ x.v.shown →
      (slot k, nf₀) ∉ x.marks ++ x.v.shown ∧ (slot k, nf₁) ∉ x.marks ++ x.v.shown →
      nf₀ ≠ nf₁ → 0 < q ∧ 0 < n →
      (out (burntOf (cfg.subAsset k kind) x.burnt) (slot kp) + q : Int) ≤
        net wp.port (cfg.subAsset k kind) →
      ∀ now, n = q * rates.rate kind ∧ ∃ y,
        FrozenSubAssetUnwind H Q N cfg addr now x [(to, n)] y ∧
        y.burnt = (cfg.subAsset k kind, slot kp, q) :: x.burnt ∧
        y.marks = (slot kp, nf₁) :: (slot kp, nf₀) :: x.marks ∧
        out y.v.escaped (slot k) = out x.v.escaped (slot k) + n ∧ Covers cfg k w rates y

open PanZk.Pool.NoteLedger (Notes)
open ShieldedFrozenExit (ExitOpen)

/-- Live notes fit the same residual pool balance charged by the global
inequality. Identifying the pool's debits with its spends is essential. -/
def NotesFit (s : L2State) (v : Vault) : Prop :=
  ∀ {k w}, (k, .vk w) ∈ s.accounts →
    ∀ {queries d scope} {initial now : Notes} {debits},
      ShieldedFrozenExit.Behind queries d scope initial debits now →
      initial.live ShieldedFrozenExit.lamports ≤ lam (.vk w) →
      out v.escaped (slot k) = debits.paid →
      now.live ShieldedFrozenExit.lamports ≤ lam (.vk w) - out v.escaped (slot k) ∧
      now.live ShieldedFrozenExit.lamports + still v.untaken v.inbox v.reclaimed +
        still v.exits 0 v.claimed ≤ v.lamports

theorem cash_notes (safe : CashSafe s v) : NotesFit s v := by
  intro k w here queries d scope initial now debits behind funded paid
  have h := behind.worth
  have pool := stays_ge (m := v.escaped) here
  change lam (.vk w) - out v.escaped (slot k) ≤ stays s.accounts v.escaped at pool
  have total := safe.1
  omega

/-- A finished shielded spend leaves both the note book and the entire
physical vault solvent, subject to the note-opening collision alternative. -/
theorem notes_exit {k w} {queries d scope} {initial now : Notes} {debits : ShieldedFrozenExit.Left}
    {to nf₀ nf₁ : Dg} {n time : Nat}
    (nb : ¬ Broken H Q) (reach : Reached H Q N addr v) (frozen : v.frozen = true)
    (u : Under H Q v s) (here : (k, .vk w) ∈ s.accounts)
    (seen : SpendSeen N H queries d scope addr (nar k) (nar w.vk)
      (stand v.went (slot k) (nar w.commitment)) initial)
    (funded : initial.live ShieldedFrozenExit.lamports ≤ lam (.vk w))
    (behind : ShieldedFrozenExit.Behind queries d scope initial debits now)
    (paid : out v.escaped (slot k) = debits.paid)
    (marks : ∀ m ∈ debits.marks, ∃ nf : Dg, nf.words = m ∧ (slot k, nf) ∈ v.shown)
    (shown : N.proves (nar w.vk) (noteOut H addr (nar k) to
      (stand v.went (slot k) (nar w.commitment)) nf₀ nf₁ n) = true)
    (fresh : (slot k, nf₀) ∉ v.shown ∧ (slot k, nf₁) ∉ v.shown)
    (positive : 0 < n) (word : n < 2 ^ 64) :
    (∃ v' left remaining, Moves H Q N addr time v [(to, n)] v' ∧ CashSafe s v' ∧
      ShieldedFrozenExit.Behind queries d scope initial left remaining ∧
      remaining.live ShieldedFrozenExit.lamports ≤ lam (.vk w) - out v'.escaped (slot k)) ∨
    ∃ o : ExitOpen d scope, ∃ y ∈ [o.in₀, o.in₁], PanZk.Pool.NoteLedger.Break queries d initial.made y := by
  rcases a_frozen_vault_pays_every_note (now := time) nb reach frozen u here seen funded behind paid
      marks shown fresh positive word with ⟨v', left, remaining, m, _, u', good, payment, _⟩ | collision
  · have safe := cash_of_books u' (.reached nb (.then_ time reach m) u')
    exact .inl ⟨v', left, remaining, m, safe, good, (cash_notes safe here good funded payment).1⟩
  · exact .inr collision

#assert_std_axioms cash_notes notes_exit


/-! ## Mint reserves

The bridge has its own records of the accounts away from Solana. Match
the remaining token accounts by key and contents, allowing other ledgers
to share the reserve. No numerical bound on the reserve is an input. -/

namespace Mint
set_option exponentiation.threshold 512
open TokenHomes (Books Side)

def token : TokenHomes.Holds Account Asset
  | .svm _ t _ => t
  | _ => none

def pending (s : L2State) (returned : List Key) : List (Key × Side Account) :=
  (s.accounts.filter fun e => (token e.2).isSome && !returned.contains e.1).map
    fun e => (e.1, .away e.2)

def fetch (b : Books Key Account Asset) (k : Key) (a : Account) : Books Key Account Asset :=
  ⟨TokenHomes.put k (.home a) b.at_, fun m => b.reserve m - TokenHomes.held token m a⟩

def Covered (s : L2State) : Prop :=
  ∀ {origin : Ledger} {runs : List (AccountHomes.Change Key Account) → Prop}
    {b : Books Key Account Asset}, (origin.map Prod.fst).Nodup →
    TokenHomes.Steps token runs (TokenHomes.opened origin) b →
    ∀ returned other, (pending s returned ++ other).Perm b.at_ →
      (∀ m, TokenHomes.away token m (pending s returned) + TokenHomes.away token m other =
        b.reserve m) ∧
      ∀ k a, (k, Side.away a) ∈ pending s returned →
        TokenHomes.Step token runs b (fetch b k a) ∧
        (k, Side.home a) ∈ (fetch b k a).at_ ∧
        (∀ m, (fetch b k a).reserve m + TokenHomes.held token m a = b.reserve m) ∧
        TokenHomes.Backed token (fetch b k a)

theorem sum_perm {l r : List Nat} (perm : l.Perm r) : l.sum = r.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

theorem covered (s : L2State) : Covered s := by
  intro origin runs b unique run returned other same
  have books := (TokenHomes.opened_backed unique).steps run
  constructor
  · intro m
    rw [← TokenHomes.token_away_balances_sum_eq_reserve unique run m]
    unfold TokenHomes.away
    rw [← List.sum_append, ← List.map_append]
    exact sum_perm (same.map _)
  · intro k a mem
    have there := same.mem_iff.mp (List.mem_append_left _ mem)
    have enough (m : Asset) : TokenHomes.held token m a ≤ b.reserve m :=
      (books.eq m) ▸ TokenHomes.held_le_away m there
    have go : TokenHomes.Step token runs b (fetch b k a) := .fetch b k a there enough
    exact ⟨go, List.mem_map.mpr ⟨_, there, ite_eq_left rfl⟩,
      fun m => Nat.sub_add_cancel (enough m), books.step go⟩

/-- Two token accounts leave at the same mint. The first returns with
four. The entire remaining reserve of six can still pay the second. -/
def coin (n : Nat) : Account := .svm 2 (some (7#64, n)) 0#400
def accounts : Ledger := [(1#400, coin 4), (2#400, coin 6)]
def origin : Books Key Account Asset := TokenHomes.opened accounts
def sent₁ : Books Key Account Asset :=
  ⟨TokenHomes.put 1#400 (.away (coin 4)) origin.at_, fun m => origin.reserve m + TokenHomes.held token m (coin 4)⟩
def sent₂ : Books Key Account Asset :=
  ⟨TokenHomes.put 2#400 (.away (coin 6)) sent₁.at_, fun m => sent₁.reserve m + TokenHomes.held token m (coin 6)⟩
def afterFirst := fetch sent₂ 1#400 (coin 4)
def ledger : L2State := ⟨accounts, [], [(native, 4)], 0, 0, [], 0, 0⟩

theorem early_return :
    TokenHomes.Steps token (fun _ => False) origin afterFirst ∧ afterFirst.reserve 7#64 = 6 ∧
    TokenHomes.Step token (fun _ => False) afterFirst (fetch afterFirst 2#400 (coin 6)) ∧
    (fetch afterFirst 2#400 (coin 6)).reserve 7#64 = 0 ∧
    TokenHomes.Backed token (fetch afterFirst 2#400 (coin 6)) := by
  have a : TokenHomes.Step token (fun _ => False) origin sent₁ :=
    .leave origin 1#400 (coin 4) (.head _)
  have run : TokenHomes.Steps token (fun _ => False) origin afterFirst :=
    .cons a (.cons (.leave _ 2#400 (coin 6) (.tail _ (.head _)))
      (.cons (.fetch sent₂ 1#400 (coin 4) (.head _) (fun m => by
        change TokenHomes.held token m (coin 4) ≤
          (0 + TokenHomes.held token m (coin 4)) + TokenHomes.held token m (coin 6)
        omega)) (.nil _)))
  have matching : (pending ledger [1#400] ++ [(1#400, Side.home (coin 4))]).Perm afterFirst.at_ :=
    List.Perm.swap _ _ []
  obtain ⟨pays, _, _, ok⟩ := (@covered ledger accounts (fun _ => False) afterFirst
    (by decide) run [1#400] [(1#400, Side.home (coin 4))] matching).2 2#400 (coin 6) (.head _)
  exact ⟨run, rfl, pays, rfl, ok⟩

#assert_std_axioms sum_perm covered early_return
end Mint

/-- Net flows on every asset, one-for-one coverage at a tracked bridge,
and physical coverage after arbitrary allowed exits. The last inequality
leaves every unclaimed exit and untaken deposit intact. -/
structure FinancialSafety (H : Comp) (Q : Asked) (cfg : Config) (start s : L2State)
    (x : Snapshot) : Prop where
  flows : ∀ a, cfg.counted a = true → supply s a - supply start a = net s.vault a - net start.vault a
  tokens : ∀ a, cfg.bridged a = true → cfg.counted a = true → Unissued cfg start.accounts →
    circulating start a = net start.vault a → ∀ initial final, Tracks start s a initial final →
      circulating s a ≤ (final : Int)
  reserve : Mint.Covered s
  cash : CashSafe s x.vault
  notes : NotesFit s x.vault
  rights : RightsSafe H Q cfg start s x
  combined : ∀ n, Allocation x.vault.escaped s.accounts n →
    still x.vault.untaken x.vault.inbox x.vault.reclaimed +
      still x.vault.exits 0 x.vault.claimed + n ≤ x.vault.lamports

theorem whole_ledger_financial_safety {bs : List (List (Action P))} {x : Snapshot}
    (nb : ¬ Broken H Q) (ran : applyAll cfg be start bs.flatten = some s)
    (reached : Reached H Q N addr v) (frozen : v.frozen = true)
    (history : Unwound H Q N addr cfg start s v x) :
    FinancialSafety H Q cfg start s x ∧ PortExit H Q N addr cfg s x := by
  constructor
  case right =>
    cases history with
    | step => trivial
    | port u venue funded past =>
      intro kp wp pool to nf₀ nf₁ kind q n burn pays word fresh there two positive fits now
      exact every_right_is_paid nb reached frozen u venue funded past pool burn pays word fresh there two positive fits
  have both : CashSafe s x.vault ∧ RightsSafe H Q cfg start s x := by
    cases history with
    | port u venue funded past =>
      obtain ⟨sum, low, charged⟩ :=
        frozen_subasset_unwind_preserves_vault_solvency nb reached frozen u past
      refine ⟨⟨sum, low⟩, past.covers nb venue (kept_at_freeze reached frozen) u funded, ?_⟩
      intro kind hk
      obtain ⟨other, sole⟩ := venue.rights kind hk
      refine ⟨(charged _ _ other sole).1, ?_⟩
      rw [sole.2, get_of_mem_slots u.slots venue.here]
      rfl
    | step u once checked venue has funded past =>
      have sign := StepRightsBook.step_owing_port_conserves_non_home_and_nets_home_rights_to_zero
        ran u.good once checked
      obtain ⟨u', cover, held⟩ := remaining_claims nb u venue has funded past
      exact ⟨cash_of_books u' cover.books,
        fun k a home zero => (sign.2.2.2.2 k a home zero).2.1, cover,
        StepWindOut.never_stranded nb u venue has funded past,
        fun _ order => StepWindOut.all_paid nb venue order u' held cover⟩
  refine ⟨fun a k => solanaSquared_zero_inflation a _ ran k, ?_, Mint.covered s, both.1, cash_notes both.1, both.2,
    fun n alloc => Nat.le_trans (Nat.add_le_add_left alloc.bound _) both.1.1⟩
  intro a bridged counted unissued initial _ _ tracks
  rw [solanaSquared_bridged ran unissued bridged initial counted]
  unfold Tracks at tracks
  omega

#assert_std_axioms append_closed_batch Charge.bound Allocation.bound cash_of_books
  remaining_claims whole_ledger_financial_safety

/-- Consume the actual proof of the last closed batch. The post-state
used for the opening and the issuer is precisely the one extracted by
the L1 verifier. Additional receiver and price checks remain explicit. -/
theorem closed_financial_safety {perm : Permutation} {inst post : Dg} {n : Word}
    {ds es : List Crossing} {bs : List (List (Action Seal))}
    (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg)
    (ran : applyAll cfg (closedBackend H Q perm inst) start bs.flatten = some s)
    (g : Book.Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    (nd : NextDeposits H Q cfg s.inbox ds)
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (proof : ClosedStep H Q perm (rootOf H s) inst post
      (n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))))
    (reached : Reached H Q N addr v) (frozen : v.frozen = true) (root : v.root = post) :
    ∃ acts t, applyAll cfg (closedBackend H Q perm inst) start (bs ++ [acts]).flatten = some t ∧
      rootOf H t = v.root ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map (·.pays H) ∧
      ∀ x, Unwound H Q N addr cfg start t v x →
        FinancialSafety H Q cfg start t x ∧ PortExit H Q N addr cfg t x := by
  obtain ⟨acts, t, replay, endRoot, count, paid, _⟩ := append_closed_batch
    nb bc ran g w ri nd hd he proof
  exact ⟨acts, t, replay, endRoot.trans root.symm, count, paid, fun _ history =>
    whole_ledger_financial_safety (bs := bs ++ [acts]) nb replay reached frozen history⟩

/-- For legs including PayVec, the leg's funding changes the backing by exactly the change
of the agent's obligations on every asset. -/
theorem payment_vector_backed {host : Sovereign.Host M} {terms : Sovereign.Terms}
    {a b : Sovereign.Agent M} {time move} {before after : Balances}
    (good : Sovereign.Good terms a) (assets : Sovereign.AssetsSafe terms a)
    (step : Sovereign.step host terms time a move = some b)
    (funds : ∀ i, net after i = net before i + move.gainAt host terms a i) :
    ∀ i, net after i - b.heldAt i = net before i - a.heldAt i := by
  intro i
  rw [funds, Sovereign.step_heldAt good assets step]
  omega

#assert_std_axioms closed_financial_safety payment_vector_backed

/-! ## A fixed slot known at posting -/

section Deadline
open AccountableLiveness (Desk Duty Rule Since')
open SolanaSquared.Mempool (Sealing Word_ Became)

variable {K X C E ShareVk Share Proof : Type} {n : Nat}
  {S : Sealing K X C E} {R : Rule n ShareVk Nat Share}
  {says : Nat → Word_ K X → Prop} [∀ i w, Decidable (says i w)] {D : Duty Proof}
  {o : Prepaid C E} {clock : Nat} {st : Desk C E n Share}
  {events : List (Nat × Desk C E n Share × Desk C E n Share)}

/-- The slot written at enqueue already includes any gap behind the preceding
post. No future settlement time occurs in this expression. -/
def deadline (o : Prepaid C E) (st : Desk C E n Share) :=
  o.t + st.m.p.window + st.m.p.v.lease + st.m.p.v.wind + 1

theorem same_deadline {now ps st'} (o : Prepaid C E)
    (step : AccountableLiveness.Step S R says D H Q N addr now st ps st') :
    deadline o st' = deadline o st := by
  cases step with
  | rest _ _ mv => cases mv <;> rfl
  | _ => rfl

theorem settlement_clock (h : Since' S R says D H Q N addr clock st) :
    st.m.p.v.settledAt ≤ clock := by
  induction h with
  | opened => exact Nat.le_refl _
  | then_ _ on _ step ih =>
    have earlier := Nat.le_trans ih on
    cases step with
    | settle => exact Nat.le_refl _
    | rest _ _ _ _ _ same => exact same ▸ earlier
    | _ => exact earlier

/-- Even empty batches cannot renew a lease past a pending entry's window. -/
theorem waiting_bound (h : PrepaidRun S R says D H Q N addr o events clock st)
    (waiting : st.m.p.v.inbox ≤ o.i) : st.m.p.v.settledAt ≤ o.t + st.m.p.window := by
  induction h with
  | @post desk _ now prior on _ _ _ _ _ =>
    exact Nat.le_trans (Nat.le_trans (settlement_clock (st := desk) prior) on)
      (Nat.le_trans (desk.m.p.counts_from now) (Nat.le_add_right _ _))
  | @more desk next clk now o es ps prior on _ step ih =>
    cases step with
    | settle who hi exits root proof live forward resolved recorded covered timely =>
      obtain ⟨⟨_, le, port⟩, _⟩ := AccountableLiveness.since_facts prior.since
      have un : hi ≤ o.i := waiting
      have bound := (lease_counts_from port (Nat.le_trans le on)
        (.settle _ hi exits root live forward recorded covered timely) prior.recorded.2.1 un).2.2
      change max (o.t + desk.m.p.window) now ≤
        max (o.t + desk.m.p.window) desk.m.p.v.settledAt at bound
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans bound
        (Nat.max_le.mpr ⟨Nat.le_refl _, ih (Nat.le_trans forward un)⟩))
    | rest _ v' _ _ inbox settled =>
      change v'.inbox ≤ o.i at waiting
      rw [inbox] at waiting
      exact Nat.le_trans (Nat.le_of_eq settled) (ih waiting)
    | _ => exact ih waiting

theorem event_time (h : PrepaidRun S R says D H Q N addr o events clock st) :
    ∀ t before after, (t, before, after) ∈ events → t ≤ clock ∧ deadline o after = deadline o st := by
  induction h with
  | post =>
    intro t before after mem
    cases List.mem_singleton.mp mem
    exact ⟨Nat.le_refl _, rfl⟩
  | more prior on _ step ih =>
    intro t before after mem
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq; exact ⟨Nat.le_refl _, rfl⟩
    · obtain ⟨le, equal⟩ := ih _ _ _ mem
      exact ⟨Nat.le_trans le on, equal.trans (same_deadline _ step).symm⟩

/-- Cut a possibly much longer run just before the first event strictly
past the promised slot. Desk logs are newest first. -/
theorem through_deadline (h : PrepaidRun S R says D H Q N addr o events clock st) :
    ∃ later past t u, events = later ++ past ∧
      PrepaidRun S R says D H Q N addr o past t u ∧
      t ≤ deadline o st ∧ deadline o u = deadline o st ∧
      ∀ e ∈ later, deadline o st < e.1 := by
  induction h with
  | @post desk clk now prior on live x back a fee =>
    refine ⟨[], _, now, _, rfl, .post prior on live x back a fee, ?_, rfl, by simp⟩
    exact Nat.le_trans (desk.m.p.counts_from now) (by unfold deadline; dsimp; omega)
  | @more desk next clk now o es ps prior on live step ih =>
    by_cases late : deadline o next < now
    · obtain ⟨later, past, t, u, eq, earlier, le, same, all⟩ := ih
      have keep := same_deadline o step
      refine ⟨(now, desk, next) :: later, past, t, u, by rw [eq]; rfl, earlier,
        keep.symm ▸ le, same.trans keep.symm, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | mem
      · exact late
      · rw [keep]; exact all _ mem
    · exact ⟨[], _, now, _, rfl, .more prior on live step, Nat.le_of_not_lt late, rfl, by simp⟩

#assert_std_axioms same_deadline settlement_clock waiting_bound event_time through_deadline
end Deadline

/-! ## What a paid receipt means for the caller

A duty checks an entire slice. Its application contract is local to a
single entry and the two roots. The timing result comes from the desk. -/

open ObliviousDirectoryAccount
open SolanaSquaredSecurityCapstone
open FractalSolanaSquared (cnt)
open Dsig.Compiler.SlabSupercompile (Weights)
open Dsig.Compiler.SlabCall (Fns FnOk)

structure Ticket where
  seats : Nat
  faults : Nat
  quorum : Nat
  threshold : Nat
  corrupt : Nat → Bool
  lease : Nat → Nat → Nat → Bool
  signed : Nat → Nat → Nat → Bool
  locked : Nat → Prop
  holds : Nat → Nat → Nat → Bool
  released : Nat → Nat → Bool
  index : Nat
  envelope : Nat

def Ticket.Valid (t : Ticket) (payer : Dg) : Prop :=
  let owner := (fin256OfDg payer).val
  TicketLease.SignsOnce t.seats t.corrupt t.lease ∧ cnt t.seats t.corrupt ≤ t.faults ∧
  t.seats + t.faults + 1 ≤ 2 * t.quorum ∧
  TicketLease.ReleaseRule t.seats t.quorum t.corrupt t.lease t.signed t.locked t.holds t.released ∧
  t.faults < t.threshold ∧ t.threshold ≤ cnt t.seats (t.released t.index) ∧
  TicketLease.Leased t.seats t.quorum t.lease t.index owner ∧
  ∀ e, t.signed owner t.index e = true → e = t.envelope

structure Offer where
  weights : Weights
  fns : Fns
  limits : SkewRatchetBounty.Budgets
  rate : Nat
  read : Dg → SkewRatchetBounty.Contract
  moves : List SkewRatchetBounty.Move
  prizes : Nat
  topUp : Nat

namespace Offer
open SkewRatchetBounty

def funded (o : Offer) (pre : Dg) (amount : Nat) : Contract :=
  ⟨(o.read pre).kernel, (o.read pre).principal + (amount - o.topUp), (o.read pre).bounty + o.topUp⟩

def Checks (o : Offer) (pre post : Dg) (amount : Nat) : Prop :=
  o.topUp ≤ amount ∧ (o.read pre).kernel.direct o.fns = true ∧
  Run o.weights o.fns o.limits o.rate (o.funded pre amount) o.moves o.prizes (o.read post) ∧
  ∀ m ∈ o.moves, (∃ next finder drop, m = .improve next finder drop) ∨ ∃ k, m = .refund k

def Safe (o : Offer) (pre post : Dg) (amount : Nat) : Prop :=
  let a := o.funded pre amount
  let b := o.read post
  b.principal + o.topUp = (o.read pre).principal + amount ∧
  b.bounty + o.prizes + sumOf Move.back o.moves = a.bounty ∧
  o.prizes + o.rate * b.kernel.cost o.weights ≤ o.rate * a.kernel.cost o.weights ∧
  b.kernel.direct o.fns = true ∧
  ∀ pub w₀, FnOk b.kernel.circuit o.fns → (∃ w, a.kernel.circuit.Sat pub w) →
    b.kernel.Given pub w₀ → ∃ w, b.kernel.circuit.Sat pub w ∧
      ∀ i, i < b.kernel.circuit.base.numWords → b.kernel.circuit.run o.fns b.kernel.order w₀ i = w i

theorem safe {o : Offer} {pre post amount} (h : o.Checks pre post amount) : o.Safe pre post amount := by
  obtain ⟨covered, direct, run, only⟩ := h
  have noMore : sumOf Move.toBounty o.moves = 0 := by
    clear run
    generalize o.moves = ms at only ⊢
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      have rest := ih (fun a ha => only a (List.mem_cons_of_mem _ ha))
      rcases only m List.mem_cons_self with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
        simp only [sumOf, Move.toBounty, rest, Nat.zero_add]
  have prizeBook := (books run).2
  rw [noMore, Nat.add_zero] at prizeBook
  have principal := principal_conservation_under_any_ratchet_sequence run only
  change (o.read post).principal = (o.read pre).principal + (amount - o.topUp) at principal
  exact ⟨by omega, prizeBook,
    (prizes_bounded run).1, keeps_direct run direct,
    fun _ _ f sat given => owner_exit_after run direct f sat given⟩

/-- A funded, live bounty really can forbid a full refund. Expiry of
an unprocessed post and a refund from an installed kernel are different. -/
theorem reserved_prize {W fns limits reward} {a b : Contract}
    (positive : 0 < reward * a.kernel.cost W) :
    ¬ Leg W fns limits reward a (.refund a.bounty) b := by
  intro leg
  cases leg with
  | refund n spare => omega
end Offer

inductive Program where
  | payment (to : Key) (read : Dg → L2State)
  | dark (ticket : Ticket) (book : Dsig.DarkCoord.Book) (ties : Nat → Nat)
      (price : Dsig.DarkCoord.RatPrice) (read : Dg → Dsig.DarkCoord.Allocation) (row : Nat)
  | directory (verifier : Verifier) (read : Dg → DirState) (item : ForcedRegItem)
      (enqPayload : List UInt8) (enqPaid : Bool := false) (acts : List DirectoryAction)
  | margin {Ω : Type} (book : TradingBook Ω) (purchase : Purchase Ω)
  | bounty (offer : Offer)

namespace Program
open NoStarvationClearing (checkNoStarveKktCert strictly_in_the_money_never_starved)
open Dsig.DarkCoord (quote feasible surplus)

/-- The verifier obligations on the authenticated slice. A directory clock
is the directory's own clock. Advancing it past the window is explicit. -/
def Checks (payer : Dg) (i : Nat) (pre post : Dg) (d : Deposit) : Program → Prop
  | .payment to read =>
    d.to = to ∧ d.asset = native ∧
    ∃ a b, SolanaSquared.get to (read pre).accounts = some a ∧
      SolanaSquared.get to (read post).accounts = some b ∧ creditTo native d.amount a = some b
  | .dark ticket book ties price read row =>
    ticket.Valid payer ∧ row < book.orders ∧
    checkNoStarveKktCert book ties price (read post) = true
  | .directory verifier read item enqPayload enqPaid acts =>
    DirInv (read pre) ∧ directorySteps verifier (read pre) (.enqueueForced item enqPayload enqPaid :: acts) = some (read post) ∧
    item.enqueuedSlot + (read pre).forceWindow.toNat ≤ (read post).currentSlot.toNat
  | .margin book p => book.order d = some p ∧ book.Checked pre post i d p
  | .bounty offer => offer.Checks pre post d.amount

def Result (payer : Dg) (i : Nat) (pre post : Dg) (d : Deposit) : Program → Prop
  | .payment to read =>
    d.to = to ∧ d.asset = native ∧
    ∃ a b, SolanaSquared.get to (read pre).accounts = some a ∧
      SolanaSquared.get to (read post).accounts = some b ∧
      net b.holds native = net a.holds native + d.amount
  | .dark t b _ p read j =>
    (∀ owner, TicketLease.Leased t.seats t.quorum t.lease t.index owner →
      (fin256OfDg payer).val = owner) ∧
    (∃ version, t.locked version ∧ t.holds version t.index t.envelope = true) ∧
    (quote b p.num j < (p.denom : Int) * b.limit j → (read post).lots j = b.capacity j) ∧
    ∀ other, feasible b other = true → surplus b other ≤ surplus b (read post)
  | .directory verifier read item _ _ acts =>
    ∃ before after payload a b, acts = before ++ .drainForced payload :: after ∧
      directoryStep verifier a (.drainForced payload) = some b ∧ directorySteps verifier b after = some (read post) ∧
      item.enqueuedSlot ≤ a.currentSlot.toNat ∧ a.currentSlot.toNat < item.enqueuedSlot + (read pre).forceWindow.toNat ∧
      ForcedDisposition verifier item payload a b ∧
      ∀ r ∈ b.refusalReceipts, r ∈ (read post).refusalReceipts
  | .margin book p => book.order d = some p ∧ book.Covered pre post i d.amount p
  | .bounty offer => offer.Safe pre post d.amount

theorem result {payer i pre post d p} (h : Checks payer i pre post d p) : Result payer i pre post d p := by
  cases p with
  | payment to read =>
    obtain ⟨dest, asset, a, b, old, new, credit⟩ := h
    refine ⟨dest, asset, a, b, old, new, ?_⟩
    simpa using creditTo_holds credit native
  | dark t b ties price read row =>
    obtain ⟨⟨sign, faults, quorum, release, honest, opened, leased, signed⟩, inside, ok⟩ := h
    exact ⟨fun _ other => TicketLease.one_owner sign faults quorum leased other,
      TicketLease.opened_holds_the_owners_envelope sign faults quorum release honest opened leased signed,
      strictly_in_the_money_never_starved _ _ _ _ ok row inside,
      NoStarvationClearing.no_starve_maximizes_surplus _ _ _ _ ok⟩
  | directory verifier read item _ _ acts =>
    obtain ⟨inv, run, due⟩ := h
    exact enqueued_registration_is_answered acts inv run due
  | margin book p => exact ⟨h.1, h.2.covered⟩
  | bounty offer => exact Offer.safe h
end Program

#assert_std_axioms Offer.safe Offer.reserved_prize Program.result

section Submissions
open AccountableLiveness (Desk Duty Rule)
open SolanaSquared.Mempool (Sealing Word_ Became)
variable {K X C E ShareVk Share Proof : Type} {n : Nat}
  {S : Sealing K X C E} {R : Rule n ShareVk Nat Share}
  {says : Nat → Word_ K X → Prop} [∀ i w, Decidable (says i w)] {D : Duty Proof}
  {o : Prepaid C E} {clock : Nat} {st : Desk C E n Share}
  {events : List (Nat × Desk C E n Share × Desk C E n Share)}

/-- Like `TradingBook.Verified`, this is a contract on the proof checker,
not a promise that a proof or a batch will ever be produced. -/
def ChecksEntry (D : Duty Proof) (o : Prepaid C E) (p : Program) : Prop :=
  ∀ who pre lo hi ds es post proof, D.verifies who pre lo hi ds es post proof = true →
    lo ≤ o.i → o.i < hi → ∀ d, ds[o.i - lo]? = some d → p.Checks o.payer o.i pre post d

theorem entry_result {now before after d} {p : Program}
    (cert : ChecksEntry D o p)
    (step : AccountableLiveness.Step S R says D H Q N addr now before [] after)
    (lo : before.m.p.v.inbox ≤ o.i) (hi : o.i < after.m.p.v.inbox)
    (receipt : SettledSlice D H Q addr before after o.i d) :
    p.Result o.payer o.i before.m.p.v.root after.m.p.v.root d := by
  cases step with
  | settle _ _ _ _ _ _ _ _ _ _ _ proved =>
    exact Program.result (cert _ _ _ _ _ _ _ _ proved lo hi d receipt.1)
  | rest _ _ _ _ inbox =>
    rw [inbox] at hi
    exact absurd hi (Nat.not_lt_of_ge lo)
  | _ => exact absurd hi (Nat.not_lt_of_ge lo)

def Resolution (S : Sealing K X C E) (R : Rule n ShareVk Nat Share)
    (says : Nat → Word_ K X → Prop) [∀ i w, Decidable (says i w)] (D : Duty Proof)
    (H : Comp) (Q : Asked) (N : Native M) (addr : Dg) (o : Prepaid C E)
    (events : List (Nat × Desk C E n Share × Desk C E n Share)) (endSlot : Nat) (p : Program) : Prop :=
  (∃ now before after d, (now, before, after) ∈ events ∧ now ≤ endSlot ∧
    AccountableLiveness.Step S R says D H Q N addr now before [] after ∧
    o.recorded before ∧ before.m.p.v.inbox ≤ o.i ∧ o.i < after.m.p.v.inbox ∧
    Became S n R.t R.keys says o.i o.t now o.order d ∧ d.amount = o.amount ∧
    p.Result o.payer o.i before.m.p.v.root after.m.p.v.root d ∧
    SettledSlice D H Q addr before after o.i d ∧ o.fee ≤ before.purse after.m.p.v.inbox) ∨
  ∃ later past t u, events = later ++ past ∧ (∀ e ∈ later, endSlot < e.1) ∧
    PrepaidRun S R says D H Q N addr o past t u ∧ t ≤ endSlot ∧
    u.m.p.v.inbox ≤ o.i ∧ ReturnOrder S R says D H Q N addr o endSlot u

theorem prepaid_by_deadline {p : Program} (h : PrepaidRun S R says D H Q N addr o events clock st)
    (amount : principal o.order = o.amount) (cert : ChecksEntry D o p) :
    Resolution S R says D H Q N addr o events (deadline o st) p := by
  obtain ⟨later, past, t, u, eq, prior, le, same, after⟩ := through_deadline h
  rcases (no_free_option_and_prepaid_order_nongriefdom prior).2.2 with
    ⟨_, now, a, b, who, d, mem, step, posted, lo, hi, _, resolved, exactAmt, slice, paid, _⟩ |
    ⟨pending, return_⟩
  · exact .inl ⟨now, a, b, d, eq.symm ▸ List.mem_append_right later mem,
      Nat.le_trans (event_time prior _ _ _ mem).1 le, step, posted, lo, hi, resolved,
      exactAmt.trans amount, entry_result cert step lo hi slice, slice, paid⟩
  · refine .inr ⟨later, past, t, u, eq, after, prior, le, pending, return_ _ le (.inr ?_)⟩
    rw [← same, Nat.max_eq_left (waiting_bound prior pending)]
    exact Nat.lt_succ_self _

/-- For a prepaid submission, either the actual batch did what the
application checks or at the deadline the payer can reclaim principal
and fee. For a settled balance the separate inactivity clock applies. -/
theorem whole_system_bounded_liveness {p : Program}
    (history : PrepaidRun S R says D H Q N addr o events clock st)
    (amount : principal o.order = o.amount) (cert : ChecksEntry D o p) :
    Resolution S R says D H Q N addr o events (deadline o st) p ∧
    (∀ {state : L2State} {Ck : PanZk.Bushel.GuardedWallet.Checks} {key to : Dg} {a : Nat},
      ¬ Broken H Q → Under H Q st.m.p.v state →
      SettledHolderWitness H Q N Ck key addr st.m.p.v state to a →
      HolderExitsWithinWindow H Q N addr st.m.p.v to a) := by
  constructor
  · exact prepaid_by_deadline history amount cert
  · intro state Ck key to a nb opening wit
    obtain ⟨⟨_, _, port⟩, _⟩ := AccountableLiveness.since_facts history.since
    exact unilateral_l1_exit_of_not_broken nb (port_reached port) opening wit

#assert_std_axioms entry_result prepaid_by_deadline whole_system_bounded_liveness
end Submissions

/-! ## A funded execution

The ordinary-port ledger example has two accounts. Its deposit brings in
ten lamports and the execution issues five units to the pool. Give those
legs a two-outcome dealer reading. The separate three-unit desk fee is
the compile pot, paid to the very finder the desk credits. The five LP
units below are a division of that same ten, never another ten. -/

namespace Execution
open FinancialNonGriefdom.Example
open SkewRatchetBounty (gf192Aos gf192Soa flagshipWeights flagshipBudgets noFns)
set_option exponentiation.threshold 512

def oldBrain : AutonomousBountyLoop.Brain := ⟨gf192Aos.circuit.base, gf192Aos.inputs, gf192Aos.order⟩
def newBrain : AutonomousBountyLoop.Brain := ⟨gf192Soa.circuit.base, gf192Soa.inputs, gf192Soa.order⟩
def finder := wide (tag 80)
def improvement : AutonomousBountyLoop.Claim := ⟨oldBrain, newBrain, finder⟩
def ask : AutonomousBountyLoop.Asks := ⟨flagshipWeights, 1, 6⟩

theorem direct_start : gf192Aos.direct noFns = true :=
  SkewRatchetBounty.direct_of_checkL (l := [8, 11, 7, 10, 6, 9, 0, 1, 2, 3, 4, 5])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

theorem valid_improvement : improvement.Holds ask := by
  have direct := SkewRatchetBounty.gf192Soa_direct
  unfold SkewRatchetBounty.Kernel.direct at direct
  simp only [Bool.and_eq_true] at direct
  have runs := direct.1.1
  refine ⟨SkewRatchetBounty.gf192_same, ?_, by decide +kernel, by decide⟩
  simp only [AutonomousBountyLoop.Brain.runs, Bool.and_eq_true]
  exact ⟨⟨runs, by decide⟩, by decide⟩

/-- Only this verified optimization is installed by this checker. -/
def checker : AutonomousBountyLoop.Checker ask Unit :=
  ⟨fun _ => improvement, fun _ => true, fun _ _ => valid_improvement⟩

def rule : ScoringDealer.DealerRule :=
  ⟨⟨fun _ => 0, fun _ _ _ => Int.natCast_nonneg _⟩, 1, 1, 10000, fun _ => ScoringDealer.founded 0 2⟩

def market : AutopoieticVenue.Terms Unit Bool :=
  { home := 0#400, share := fun _ => 7#64, assets := [native, 7#64, 8#64]
    quote := native, reward := 9#64, compileBps := 10000, keeperBps := 0, bpsOk := by decide
    floor := 0, epochCap := 5, epochSlots := 10, lp := ⟨40, 40⟩, feeds := [], keeper := ⟨2, 1, 5⟩
    asks := ask, checker := checker, tip := fun _ => none, displays := fun _ _ _ => false
    swap := AutopoieticVenue.dealerSwap rule, opens := fun _ _ => false }

def desk₀ : AutopoieticVenue.Venue :=
  { vault := { reserves := [0, 5, 0], cohorts := [⟨0, 0, 0, 5⟩] }, brain := oldBrain }
def trade : AutopoieticVenue.Move Unit Bool := .trade [10, 0, 0] 3
def replace : AutopoieticVenue.Move Unit Bool := .compile ⟨finder, improvement, ()⟩
def desk₁ := ((desk₀.step market 0 trade).getD (desk₀, [])).1
def flow₁ := ((desk₀.step market 0 trade).getD (desk₀, [])).2
def desk₂ := ((desk₁.step market 0 replace).getD (desk₁, [])).1
def flow₂ := ((desk₁.step market 0 replace).getD (desk₁, [])).2

theorem trade_step : desk₀.step market 0 trade = some (desk₁, flow₁) := by
  have ok : (desk₀.step market 0 trade).isSome = true := by decide +kernel
  unfold desk₁ flow₁
  cases e : desk₀.step market 0 trade with
  | none => rw [e] at ok; cases ok
  | some => rfl

theorem upgrade_step : desk₁.step market 0 replace = some (desk₂, flow₂) := by
  have ok : (desk₁.step market 0 replace).isSome = true := by decide +kernel
  unfold desk₂ flow₂
  cases e : desk₁.step market 0 replace with
  | none => rw [e] at ok; cases ok
  | some => rfl

theorem trade_run : AutopoieticVenue.Run market desk₀ (flow₁ ++ flow₂) desk₂ :=
  .cons trade_step (by simpa only [List.append_nil] using
    (AutopoieticVenue.Run.cons upgrade_step (.nil desk₂)))

theorem good_desk : AutopoieticVenue.Good market desk₀ := by
  refine ⟨⟨?_, ?_⟩, by decide, rfl⟩ <;>
    simp [desk₀, AutopoieticVenue.owed]

def splitNotes (_ : AutopoieticVenue.Cohort) := [2, 3]

theorem pool_charge : Charge 10 10 := by
  have p := Charge.lp trade_run good_desk (by decide +kernel) splitNotes
    (by change ∀ c ∈ [AutopoieticVenue.Cohort.mk 0 0 0 5], _; simp [splitNotes])
    (r := 10) (by decide +kernel)
  exact p

def bounty : Offer :=
  ⟨flagshipWeights, noFns, flagshipBudgets, 1,
    fun r => if r = tag 70 then ⟨gf192Aos, 0, purchase.fee⟩ else ⟨gf192Soa, 10, 0⟩,
    [.improve gf192Soa finder 3], 3, 0⟩

theorem bounty_check : bounty.Checks (tag 70) (tag 66) 10 := by
  obtain ⟨cert, _, _, leg, _⟩ :=
    SkewRatchetBounty.flagship_taken (fun _ => 0#400) finder 10 3 1 (by decide)
  refine ⟨by decide, direct_start, ?_, ?_⟩
  · exact SkewRatchetBounty.Run.cons leg (.nil _)
  · intro m hm
    cases List.mem_singleton.mp hm
    exact .inl ⟨_, _, _, rfl⟩

theorem duty_checks : ChecksEntry duty purchase (.bounty bounty) := by
  intro who pre lo hi ds es post proof ok _ _ d at_
  simp only [duty, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, _⟩, rfl⟩, _⟩, rfl⟩, _⟩, _⟩ := ok
  obtain rfl := Option.some.inj at_
  exact bounty_check

def batches : List (List (Action Nat)) := [actions.take 1, actions.drop 1]

theorem port_run : applyAll config verifier initial batches.flatten = some issued := issuance

theorem rated_venue : Venue compress asked reader config (tag 90) issued 0#400 venue terms := by
  refine ⟨List.mem_cons_self, shut, by decide, fun k hk => (rights k hk).1, ?_, rated⟩
  intro k hk
  obtain ⟨own, br, na, no, un, sup, va⟩ := rights k hk
  exact ⟨na, subAsset_sole_issuer_backed (by simp [isHomeSubAsset, own, br, na]) no
    port_run (by decide) un ports sup va (k := counted_of rfl)⟩

def initialCover := Covers config 0#400 venue terms ⟨frozen.m.p.v, [], []⟩
theorem covered : initialCover := ⟨by kernel_decide, by intro e he; cases he⟩

theorem at_vault : Reached compress asked reader (tag 90) frozen.m.p.v := by
  obtain ⟨⟨_, _, port⟩, _⟩ := AccountableLiveness.since_facts history.since
  exact port_reached port

def settledSafety (x : Frozen) :=
  FinancialSafety compress asked config initial issued (.port 0#400 venue terms x)

theorem port_exit :
    settledSafety ⟨frozen.m.p.v, [], []⟩ ∧
    ∃ x, FrozenSubAssetUnwind compress asked reader config (tag 90) 4
      ⟨frozen.m.p.v, [], []⟩ [(purchase.payer, 10)] x ∧
      x.burnt = [(7#64, slot 1#400, 5)] ∧ x.v.lamports = 0 ∧ settledSafety x := by
  have atFreeze := whole_ledger_financial_safety (bs := batches) sound port_run at_vault rfl
    (.port beneath rated_venue covered .here)
  obtain ⟨_, x, paid, burnt, _, _, _⟩ := atFreeze.2 (kp := 1#400) (wp := pool)
    (to := purchase.payer) (nf₀ := tag 91) (nf₁ := tag 92) (kind := 7#64) (q := 5) (n := 10)
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 4
  have empty : x.v.lamports = 0 := by
    cases paid with
    | other _ _ _ _ _ _ => cases burnt
    | redeemSubAssetNote => rfl
  exact ⟨atFreeze.1,
    x, paid, burnt, empty, (whole_ledger_financial_safety (bs := batches) sound port_run at_vault rfl
      (.port beneath rated_venue covered (.then_ 4 .here paid))).1⟩

#assert_std_axioms direct_start valid_improvement trade_step upgrade_step trade_run good_desk
  pool_charge bounty_check duty_checks port_run rated_venue covered at_vault port_exit

/-- The fee in the desk, the prize in the kernel account and the venue's
compile pot describe the same transfer. The net changes to the two traded
assets are exactly the two changes to the issuer's port. -/
def Matched : Prop :=
  desk₀.step market 0 trade = some (desk₁, flow₁) ∧
  desk₁.step market 0 replace = some (desk₂, flow₂) ∧
  desk₁.compilePot = purchase.fee ∧ desk₂.compilePot = 0 ∧ desk₂.brain = newBrain ∧
  net flow₂ native = -(bounty.prizes : Int) ∧
  frozen.earned = [(nar finder, bounty.prizes)] ∧
  bounty.Checks (tag 70) (tag 66) purchase.amount ∧
  bounty.Safe (tag 70) (tag 66) purchase.amount ∧
  SkewRatchetBounty.Move.credit 1 (wide purchase.payer) (bounty.funded (tag 70) purchase.amount)
    (.improve SkewRatchetBounty.gf192Soa finder 3) = some (finder, purchase.fee) ∧
  net (flow₁ ++ flow₂) native = net venue.port native ∧
  net (flow₁ ++ flow₂) 7#64 = net venue.port 7#64 ∧
  desk₂.vault.depth = bearerCirculating 0#400 issued.accounts 7#64 ∧
  desk₂.vault.reserves.headD 0 = lam (.vk venue) ∧
  Allocation frozen.m.p.v.escaped issued.accounts 10

theorem matched : Matched := by
  refine ⟨trade_step, upgrade_step, rfl, rfl, rfl, rfl, rfl, bounty_check, Offer.safe bounty_check,
    rfl, rfl, rfl, ?_, rfl, ?_⟩
  · kernel_decide
  · exact .cons pool_charge (by decide) (.cons (.cash 0) (by decide) .nil)

/-- The same entry, stopped immediately after posting. The owner can
reclaim ten and recover the three-unit fee credit in slot six. -/
def haltedLog := [(0, opened, Example.posted)]
def HaltedRefund : Prop :=
  PrepaidRun sealing AccountableLiveness.four votes duty compress asked reader (tag 90)
    purchase haltedLog 0 Example.posted ∧ deadline purchase Example.posted = 6 ∧
  ReturnOrder sealing AccountableLiveness.four votes duty compress asked reader (tag 90)
    purchase 6 Example.posted

theorem halted_refund : HaltedRefund := by
  have h : PrepaidRun sealing AccountableLiveness.four votes duty compress asked reader
      (tag 90) purchase haltedLog 0 Example.posted :=
    .post (.opened _ _ _ _ _ _ _) (Nat.le_refl _) rfl _ _ _ _
  exact ⟨h, rfl, h.return_order (now := 6) (by decide) (by decide) (.inr (by decide))⟩

/-- Application readings of the two roots fixed by the example's proof checker. -/
def readVenue (root : Dg) := if root = tag 70 then desk₀ else desk₂

def Executed (before after : Counter) : Prop :=
  (0, before, after) ∈ trace ∧
  AccountableLiveness.Step sealing AccountableLiveness.four votes duty compress asked reader (tag 90)
    0 before [] after ∧
  purchase.recorded before ∧ before.m.p.v.inbox ≤ purchase.i ∧ purchase.i < after.m.p.v.inbox ∧
  dep.amount = purchase.amount ∧ deadline purchase after = 6 ∧
  SettledSlice duty compress asked (tag 90) before after purchase.i dep ∧
  Program.Result purchase.payer purchase.i before.m.p.v.root after.m.p.v.root dep (.bounty bounty) ∧
  after.m.p.v.root = rootOf compress issued ∧ after.m.p.v.root = frozen.m.p.v.root ∧
  AutopoieticVenue.Run market (readVenue before.m.p.v.root) (flow₁ ++ flow₂) (readVenue after.m.p.v.root) ∧
  (readVenue before.m.p.v.root).brain.whole = (bounty.read before.m.p.v.root).kernel.circuit ∧
  (readVenue after.m.p.v.root).brain.whole = (bounty.read after.m.p.v.root).kernel.circuit ∧
  (readVenue after.m.p.v.root).brain = newBrain ∧
  (bounty.read after.m.p.v.root).principal = lam (.vk venue) ∧
  after.earned = [(nar finder, bounty.prizes)] ∧ Matched

theorem executed : Executed resolved settled := by
  have verifies : duty.verifies (tag 80) resolved.m.p.v.root resolved.m.p.v.inbox 1
      (AccountableLiveness.slice resolved.m.q.outs resolved.m.p.v.inbox 1) [] (tag 66) 1 = true :=
    by kernel_decide
  have step : AccountableLiveness.Step sealing AccountableLiveness.four votes duty compress asked reader
      (tag 90) 0 resolved [] settled :=
    .settle resolved (tag 80) 1 [] (tag 66) 1 rfl (by decide) (by decide)
      (by decide) (by decide) (by intros; contradiction) verifies (.inl rfl)
  have receipt : SettledSlice duty compress asked (tag 90) resolved settled purchase.i dep :=
    settled_slice (before := resolved) (now := 0) (by decide) (by decide) rfl verifies
  exact ⟨.tail _ (.head _), step, ⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, rfl, rfl,
    receipt, entry_result duty_checks step (by decide) (by decide) receipt,
    beneath.root, rfl, trade_run, rfl, rfl, rfl, rfl, rfl, matched⟩

#assert_std_axioms executed

def PaidAndSafe : Prop :=
  PrepaidRun sealing AccountableLiveness.four votes duty compress asked reader (tag 90)
    purchase trace 3 frozen ∧
  Resolution sealing AccountableLiveness.four votes duty compress asked reader (tag 90)
    purchase trace 6 (.bounty bounty) ∧
  Executed resolved settled ∧
  applyAll config verifier initial batches.flatten = some issued ∧
  frozen.m.p.v.root = rootOf compress issued ∧
  settledSafety ⟨frozen.m.p.v, [], []⟩ ∧
  ∃ x, FrozenSubAssetUnwind compress asked reader config (tag 90) 4
    ⟨frozen.m.p.v, [], []⟩ [(purchase.payer, 10)] x ∧
    x.burnt = [(7#64, slot 1#400, 5)] ∧ x.v.lamports = 0 ∧ settledSafety x

theorem paid_and_safe : PaidAndSafe :=
  ⟨history, (whole_system_bounded_liveness history rfl duty_checks).1,
    executed, port_run, beneath.root, port_exit⟩

#assert_std_axioms matched halted_refund paid_and_safe
end Execution

namespace Cells
open StepWindOut.Example

/-- Top up an issuer that already has the registered cells. The previous
issuance is witnessed by `StepWindOut.Example.issuance`. No redemption
is enabled until the deposit has reached the issuer. -/
def incoming : Deposit := ⟨native, 10, wide venueKey, none, none, none⟩
def funding := { config with deposits := [incoming] }
def prior : L2State :=
  { issued with
    accounts := (wide venueKey, .vk { venueAcc with port := [] }) :: issued.accounts.tail
    inbox := 0, vault := [], slot := 4 }
def batches : List (List (Action Nat)) := [[.deposit], [.tick]]
def first : StepWindOut.Frozen := ⟨vault, fun _ => 0, [], fun _ => 0⟩
def second := StepWindOut.pay first venueKey ofAlice

theorem reads_same (c : Cell) : c.read comp prior = c.read comp issued := by
  unfold StepRightsBook.Cell.read
  by_cases h : wide venueKey = c.key comp
  · rw [show SolanaSquared.get (c.key comp) prior.accounts =
        some (.vk { venueAcc with port := [] }) from by rw [← h]; rfl,
      show SolanaSquared.get (c.key comp) issued.accounts =
        some (.vk venueAcc) from by rw [← h]; rfl]
    rfl
  · have same : SolanaSquared.get (c.key comp) prior.accounts =
        SolanaSquared.get (c.key comp) issued.accounts := by
      simp only [prior, issued, world, List.tail_cons, SolanaSquared.get, h, ite_false]
    rw [same]
    rfl

theorem carried : StepRightsBook.Checked funding comp cells prior issued := by
  have cover := issuance.post
  have ok : StepRightsBook.Covered funding comp cells issued := ⟨cover.signs, cover.complete⟩
  refine .cons ?_ ⟨Dg.zero, 5#64, [], [], .nil, rfl, ?_, ?_, ?_, rfl⟩ (.nil _ ok)
  · constructor
    · refine List.all_eq_true.mpr fun c hc => ?_
      simpa only [StepRightsBook.valid, reads_same] using List.all_eq_true.mp ok.signs c hc
    · intro c nz
      exact ok.complete c (by rwa [← reads_same])
  · intro m hm; cases hm
  · intro m hm; cases hm
  · simp [reads_same]

def readState (r : Dg) := if r = root then issued else prior
def instruction : Program := .payment (wide venueKey) readState
def duty : AccountableLiveness.Duty Unit :=
  ⟨fun _ => tag 80, 0, fun _ pre lo hi ds es post _ =>
    decide (pre = Dg.zero ∧ lo = 0 ∧ hi = 1 ∧ ds = [incoming] ∧ es = [] ∧ post = root)⟩
def order : Prepaid Nat Nat := ⟨0, 0, .clear incoming, aliceKey, 10, 1⟩
abbrev Counter := AccountableLiveness.Desk Nat Nat 4 Nat
def original : Counter :=
  ⟨⟨⟨⟨[], 0, [], Dg.zero, 0, 1, 1, false, [], [], [], [], 0, []⟩, [], 1, 0⟩, ⟨[], []⟩⟩,
    ⟨fun _ => 1000, fun _ => 0, 0, [], 0⟩, [], 0, [], 0, fun _ _ => none⟩
def sent := original.posted 0 order.order aliceKey 10 1
def opened : Counter := { sent with m := ⟨sent.m.p, { sent.m.q with outs := [incoming] }⟩ }
def paid := opened.settled duty 1 (tag 80) 1 [] root
def pending := paid.posted 1 (.clear ⟨native, 2, wide poolKey, none, none, none⟩) poolKey 2 0
def trace := [(1, paid, pending), (1, opened, paid), (0, sent, opened), (0, original, sent)]
abbrev testSealing := FinancialNonGriefdom.Example.sealing
abbrev votes := FinancialNonGriefdom.Example.votes

theorem recorded :
    PrepaidRun testSealing AccountableLiveness.four votes duty comp asked reader (tag 90) order trace 1 pending := by
  have a : PrepaidRun testSealing AccountableLiveness.four votes duty comp asked reader (tag 90) order _ 0 sent :=
    .post (.opened _ _ _ _ _ _ _) (Nat.le_refl _) rfl _ _ _ _
  have b : PrepaidRun testSealing AccountableLiveness.four votes duty comp asked reader (tag 90) order _ 0 opened :=
    .more a (Nat.le_refl _) rfl (.resolve sent _ (.pass _ 0 incoming rfl) rfl (by intros; contradiction))
  have c : PrepaidRun testSealing AccountableLiveness.four votes duty comp asked reader (tag 90) order _ 1 paid :=
    .more b (Nat.zero_le _) rfl (.settle opened (tag 80) 1 [] root () rfl (by decide) (by decide)
      (by decide) (by decide) (by intros; contradiction) (by decide) (.inl rfl))
  exact .more c (Nat.le_refl _) rfl (.post paid _ poolKey 2 0 rfl)

theorem verified : ChecksEntry duty order instruction := by
  intro who pre lo hi ds es post proof accepted low high d hit
  simp only [duty, decide_eq_true_eq] at accepted
  obtain ⟨rfl, rfl, rfl, rfl, _, rfl⟩ := accepted
  obtain rfl := Option.some.inj hit
  exact ⟨rfl, rfl, .vk { venueAcc with port := [] }, .vk venueAcc, rfl, rfl, rfl⟩

/-- One accepted payment and one untaken forced transfer at the same
root. The second depositor exits in slot four after all nodes stop. -/
theorem settled_and_forced :
    Resolution testSealing AccountableLiveness.four votes duty comp asked reader (tag 90) order trace 4 instruction ∧
    Under comp asked pending.m.p.v issued ∧
    HolderExitsWithinWindow comp asked reader (tag 90) pending.m.p.v poolKey 2 ∧
    Moves comp asked reader (tag 90) 4 paid.m.p.v [] vault := by
  have opening : Under comp asked pending.m.p.v issued :=
    ⟨good, within, rooted_asked, rooted.symm, under.backed, under.vault⟩
  have wit : SettledHolderWitness comp asked reader PanZk.Bushel.PqQuorumWallet.toyChecks
      Dg.zero (tag 90) pending.m.p.v issued poolKey 2 :=
    .untakenL1Deposit 1 (by decide) (by decide) rfl (by decide)
  obtain ⟨live, exit⟩ := whole_system_bounded_liveness recorded rfl verified
  exact ⟨live, opening, exit sound opening wit, .windOut _ rfl (by decide)⟩

#assert_std_axioms reads_same recorded verified settled_and_forced

def Remaining : Prop :=
  StepRightsBook.Checked config comp cells before issued ∧
  HolderExitsWithinWindow comp asked reader (tag 90) pending.m.p.v poolKey 2 ∧
  Moves comp asked reader (tag 90) 4 paid.m.p.v [] vault ∧
  applyAll funding FinancialNonGriefdom.Example.verifier prior batches.flatten = some issued ∧
  StepWindOut.Redeem comp asked quoted venueKey first ofAlice ∧
  second.vault.lamports = 6 ∧ second.received (tag 801) = 4 ∧
  FinancialSafety comp asked funding prior issued
    (.step venueKey venueAcc quoted cells second [ofNote]) ∧
  ∃ y, StepWindOut.Redeemed comp asked quoted venueKey second [ofNote] y ∧
    y.vault.lamports = 0 ∧ y.received (tag 802) = 6 ∧ y.burnt debtCell = 10

theorem remaining : Remaining := by
  have replay : applyAll funding FinancialNonGriefdom.Example.verifier prior batches.flatten = some issued := rfl
  have pays : StepWindOut.Redeem comp asked quoted venueKey first ofAlice :=
    (StepWindOut.unilateral sound under (.head _) (held ofAlice (.head _)) covered).1
  have past : StepWindOut.History comp asked reader quoted (tag 90) venueKey first claims second [ofNote] :=
    .redeem .here (.refl _) pays
  have safe := (whole_ledger_financial_safety (bs := batches) sound replay reached rfl
    (.step under once carried (.head _) held covered past)).1
  refine ⟨issuance, settled_and_forced.2.2.1, settled_and_forced.2.2.2, replay, pays, rfl, rfl, safe, ?_⟩
  obtain ⟨y, run, funds, credit, spent⟩ := safe.rights.2.2.2 _ (.refl _)
  refine ⟨y, run, ?_, credit (tag 802), spent debtCell⟩
  change y.vault.lamports + 6 = 6 at funds
  omega

#assert_std_axioms carried remaining
end Cells

namespace Closed
open Dsig.Prelude.CountingGame Dsig.Prelude.FinDist Dsig.Prelude.OracleComp
attribute [local irreducible] capstoneRoBudget

/-- The security capstone's closed batch and its halted note-holder game
use separate state roots on a common oracle tape. -/
def Receipts : Prop :=
  (∃ acts t,
    applyAll (bookCfg capstoneH capstoneQ []) (closedBackend capstoneH capstoneQ id capstoneInst)
      capstoneBatchContext.preState acts = some t ∧
    rootOf capstoneH t = capstoneHashes.postRootBatch ∧ w64 acts.length = 1#64) ∧
  HolderExitsWithinWindow capstoneH capstoneQ capstoneNative capstoneVaultAddr
    (mkCapstoneVault capstoneHashes.preRootMulti) capstoneRecipient 150 ∧
  let probs := censorshipExitProbs (by decide : 0 < 16) 4 AnchorVote Bool 2 2 Bool Bool Bool
    capstoneNative capstoneVaultAddr capstoneRecipient 150 capstoneRoBudget 0
    capstoneHostHandler capstoneHaltedEnvComp
  QProb.le probs.2 ⟨capstoneRoBudget * capstoneRoBudget, R256, r256_pos⟩ ∧
  QProb.le QProbAux.one (QProb.add probs.1 ⟨capstoneRoBudget * capstoneRoBudget, R256, r256_pos⟩)

theorem receipts : Receipts := by
  obtain ⟨_, ⟨acts, t, ran, endRoot, len, _⟩, _, _, note, _, _, fail, success, _⟩ :=
    inhabited_solanaSquared_capstone_world
  exact ⟨⟨acts, t, ran, endRoot, len⟩, note, fail, success⟩

#assert_std_axioms receipts
end Closed

namespace Execution
open FinancialNonGriefdom.Example
open SkewRatchetBounty (gf192Aos gf192Soa noFns)
set_option exponentiation.threshold 512

def publicWords : List Word := [1, 2, 4, 3, 6, 12, 2, 4, 8]
def seed (i : Nat) := ([1, 2, 4, 3, 6, 12] : List Word).getD i 0
def assignment (i : Nat) := publicWords.getD i 0

/-- Here the owner actually runs the new schedule on six inputs. -/
theorem runnable :
    gf192Soa.circuit.runOkFast noFns gf192Soa.inputs gf192Soa.order = true ∧
    (∃ w, gf192Aos.circuit.Sat publicWords w) ∧
    (∀ i, i < 9 → gf192Soa.circuit.run noFns gf192Soa.order seed i = assignment i) := by
  have direct := SkewRatchetBounty.gf192Soa_direct
  simp only [SkewRatchetBounty.Kernel.direct, Bool.and_eq_true] at direct
  have sat : gf192Soa.circuit.Sat publicWords assignment :=
    SkewRatchetBounty.sat_rows_of _ rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have first := (SkewRatchetBounty.gf192_same publicWords).mpr ⟨_, sat⟩
  have given : gf192Soa.Given publicWords seed := by
    intro i hi hidx less
    change i < 6 at less
    match i, less with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  exact ⟨direct.1.1, first, SkewRatchetBounty.owner_runs
    (fun _ _ _ h => by simp [gf192Soa] at h) SkewRatchetBounty.gf192Soa_direct sat given⟩

/-- A fully allocated bounty cannot be returned by the live refund opcode.
The fee on a pending prepaid submission can still be recovered. -/
theorem live_refund_limit :
    ∀ after, ¬ SkewRatchetBounty.Leg SkewRatchetBounty.flagshipWeights noFns
      SkewRatchetBounty.flagshipBudgets 1 (bounty.funded (tag 70) 10)
      (.refund purchase.fee) after :=
  fun _ => Offer.reserved_prize (a := bounty.funded (tag 70) 10) (by decide +kernel)

def ticket : Ticket :=
  ⟨4, 1, 3, 3, fun i => i == 3, TicketLease.calmL, TicketLease.calmW,
    fun v => v = 0, fun _ _ e => e == 0, fun _ i => decide (i < 3), 0, 0⟩
def orders := NoStarvationClearing.ladderBook 10 2 fun i =>
  ⟨i == 1, if i = 0 then 7 else 3, 1⟩
def dark : Program := .dark ticket orders id ⟨[5, 5], 1⟩ (fun _ => ⟨fun _ => 1, 0⟩) 0

theorem dark_checked : dark.Checks Dg.zero 0 (tag 70) (tag 66) dep ∧
    dark.Result Dg.zero 0 (tag 70) (tag 66) dep ∧
    Dsig.DarkCoord.quote orders [5, 5] 0 < (1 : Int) * orders.limit 0 := by
  obtain ⟨once, corrupt, q, release, keys, lease, signed⟩ := TicketLease.premises_4_1_3
  have valid : ticket.Valid Dg.zero :=
    ⟨once, corrupt, q, release, by decide, keys, lease, signed⟩
  have ok : dark.Checks Dg.zero 0 (tag 70) (tag 66) dep := ⟨valid, by decide, by kernel_decide⟩
  exact ⟨ok, Program.result ok, by kernel_decide⟩

def directoryVerifier : Verifier :=
  { home := 0#400
    deriveKey := fun _ _ => some 7#400
    certifiedKey := fun _ _ _ => some (.scopedPublic, 7#400)
    pinOf := fun _ => 1#256
    verifyUpdate := fun _ _ _ => false
    sound := by
      intro top stmt proof mode key eq
      cases eq
      exact ⟨.scopedPublic 1#256 [], rfl, rfl⟩ }
def request : ForcedRegItem :=
  { enqueuedSlot := 0, nameKey := 7#400, mode := .scopedPublic, ownerPin := 1#256,
    aeadCtDigest := 2#256, blobDigest := 3#256, leaseExpiry := 0, feeNullifier := 4#256,
    payloadDigest := forcedPayloadDigest [] }
def tailActions : List DirectoryAction := [.drainForced [], .sealBatch 16]
def genesis := DirState.genesis 0#400
def queued : DirState := { genesis with forcedQueue := [request] }
def drained : DirState := { insertValidatedRegistration queued request.nameKey request.mode request.ownerPin
      request.aeadCtDigest request.blobDigest request.leaseExpiry request.feeNullifier with
        forcedQueue := [] }
def dirEnd : DirState :=
  { drained with currentSlot := 16#64, batchSeq := drained.batchSeq + 1#64 }
def registration : Program :=
  .directory directoryVerifier (fun r => if r = tag 70 then genesis else dirEnd) request [] false tailActions

theorem registered :
    registration.Checks Dg.zero 0 (tag 70) (tag 66) dep ∧
    registration.Result Dg.zero 0 (tag 70) (tag 66) dep ∧
    dirEnd.currentSlot = 16#64 ∧ dirEnd.entries.length = 1 ∧ dirEnd.forcedQueue = [] := by
  have opened : forcedPayloadDigest [] = request.payloadDigest := rfl
  have run : directorySteps directoryVerifier genesis (.enqueueForced request [] false :: tailActions) =
      some dirEnd := by
    have hCert : certified directoryVerifier (request.statement genesis) [] = true := by
      simp [certified, ForcedRegItem.statement, directoryVerifier, request]
    have hDom : 0 < request.nameKey.toNat ∧ request.nameKey.toNat < maxKey400 := by
      simp [request, maxKey400]
    have enq : directoryStep directoryVerifier genesis (.enqueueForced request [] false) =
        some { genesis with forcedQueue := [request] } := by
      dsimp only [directoryStep]
      have hEq : (request.enqueuedSlot == genesis.currentSlot.toNat) = true := rfl
      have hLe : decide (request.leaseExpiry < 2 ^ 64) = true := rfl
      have hPay : decide (forcedPayloadDigest [] = request.payloadDigest) = true := decide_eq_true opened
      have hD : decide (0 < request.nameKey.toNat ∧ request.nameKey.toNat < maxKey400) = true := decide_eq_true hDom
      have hM : (!(request.mode == .globalHandle) ||
          (false && decide (0 < directoryVerifier.maxLeaseTerm ∧
            genesis.currentSlot.toNat < request.leaseExpiry ∧
            request.leaseExpiry ≤ genesis.currentSlot.toNat + directoryVerifier.maxLeaseTerm))) = true := rfl
      rw [hEq, hLe, hPay, hCert, hD, hM]
      rfl
    have take : directoryStep directoryVerifier queued (.drainForced []) = some drained := by
      have q : queued.forcedQueue = [request] := rfl
      simp only [directoryStep, q]
      rw [ite_eq_left opened]
      rfl
    rw [directorySteps, enq]
    change directorySteps directoryVerifier queued [.drainForced [], .sealBatch 16] = _
    rw [directorySteps, take]
    change directorySteps directoryVerifier drained [.sealBatch 16] = _
    rfl
  have ok : registration.Checks Dg.zero 0 (tag 70) (tag 66) dep :=
    ⟨directoryGenesis_inv _, run, by change 16 ≤ 16; exact Nat.le_refl _⟩
  exact ⟨ok, Program.result ok, rfl, rfl, rfl⟩

def creditedState : L2State :=
  { initial with
    accounts := [(0#400, .vk ⟨0#400, none, 0#400, [(native, 10)], 0⟩),
      (1#400, .vk ⟨4#400, none, 0#400, [(native, 0)], 0⟩)]
    vault := [(native, 10)], inbox := 1 }
def payment : Program := .payment 0#400 (fun r => if r = tag 70 then initial else creditedState)

theorem transferred : applyAll config verifier initial [.deposit] = some creditedState ∧
    payment.Result purchase.payer 0 (tag 70) (tag 71) dep := by
  refine ⟨rfl, Program.result ?_⟩
  exact ⟨rfl, rfl, .vk ⟨0#400, none, 0#400, [(native, 0)], 0⟩,
    .vk ⟨0#400, none, 0#400, [(native, 10)], 0⟩, rfl, rfl, rfl⟩

def legs : List (Asset × Nat) := [(7#64, 2), (8#64, 4), (7#64, 3)]

theorem vector_paid :
    (⟨finder, [(7#64, 5)], 6⟩ : Sovereign.AssetDue) ∈
      Sovereign.assetDuesOf 6 [.payVec finder legs] ∧
    (⟨finder, [(8#64, 4)], 6⟩ : Sovereign.AssetDue) ∈
      Sovereign.assetDuesOf 6 [.payVec finder legs] ∧
    ∀ a, Sovereign.assetOwedAt (Sovereign.assetDuesOf 6 [.payVec finder legs]) a =
      Sovereign.deltaSumAt legs a := by
  refine ⟨Sovereign.payVec_collectable 6 finder legs (by decide) 7#64 (by decide),
    Sovereign.payVec_collectable 6 finder legs (by decide) 8#64 (by decide), fun a => ?_⟩
  simpa [Sovereign.paidAssets] using Sovereign.assetDuesOf_paid 6 [.payVec finder legs] a

open PolytopeVault (bandCircuit bandTrace bandCommit)
def bandWords : Nat → Word := bandTrace 1 [1, 1, 1, 1, 7, 8]

theorem band_covered : bandCircuit.Sat (1#64 :: bandCommit 1 1 1 1 7 8) bandWords ∧
    ∀ ω, PolytopeVault.JointAttainable 4 PolytopeVault.ladder ω →
      0 ≤ (100 : Int) + sumGoods 4 fun m => PolytopeVault.rowAt (PolytopeVault.ladder m)
        (PolytopeVault.soldBands (fun _ => 1) m) (ω m) := by
  have sat := PolytopeVault.bandTrace_sat 1 1 1 1 1 7 8
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨sat, (PolytopeVault.registered_bands_covered (q := fun _ => 1) sat).resolve_left
    fun collision => collision.1 rfl⟩

def coverOrder : Prepaid Nat Nat := ⟨0, 0, .clear FourSales.deposit, Dg.zero, 104, 3⟩
def MarginPaid : Prop :=
  ∃ events st v, PrepaidRun sealing AccountableLiveness.four votes FourSales.duty compress asked reader
    (tag 90) coverOrder events 0 st ∧ st.earned = [(FourSales.finish, 3)] ∧
    Resolution sealing AccountableLiveness.four votes FourSales.duty compress asked reader
      (tag 90) coverOrder events (deadline coverOrder st) (.margin (FourSales.book v) FourSales.plan)

theorem margin_paid : MarginPaid := by
  obtain ⟨events, st, v, h, _, earned, verified, isOrder, _⟩ :=
    FourSales.prepaid_sale (S := sealing) (R := AccountableLiveness.four) (says := votes)
      (H := compress) (Q := asked) (N := reader) (vault := tag 90) opened.b
  refine ⟨_, _, v, h, earned, (whole_system_bounded_liveness h rfl ?_).1⟩
  intro who pre lo hi ds es post proof accepted low high d hit
  have order : (FourSales.book v).order d = some FourSales.plan := by
    have head := accepted
    simp only [FourSales.duty, decide_eq_true_eq] at head
    obtain ⟨_, _, rfl, _, rfl, _, _⟩ := head
    obtain rfl := Option.some.inj hit
    exact isOrder
  exact ⟨order, verified _ _ _ _ _ _ _ _ accepted _ low high d hit _ order⟩

#assert_std_axioms runnable live_refund_limit dark_checked registered transferred vector_paid band_covered margin_paid

/-- If the owner does not take the available exit, a later batch can
still consume the last item. The deadline above is not a scheduler. -/
theorem late_batch :
    deadline purchase resolved = 6 ∧
    AccountableLiveness.Step sealing AccountableLiveness.four votes duty compress asked reader (tag 90)
      7 resolved [] (resolved.settled duty 7 (tag 80) 1 [] (tag 66)) ∧
    (resolved.settled duty 7 (tag 80) 1 [] (tag 66)).earned = [(tag 80, purchase.fee)] := by
  refine ⟨rfl, .settle resolved (tag 80) 1 [] (tag 66) 1 rfl (by decide) (by decide)
    (by decide) (by decide) (by intros; contradiction) (by kernel_decide) (.inl rfl), rfl⟩


def delayed := resolved.settled duty 7 (tag 80) 1 [] (tag 66)
def delayedLog := [(7, resolved, delayed), (0, Example.posted, resolved), (0, opened, Example.posted)]

/-- This is a complete counterexample to automatic completion by the
advertised slot. There was no settlement or refund through six, yet a
batch at seven is legal. The unused alternative at six was executable. -/
theorem delayed_trace :
    PrepaidRun sealing AccountableLiveness.four votes duty compress asked reader (tag 90)
      purchase delayedLog 7 delayed ∧
    deadline purchase delayed = 6 ∧ delayed.earned = [(tag 80, 3)] ∧
    (∀ e ∈ delayedLog, e.1 ≤ 6 →
      e.2.2.m.p.v.inbox = 0 ∧ e.2.2.m.p.v.reclaimed = [] ∧ e.2.2.earned = []) ∧
    ReturnOrder sealing AccountableLiveness.four votes duty compress asked reader
      (tag 90) purchase 6 resolved ∧
    Resolution sealing AccountableLiveness.four votes duty compress asked reader
      (tag 90) purchase delayedLog 6 (.bounty bounty) := by
  have pending : PrepaidRun sealing AccountableLiveness.four votes duty compress asked reader
      (tag 90) purchase _ 0 resolved := .more halted_refund.1 (Nat.le_refl _) rfl
        (.resolve Example.posted _ (.pass _ 0 dep rfl) rfl (by intros; contradiction))
  have late : PrepaidRun sealing AccountableLiveness.four votes duty compress asked reader
      (tag 90) purchase delayedLog 7 delayed := .more pending (Nat.zero_le _) rfl late_batch.2.1
  refine ⟨late, rfl, rfl, ?_, pending.return_order (by decide) (by decide) (.inr (by decide)),
    (whole_system_bounded_liveness late rfl duty_checks).1⟩
  intro e mem timely
  simp only [delayedLog, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact absurd timely (by decide)
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

#assert_std_axioms delayed_trace

/-- The custody side condition has content. A bridge with 459 after a
500-unit deposit and a 40-unit withdrawal would fail the flow check. -/
theorem token_observation :
    ∃ t, applyAll SolanaSquared.Example.cfg SolanaSquared.Example.be SolanaSquared.Example.start
        SolanaSquared.Example.batch = some t ∧ circulating t SolanaSquared.Example.usd = 460 ∧
      Tracks SolanaSquared.Example.start t SolanaSquared.Example.usd 0 460 ∧
      ¬ Tracks SolanaSquared.Example.start t SolanaSquared.Example.usd 0 459 := by
  obtain ⟨t, ran, _, supply, balance, _⟩ := SolanaSquared.Example.batch_runs
  refine ⟨t, ran, supply, ?_⟩
  unfold Tracks
  rw [balance]
  decide

/-- Beside lamports the book bridges the assets of Solana mints alone, whatever
issuers and deposits there are. The vault's balances count none of those: what
the accounts hold is the count, and `Book.tokens_covered` bounds what leaves. -/
theorem closed_bridge_boundary (bc : BookCfg H Q cfg) {a : Asset} (token : a ≠ native) :
    cfg.bridged a = fromL1 a ∧ (cfg.bridged a = true → cfg.counted a = false) := by
  have e : cfg.bridged a = fromL1 a := by simp [bc.bridged, token]
  exact ⟨e, fun b => bc.uncounted (by rwa [e] at b)⟩

/-- A dealer stock change, including its fee, and the reserve split
are both checked on the trade actually submitted. -/
theorem dealer_trade :
    (AutopoieticVenue.dealerFill desk₀.vault.reserves [10, 0, 0] 3).admissible
      rule.potential rule.kappa rule.kappaPrime rule.denominator
      (AutopoieticVenue.dealerOf desk₀.vault.reserves) ∧
    0 ≤ (AutopoieticVenue.dealerOf desk₁.vault.reserves).potential rule.potential ∧
    desk₁.vault.feePot + desk₁.compilePot + desk₁.keeperPot + desk₀.rebate market 0 3 = 3 ∧
    desk₀.rebate market 0 3 + AutopoieticVenue.lpPart market 3 ≤ 3 ∧
    ∀ a, net (desk₂.holds market) a = net (desk₀.holds market) a + net (flow₁ ++ flow₂) a := by
  obtain ⟨adm, _, _, floor, pots⟩ := AutopoieticVenue.dealer_venue_keeps_floor
    (T := market) (R := rule) (s := desk₀) (slot := 0) (next := [10, 0, 0]) (fee := 3)
    (by decide) trade_step
  exact ⟨adm, floor, pots, AutopoieticVenue.own_trade_never_profits _ _ _ _,
    (trade_run.kept good_desk).moved⟩

#assert_std_axioms late_batch token_observation closed_bridge_boundary dealer_trade
end Execution

open Execution in
/-- The live desk, the two ledger actions, the trade and optimization,
the ordinary right and the payout use one set of amounts and one payee
for the prize. The stopped run shares the same post. Other record formats
and application verifiers have their own concrete, checked instances. -/
theorem inhabited_full_solana_squared_system :
    PaidAndSafe ∧ HaltedRefund ∧ Cells.Remaining ∧ Closed.Receipts ∧
    (Mint.afterFirst.reserve 7#64 = 6 ∧ (Mint.fetch Mint.afterFirst 2#400 (Mint.coin 6)).reserve 7#64 = 0) ∧
    (∀ i, i < 9 → SkewRatchetBounty.gf192Soa.circuit.run SkewRatchetBounty.noFns
      SkewRatchetBounty.gf192Soa.order seed i = assignment i) ∧
    dark.Result Dg.zero 0 (Example.tag 70) (Example.tag 66) Example.dep ∧
    registration.Result Dg.zero 0 (Example.tag 70) (Example.tag 66) Example.dep ∧
    payment.Result Example.purchase.payer 0 (Example.tag 70) (Example.tag 71) Example.dep ∧
    MarginPaid ∧
    (∀ a, Sovereign.assetOwedAt (Sovereign.assetDuesOf 6 [.payVec finder legs]) a =
      Sovereign.deltaSumAt legs a) := by
  exact ⟨paid_and_safe, halted_refund, Cells.remaining, Closed.receipts,
    ⟨Mint.early_return.2.1, Mint.early_return.2.2.2.1⟩, runnable.2.2, dark_checked.2.1, registered.2.1, transferred.2, margin_paid, vector_paid.2.2⟩

#assert_std_axioms inhabited_full_solana_squared_system

end PanZk.Zkvm.SolanaSquaredSystemExcellence
