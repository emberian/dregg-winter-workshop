-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.KernelDecide
import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import PanZk.Zkvm.SolanaSquaredBook.NotesOut
import PanZk.Zkvm.SolanaSquaredBook.StepRightsBook
import PanZk.Zkvm.RightsOnLedger
import PanZk.Zkvm.DarkLadderVenue
import PanZk.Zkvm.ScoringDealer
import PanZk.Zkvm.PolytopeMarginKernel
import PanZk.Zkvm.MosaicVkRegistry
import PanZk.Zkvm.AccountableLivenessAndTakeover

/-!
# What somebody with a claim on a venue has, to the end

A right (`DRGRIGHT/v1`, `subAsset`) is an asset that one account issues: a bin of a ladder, a leg of a market, a bond. A shielded pool holds rights for its notes. When the vault is frozen the pool's own lamports are
no help to the owner of such a note, for what the right is worth is in the account of the venue that issued it. Here the vault pays it out of there.

**The way out.** `FrozenSubAssetUnwind.redeemSubAssetNote`: two finished checks. Under the pool's key, that a note of `q` of the right is spent (`rightBurn`); under the venue's key, that `q` of it are worth `n` lamports in
the state the venue stands in (`rightPays`). Both name the vault, the two accounts, who is paid, the two nullifiers, the kind and the amounts, so neither is of use with another. The vault pays `n` out of what **the venue**
has, counts `q` against the rights that **the pool's** record has, and keeps the nullifiers at both accounts. What else a frozen vault does goes on beside it (`FrozenSubAssetUnwind.other`).

* `frozen_subasset_unwind_preserves_vault_solvency`: in any order of all of these, the vault's lamports are at least all that it still owes; no account is paid more than it had; and of a right no more is redeemed than
  its venue owes.
* `every_right_is_paid`: with a venue that has the worth of what it owes, whoever holds a right that the pool still has is paid all of it, whoever left before. `every_right_note_is_paid` is the same from the notes behind the pool.
* `ladder_rates_covered`, `market_rates_covered`: a ladder at rest and a market with an outcome are such venues.

**While the vault lives.** `no_free_option_and_prepaid_order_nongriefdom` follows an individual order from its post.
A settlement includes the prepaid fee and resolves that entry according to the queue rules. Otherwise the payer can
reclaim the deposit and recover the fee at the deadline. The payer is the recorded refund address.
Settlement credits and fee refunds are the desk's accounting. The vault pays the deposit separately.
A payer may also be a settler unless the duty excludes it. Under the same authenticated opening as the
settlement theorem, the slice containing this order replays to the actual post-settlement root.
`financial_bounds` gives the general dealer, certificate and audit inequalities.

**Finished checks.** `ladder_key_pays` and `dealer_key_accepts` check concrete circuit witnesses. `band_key_accepts`
gives a witness for the band circuit. These examples are independent of a particular vault.

`financial_solvency_and_nongriefdom_capstone` projects the frozen vault from the prepaid run. It gives the
settlement or refund for that order and a payout for each pair of matching checks under that vault's native verifier.

**What is not so.**

* `settled_ledgers_owe_no_rights` concerns ordinary `portW` balances only. Live step batches carry signed balances in separate VK commitments, one per holder and asset.
  `StepRightsBook.step_owing_port_conserves_non_home_and_nets_home_rights_to_zero` proves their conservation alongside the ordinary ports. The frozen
  `rightsIn` decoder below still reads the single-asset record and does not open those cells.
* `tooth_small_orders_pay_no_fee`: `dispersionFee` rounds down, so an order cut small enough pays nothing. What can be got out of the dealer does not depend on the fee.
* `tooth_two_kinds_have_one_id`: an id is 63 bits of a hash, and two kinds of one venue have the same. So a redemption asks that the kind is the one the id was opened with.
* The circuits of the ladder and the dealer say nothing of who is paid, and the ladder's digest is of its prices and not of its cursor. `LadderCheck` puts the statement and the state beside the circuit; the circuit alone does not bind them.
-/

namespace PanZk.Zkvm.FinancialNonGriefdom

open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {vault : Dg} {cfg : Config}

/-! ## The way out -/

/-- What a spend of a note of a right is a proof of, under the pool's key: `q` of the kind `kind` of the venue `h` leave the notes that the pool `p` has in the state `cm`, by two nullifiers, for `n` lamports to `to`. -/
def burnOf (vault p h to cm nf₀ nf₁ : Dg) (kind : Word) (q n : Nat) : List Dg := [vault, p, h, to, cm, nf₀, nf₁, ⟨18#64, kind, w64 q, w64 n⟩]
def rightBurn (H : Comp) (vault p h to cm nf₀ nf₁ : Dg) (kind : Word) (q n : Nat) : Dg := chain H (burnOf vault p h to cm nf₀ nf₁ kind q n)

/-- What the venue's key proves of the same: in the state `cm` that the venue `h` stands in, `q` of its kind `kind` are worth `n` lamports. -/
def worthOf (vault p h to cm nf₀ nf₁ : Dg) (kind : Word) (q n : Nat) : List Dg := [vault, p, h, to, cm, nf₀, nf₁, ⟨19#64, kind, w64 q, w64 n⟩]
def rightPays (H : Comp) (vault p h to cm nf₀ nf₁ : Dg) (kind : Word) (q n : Nat) : Dg := chain H (worthOf vault p h to cm nf₀ nf₁ kind q n)

/-- How many of the asset `a` a record of an account of a key says that it has. What it owes is none. -/
def rightsIn (a : Asset) : List Dg → Nat
  | [_, _, m, _, _, pt] => if (m.a = tagPlain ∨ m.a = tagFloor) ∧ pt.a = 2#64 ∧ pt.c = a then pt.d.toInt.toNat else 0
  | _ => 0

/-- A frozen vault, with what it keeps of rights: the nullifiers of notes of rights, at the pool's place, and what was redeemed: which asset, out of which pool, how many. -/
structure Frozen where
  v : Vault
  marks : List (Nat × Dg)
  burnt : List (Asset × Nat × Nat)

/-- What was redeemed of `a`: out of which pool, and how many. -/
def burntOf (a : Asset) (l : List (Asset × Nat × Nat)) : List (Nat × Nat) := (l.filter fun b => b.1 == a).map (·.2)

/-- How many of `a` were redeemed, out of all pools. -/
def redeemed (a : Asset) (l : List (Asset × Nat × Nat)) : Nat := ((burntOf a l).map (·.2)).sum

theorem burntOf_same (a : Asset) (i q : Nat) (l : List (Asset × Nat × Nat)) : burntOf a ((a, i, q) :: l) = (i, q) :: burntOf a l := by simp [burntOf]
theorem burntOf_other {a b : Asset} (h : b ≠ a) (i q : Nat) (l : List (Asset × Nat × Nat)) : burntOf a ((b, i, q) :: l) = burntOf a l := by simp [burntOf, h]

theorem redeemed_same (a : Asset) (i q : Nat) (l : List (Asset × Nat × Nat)) : redeemed a ((a, i, q) :: l) = q + redeemed a l := by
  unfold redeemed; rw [burntOf_same]; rfl
theorem redeemed_other {a b : Asset} (h : b ≠ a) (i q : Nat) (l : List (Asset × Nat × Nat)) : redeemed a ((b, i, q) :: l) = redeemed a l := by
  unfold redeemed; rw [burntOf_other h]

/-- **One instruction of a frozen vault that pays rights**, in slot `now`, with whom it pays. -/
inductive FrozenSubAssetUnwind {M : Type} (H : Comp) (Q : Asked) (N : Native M) (cfg : Config) (vault : Dg) (now : Nat) : Frozen → List (Dg × Nat) → Frozen → Prop where
  /-- What a frozen vault does without rights. A nullifier that a right left by is shown no more, and an account that a right left does not go on by its own proofs: who made one did not know of it. -/
  | other (x : Frozen) (ps : List (Dg × Nat)) (v' : Vault) (frozen : x.v.frozen = true) (m : Moves H Q N vault now x.v ps v')
      (new : ∀ e ∈ v'.shown, e ∈ x.v.shown ∨ e ∉ x.marks) (still_ : ∀ e ∈ x.marks, legs v'.went e.1 = legs x.v.went e.1) :
      FrozenSubAssetUnwind H Q N cfg vault now x ps ⟨v', x.marks, x.burnt⟩
  /-- **A note of a right is redeemed**: `q` of the kind `kind` that the venue `h` issues leave the notes of the pool `p`, and `to` has the `n` lamports that they are worth, out of the venue's account. -/
  | redeemSubAssetNote (x : Frozen) (p xp mp fp cp pp h xh mh fh ch ph to nf₀ nf₁ : Dg) (kind : Word) (q n : Nat) (frozen : x.v.frozen = true)
      (pool : Opens H Q x.v.root (slotOf p) [p, xp, mp, fp, cp, pp]) (venue : Opens H Q x.v.root (slotOf h) [h, xh, mh, fh, ch, ph]) (keyed : Keyed mh) (apart : slotOf p ≠ slotOf h)
      (right : cfg.subAssetOwner (cfg.subAsset (wide h) kind) = some (wide h, kind))
      (burn : N.proves xp (rightBurn H vault p h to (stand x.v.went (slotOf p) cp) nf₀ nf₁ kind q n) = true)
      (pays : N.proves xh (rightPays H vault p h to (stand x.v.went (slotOf h) ch) nf₀ nf₁ kind q n) = true)
      (word : q < 2 ^ 64 ∧ n < 2 ^ 64)
      (new : (slotOf p, nf₀) ∉ x.marks ++ x.v.shown ∧ (slotOf p, nf₁) ∉ x.marks ++ x.v.shown) (newThere : (slotOf h, nf₀) ∉ x.marks ++ x.v.shown ∧ (slotOf h, nf₁) ∉ x.marks ++ x.v.shown)
      (two : nf₀ ≠ nf₁) (some_ : 0 < q ∧ 0 < n)
      (has : out (burntOf (cfg.subAsset (wide h) kind) x.burnt) (slotOf p) + q ≤ rightsIn (cfg.subAsset (wide h) kind) [p, xp, mp, fp, cp, pp])
      (fits : out x.v.escaped (slotOf h) + n ≤ lamportsOf [h, xh, mh, fh, ch, ph]) (within : x.v.left + n ≤ x.v.taken - amt x.v.exits) (rich : n ≤ x.v.lamports) :
      FrozenSubAssetUnwind H Q N cfg vault now x [(to, n)]
        ⟨{ x.v with escaped := (slotOf h, n) :: x.v.escaped, shown := (slotOf h, nf₁) :: (slotOf h, nf₀) :: x.v.shown, lamports := x.v.lamports - n },
          (slotOf p, nf₁) :: (slotOf p, nf₀) :: x.marks, (cfg.subAsset (wide h) kind, slotOf p, q) :: x.burnt⟩

/-- Some of them, one after another. -/
inductive Unwinds {M : Type} (H : Comp) (Q : Asked) (N : Native M) (cfg : Config) (vault : Dg) (x : Frozen) : Frozen → Prop where
  | here : Unwinds H Q N cfg vault x x
  | then_ {y z : Frozen} {ps : List (Dg × Nat)} (now : Nat) (h : Unwinds H Q N cfg vault x y) (m : FrozenSubAssetUnwind H Q N cfg vault now y ps z) : Unwinds H Q N cfg vault x z

/-- **A proof for one redemption is none for another**: each of the two names the vault, both accounts, who is paid, the state, the nullifiers, the kind and the amounts; and a burn is no valuation. -/
#tooth tooth_a_redemption_is_one : ¬ Broken H Q → ∀ {vault p h to cm nf₀ nf₁ vault' p' h' to' cm' nf₀' nf₁' : Dg} {kind kind' : Word} {q n q' n' : Nat}, q < 2 ^ 64 → n < 2 ^ 64 → q' < 2 ^ 64 → n' < 2 ^ 64 →
    ChainIn H Q Dg.zero (burnOf vault p h to cm nf₀ nf₁ kind q n) →
    ChainIn H Q Dg.zero (worthOf vault p h to cm nf₀ nf₁ kind q n) → ChainIn H Q Dg.zero (burnOf vault' p' h' to' cm' nf₀' nf₁' kind' q' n') →
    ChainIn H Q Dg.zero (worthOf vault' p' h' to' cm' nf₀' nf₁' kind' q' n') →
    rightPays H vault p h to cm nf₀ nf₁ kind q n ≠ rightBurn H vault' p' h' to' cm' nf₀' nf₁' kind' q' n' ∧
      (rightPays H vault p h to cm nf₀ nf₁ kind q n = rightPays H vault' p' h' to' cm' nf₀' nf₁' kind' q' n' →
        vault = vault' ∧ p = p' ∧ h = h' ∧ to = to' ∧ cm = cm' ∧ nf₀ = nf₀' ∧ nf₁ = nf₁' ∧ kind = kind' ∧ q = q' ∧ n = n') ∧
      (rightBurn H vault p h to cm nf₀ nf₁ kind q n = rightBurn H vault' p' h' to' cm' nf₀' nf₁' kind' q' n' →
        vault = vault' ∧ p = p' ∧ h = h' ∧ to = to' ∧ cm = cm' ∧ nf₀ = nf₀' ∧ nf₁ = nf₁' ∧ kind = kind' ∧ q = q' ∧ n = n') := by
  intro nb vault p h to cm nf₀ nf₁ vault' p' h' to' cm' nf₀' nf₁' kind kind' q n q' n' hq hn hq' hn' b₀ c b c'
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := chain_eq nb c b e
    simp only [worthOf, burnOf, List.cons.injEq, Dg.mk.injEq, and_true] at this
    exact absurd this.2.2.2.2.2.2.2.1 (by decide)
  · have := chain_eq nb c c' e
    simp only [worthOf, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at this
    obtain ⟨a, b, c, d, e, f, g, k, l, m⟩ := this
    exact ⟨a, b, c, d, e, f, g, k, w64_inj hq hq' l, w64_inj hn hn' m⟩
  · have := chain_eq nb b₀ b e
    simp only [burnOf, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at this
    obtain ⟨a, b, c, d, e, f, g, k, l, m⟩ := this
    exact ⟨a, b, c, d, e, f, g, k, w64_inj hq hq' l, w64_inj hn hn' m⟩

/-! ## What the vault keeps -/

/-- The vault with every check of a proof finished. What it keeps of lamports does not depend on what was proved, so what holds of it holds of the vault. -/
def loose (N : Native M) : Native M := { N with proves := fun _ _ => true }

theorem takes_loosen {R : List Dg} {paid n : Nat} {p : Option (Seen M)} {to : Dg} (h : Takes H Q N vault R paid p to n) : Takes H Q (loose N) vault R paid p to n := by
  induction h with
  | itself k x m a b c paid p sol asked => exact .itself k x m a b c paid p sol asked
  | oneTime k x m fl cm pt to paid ps path tag sig => exact .oneTime k x m fl cm pt to paid ps path tag sig
  | signer k m fl cm pt to paid pk tag made signed => exact .signer (N := loose N) k m fl cm pt to paid pk tag made signed
  | owner k m fl cm pt to paid prog circuit owner i o tag made signed => exact .owner (N := loose N) k m fl cm pt to paid prog circuit owner i o tag made signed
  | runs k m fl pt to paid prog circuit owner i o tag made run signed => exact .runs (N := loose N) k m fl pt to paid prog circuit owner i o tag made run signed
  | treasury k m fl pt to paid floor circuit owner c n ws tag made sat signed => exact .treasury (N := loose N) k m fl pt to paid floor circuit owner c n ws tag made sat signed
  | unmade k x fl cm to floored number l paid n p plain hashed at_ _ ih => exact .unmade k x fl cm to floored number l paid n p plain hashed at_ ih

theorem moves_loosen {now : Nat} {v v' : Vault} {ps : List (Dg × Nat)} (m : Moves H Q N vault now v ps v') : Moves H Q (loose N) vault now v ps v' := by
  cases m with
  | deposit back n live => exact .deposit v back n live
  | settle inbox' es root' live on recorded covered => exact .settle v inbox' es root' live on recorded covered
  | claim i to n is fresh rich => exact .claim v i to n is fresh rich
  | windOut live late => exact .windOut v live late
  | reclaim i to n frozen untaken is fresh rich => exact .reclaim v i to n frozen untaken is fresh rich
  | escape i to R p n frozen opens takes some_ fits within rich => exact .escape v i to R p n frozen opens (takes_loosen takes) some_ fits within rich
  | leave k x m fl cm pt to com n t d0 began slot frozen opens keyed unshown clock when at_ moves _ fits within rich =>
    exact .leave v k x m fl cm pt to com n t d0 began slot frozen opens keyed unshown clock when at_ moves rfl fits within rich
  | home k n ds frozen lies once new fits within rich => exact .home v k n ds frozen lies once new fits within rich
  | note k x m fl cm pt to nf₀ nf₁ n frozen opens keyed _ new two some_ fits within rich => exact .note v k x m fl cm pt to nf₀ nf₁ n frozen opens keyed rfl new two some_ fits within rich
  | below i x m fl cm pt to nm st us q j R p paid n frozen inst keyed nested opens takes some_ fits within rich =>
    exact .below v i x m fl cm pt to nm st us q j R p paid n frozen inst keyed nested opens (takes_loosen takes) some_ fits within rich

theorem reached_loosen {v : Vault} (h : Reached H Q N vault v) : Reached H Q (loose N) vault v := by
  induction h with
  | opened root now lease wind => exact .opened root now lease wind
  | then_ now _ m ih => exact .then_ now ih (moves_loosen m)

/-- **A redemption is, for the lamports, what a note's leaving the venue is.** -/
theorem unwind_moves {now : Nat} {x y : Frozen} {ps : List (Dg × Nat)} (m : FrozenSubAssetUnwind H Q N cfg vault now x ps y) : Moves H Q (loose N) vault now x.v ps y.v := by
  cases m with
  | other _ v' frozen m new still_ => exact moves_loosen m
  | redeemSubAssetNote p xp mp fp cp pp h xh mh fh ch ph to nf₀ nf₁ kind q n frozen pool venue keyed apart right burn pays word new there two some_ has fits within rich =>
    exact .note x.v h xh mh fh ch ph to nf₀ nf₁ n frozen venue keyed rfl ⟨fun q => there.1 (List.mem_append_right _ q), fun q => there.2 (List.mem_append_right _ q)⟩ two some_.2 fits within rich

/-- Every place that `m` counts at has a record under `root`, and `m` counts there no more than `f` reads in it. -/
def Charged (H : Comp) (Q : Asked) (root : Dg) (f : List Dg → Nat) (m : List (Nat × Nat)) : Prop :=
  (∀ e ∈ m, ∃ R, Opens H Q root e.1 R) ∧ ∀ i R, Opens H Q root i R → out m i ≤ f R

theorem charged_nil (root : Dg) (f : List Dg → Nat) : Charged H Q root f [] := ⟨by simp, fun _ _ _ => Nat.zero_le _⟩

theorem Charged.cons (nb : ¬ Broken H Q) {root : Dg} {f : List Dg → Nat} {m : List (Nat × Nat)} (c : Charged H Q root f m) {i n : Nat} {R : List Dg} (o : Opens H Q root i R) (fits : out m i + n ≤ f R) :
    Charged H Q root f ((i, n) :: m) := by
  refine ⟨fun e he => ?_, fun j S oS => ?_⟩
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨R, o⟩
    · exact c.1 e he
  · have := c.2 j S oS
    by_cases q : i = j
    · subst q; obtain rfl := opened_unique nb o oS; simp only [out, ite_true]; omega
    · simp only [out, q, ite_false]; omega

/-- **No account is charged more lamports than its record has**, whatever record it is. -/
theorem reached_charged (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) : Charged H Q v.root lamportsOf v.escaped := by
  induction h with
  | opened => exact charged_nil _ _
  | @then_ v v' ps now r m ih =>
    have k := reached_kept r
    cases m with
    | deposit back n live => show Charged H Q v.root lamportsOf v.escaped; exact ih
    | settle _ _ root' live => show Charged H Q root' lamportsOf v.escaped; rw [(k.live live).2]; exact charged_nil _ _
    | windOut live => exact ih
    | claim => exact ih
    | reclaim => exact ih
    | escape i to R p n frozen opens takes some_ fits within rich => exact ih.cons nb opens fits
    | leave k' x m fl cm pt to com n t d0 began slot' frozen opens keyed unshown clock when at_ moves shown fits within rich => exact ih.cons nb opens fits
    | note k' x m fl cm pt to nf₀ nf₁ n frozen opens keyed shown new two some_ fits within rich => exact ih.cons nb opens fits
    | below i x' m fl cm pt to nm st us q j R p paid n frozen inst keyed nested opens takes some_ fits within rich => exact ih.cons nb inst fits
    | home k' n ds frozen lies once new fits within rich =>
      have sol_ : ∀ {k x m a b c : Dg}, m.a = 1#64 → lamportsOf [k, x, m, a, b, c] = m.b.toNat := fun h => by simp [lamportsOf, h]
      cases lies with
      | here _ _ x m a b c sol opens =>
        have w := fits _ List.mem_cons_self
        exact ih.cons nb opens (by rw [sol_ sol]; exact w)
      | further _ _ x m a b c i x' m' fl cm pt n' ds' sol opens inst keyed there =>
        have w := fits _ List.mem_cons_self
        have w' := fits _ (List.mem_cons_of_mem _ List.mem_cons_self)
        dsimp only at w w'
        have ne : slotOf i ≠ slotOf k' := fun e => by
          have q := opened_unique nb (e ▸ inst) opens
          simp only [List.cons.injEq] at q
          rw [q.2.2.1] at keyed
          rcases keyed with t | t <;> rw [t] at sol <;> exact absurd sol (by decide)
        exact (ih.cons nb inst w').cons nb opens (by rw [sol_ sol]; simp only [out, ne, ite_false]; omega)

/-! ## The ledger under the root, with accounts that owe rights -/

/-- The balances of an account that a record has: those that the book keeps, or lamports and a debt of one other asset. -/
inductive OwingPort : Balances → Prop where
  | good {p : Balances} (h : GoodPort p) : OwingPort p
  | owes (n : Nat) (a : Asset) (m : Nat) (h : n < lim) (ha : a ≠ native) (h' : m < lim) : OwingPort [(native, (n : Int)), (a, -(m : Int))]

inductive OwingAcc : Account → Prop where
  | good {a : Account} (h : GoodAcc a) : OwingAcc a
  | vk (v : VkAccount) (h : OwingPort v.port) : OwingAcc (.vk v)

/-- `Under`, where accounts may owe rights: `s` is the ledger under the vault's root, holds of lamports what its own vault backs, and that is what batches took in less what they paid out. -/
structure Beneath (H : Comp) (Q : Asked) (v : Vault) (s : L2State) : Prop where
  keys : ∀ e ∈ s.accounts, Narrow e.1
  accounts : ∀ e ∈ s.accounts, OwingAcc e.2
  slots : s.accounts.Pairwise fun a b => slot a.1 ≠ slot b.1
  within : LedgerIn H Q s.accounts
  asked : RootIn H Q s
  root : v.root = rootOf H s
  backed : Backed s
  vault : net s.vault native = (v.taken : Int) - amt v.exits

theorem under_beneath {v : Vault} {s : L2State} (u : Under H Q v s) : Beneath H Q v s :=
  ⟨u.good.ledger.keys, fun e h => .good (u.good.ledger.accounts e h), u.good.ledger.slots, u.within.ledger, u.asked, u.root, u.backed, u.vault⟩

theorem tag_vk (v : VkAccount) : ¬ ((if v.floor.isSome then tagFloor else tagPlain) = 1#64 ∨ (if v.floor.isSome then tagFloor else tagPlain) = 2#64 ∨ (if v.floor.isSome then tagFloor else tagPlain) = 3#64) ∧
    ((if v.floor.isSome then tagFloor else tagPlain) = tagPlain ∨ (if v.floor.isSome then tagFloor else tagPlain) = tagFloor) := by
  cases v.floor.isSome <;> decide

/-- A record says what lamports its account has, whatever else that owes. -/
theorem owing_lamports {k : Key} {a : Account} (g : OwingAcc a) : lamportsOf (enc k a) = lam a ∧ (lam a : Int) = net a.holds native := by
  cases g with
  | good g => exact ⟨lamportsOf_enc g, lam_int g⟩
  | vk v h =>
    simp only [lamportsOf, enc, ite_eq_right (tag_vk v).1, ite_eq_left (tag_vk v).2, lam, Account.holds]
    generalize v.port = p at h
    cases h with
    | good h => cases h with
      | none => exact ⟨rfl, rfl⟩
      | one n h => rw [lim_eq] at h; simp [portW, net]; omega
      | two n b m h hb => rw [lim_eq] at h; simp [portW, net, hb]; omega
    | owes n b m h hb => rw [lim_eq] at h; simp [portW, net, hb]; omega

/-- A record of an account of a key says what it has of an asset, and that it has none of what it owes. -/
theorem rights_of_vk {k : Key} {v : VkAccount} (h : OwingPort v.port) {a : Asset} (na : a ≠ native) : (rightsIn a (enc k (.vk v)) : Int) = max 0 (net v.port a) := by
  simp only [rightsIn, enc, (tag_vk v).2, true_and]
  generalize v.port = p at h
  have small : ∀ m : Nat, m < lim → (BitVec.ofInt 64 (m : Int)).toInt = m ∧ (BitVec.ofInt 64 (-(m : Int))).toInt = -(m : Int) := fun m hm => by
    rw [lim_eq] at hm
    rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt]
    exact ⟨Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)⟩
  cases h with
  | good h => cases h with
    | none => simp [portW, Dg.zero, net]
    | one n h => simp [portW, net, na.symm]
    | two n b m h hb hm =>
      by_cases e : b = a
      · subst e; simp only [portW, net, hb.symm, ite_true, ite_false, true_and, (small m hm).1]; omega
      · simp [portW, net, na.symm, e]
  | owes n b m h hb hm =>
    by_cases e : b = a
    · subst e; simp only [portW, net, hb.symm, ite_true, ite_false, true_and, (small m hm).2]; omega
    · simp [portW, net, na.symm, e]

/-- No record says more than its account has. -/
theorem rights_le {k : Key} {x : Account} (g : OwingAcc x) {a : Asset} (na : a ≠ native) : (rightsIn a (enc k x) : Int) ≤ max 0 (net x.holds a) := by
  have one : ¬ ((1#64 : Word) = tagPlain ∨ (1#64 : Word) = tagFloor) := by decide
  have two : ¬ ((2#64 : Word) = tagPlain ∨ (2#64 : Word) = tagFloor) := by decide
  have three : ¬ ((3#64 : Word) = tagPlain ∨ (3#64 : Word) = tagFloor) := by decide
  cases x with
  | svm l t d => cases t with
    | none => simp only [rightsIn, enc, one, false_and, ite_false]; omega
    | some t => obtain ⟨b, n⟩ := t; simp only [rightsIn, enc, two, false_and, ite_false]; omega
  | mint l b n d => simp only [rightsIn, enc, three, false_and, ite_false]; omega
  | vk v =>
    have p : OwingPort v.port := by
      cases g with
      | good g => cases g with | vk _ g => exact .good g.port
      | vk _ h => exact h
    exact Int.le_of_eq (rights_of_vk p na)

/-- A record that opens under the root is an account of the ledger (`opens_state`, of keys alone). -/
theorem beneath_opens (nb : ¬ Broken H Q) {v : Vault} {s : L2State} (u : Beneath H Q v s) {i : Nat} {R : List Dg} (h : Opens H Q v.root i R) : ∃ e ∈ s.accounts, slot e.1 = i ∧ enc e.1 e.2 = R := by
  rw [u.root] at h
  exact opens_state_of_keys nb u.keys u.within u.asked h

/-- Each account of the ledger opens (`state_opens`, of places alone). -/
theorem beneath_has (nb : ¬ Broken H Q) {v : Vault} {s : L2State} (u : Beneath H Q v s) {e : Key × Account} (m : e ∈ s.accounts) : Opens H Q v.root (slot e.1) (enc e.1 e.2) := by
  rw [u.root]
  exact state_opens_of_slots nb u.slots u.within u.asked m

/-- What was counted is of accounts of the ledger. -/
theorem charged_sum (nb : ¬ Broken H Q) {v : Vault} {s : L2State} (u : Beneath H Q v s) {f : List Dg → Nat} : ∀ {m : List (Nat × Nat)}, Charged H Q v.root f m → (m.map (·.2)).sum = outOf s.accounts m
  | [], _ => (outOf_nil _).symm
  | (i, n) :: m, c => by
    have tail : Charged H Q v.root f m := ⟨fun e he => c.1 e (List.mem_cons_of_mem _ he), fun j R o => by have := c.2 j R o; simp only [out] at this; omega⟩
    obtain ⟨R, o⟩ := c.1 _ List.mem_cons_self
    obtain ⟨e, he, rfl, _⟩ := beneath_opens nb u o
    have := charged_sum nb u tail
    rw [outOf_cons u.slots he, List.map_cons, List.sum_cons, this]; omega

theorem owing_stays {m : List (Nat × Nat)} : ∀ {l : Ledger}, (∀ e ∈ l, OwingAcc e.2) → (∀ e ∈ l, out m (slot e.1) ≤ lam e.2) → ((outOf l m + stays l m : Nat) : Int) = net (SolanaSquared.held l) native
  | [], _, _ => rfl
  | e :: l, g, h => by
    have ih := owing_stays (fun x q => g x (List.mem_cons_of_mem _ q)) (fun x q => h x (List.mem_cons_of_mem _ q))
    have hl := (owing_lamports (k := e.1) (g e List.mem_cons_self)).2
    have he := h e List.mem_cons_self
    show _ = net (e.2.holds ++ SolanaSquared.held l) native
    rw [net_append, ← ih, ← hl]
    simp only [outOf, stays]
    omega

/-- What the vault keeps, of a ledger in which accounts owe rights. -/
theorem beneath_solvent (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) {s : L2State} (u : Beneath H Q v s) :
    (still v.untaken v.inbox v.reclaimed + still v.exits 0 v.claimed + stays s.accounts v.escaped ≤ v.lamports) ∧ (∀ e ∈ s.accounts, out v.escaped (slot e.1) ≤ lam e.2) ∧
      v.left + stays s.accounts v.escaped ≤ v.taken - amt v.exits := by
  have k := reached_kept h
  have ch := reached_charged nb h
  have low : ∀ e ∈ s.accounts, out v.escaped (slot e.1) ≤ lam e.2 := fun e he => by
    rw [← (owing_lamports (k := e.1) (u.accounts e he)).1]; exact ch.2 _ _ (beneath_has nb u he)
  have l : v.left = outOf s.accounts v.escaped := charged_sum nb u ch
  have a := gone_still v.untaken v.inbox v.reclaimed
  have b := gone_still v.exits 0 v.claimed
  have c := owing_stays u.accounts low
  have d := amt_take_drop v.deposits v.inbox
  have e := u.backed
  have f := u.vault
  have g := k.sum
  have i := k.covered
  unfold Backed supply at e
  simp only [ite_true] at e
  simp only [Vault.untaken, Vault.taken] at *
  exact ⟨by omega, low, by omega⟩

/-! ## Rights are redeemed once -/

/-- What the rights redeemed keep: of each asset no more was taken out of a pool than its record has. -/
structure Kept (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (x : Frozen) : Prop where
  reached : Reached H Q (loose N) vault x.v
  frozen : x.v.frozen = true
  burnt : ∀ a, Charged H Q x.v.root (rightsIn a) (burntOf a x.burnt)

theorem kept_at_freeze {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) : Kept H Q N vault ⟨v, [], []⟩ := ⟨reached_loosen h, f, fun _ => charged_nil _ _⟩

theorem Kept.step (nb : ¬ Broken H Q) {now : Nat} {x y : Frozen} {ps : List (Dg × Nat)} (k : Kept H Q N vault x) (m : FrozenSubAssetUnwind H Q N cfg vault now x ps y) :
    Kept H Q N vault y ∧ y.v.root = x.v.root ∧ y.v.deposits = x.v.deposits ∧ y.v.inbox = x.v.inbox ∧ y.v.exits = x.v.exits := by
  have mv := unwind_moves m
  obtain ⟨f, r, d, i, e⟩ := frozen_for_good mv k.frozen
  refine ⟨⟨.then_ now k.reached mv, f, fun a => ?_⟩, r, d, i, e⟩
  rw [r]
  cases m with
  | other => exact k.burnt a
  | redeemSubAssetNote p xp mp fp cp pp h xh mh fh ch ph to nf₀ nf₁ kind q n frozen pool venue keyed apart right burn pays word new there two some_ has fits within rich =>
    by_cases e : cfg.subAsset (wide h) kind = a
    · subst e; rw [burntOf_same]; exact (k.burnt _).cons nb pool has
    · rw [burntOf_other e]; exact k.burnt a

theorem Beneath.move {v w : Vault} {s : L2State} (u : Beneath H Q v s) (r : w.root = v.root) (d : w.deposits = v.deposits) (i : w.inbox = v.inbox) (e : w.exits = v.exits) : Beneath H Q w s :=
  ⟨u.keys, u.accounts, u.slots, u.within, u.asked, r.trans u.root, u.backed, by unfold Vault.taken; rw [d, i, e]; exact u.vault⟩

theorem Unwinds.kept (nb : ¬ Broken H Q) {x y : Frozen} (h : Unwinds H Q N cfg vault x y) (k : Kept H Q N vault x) {s : L2State} (u : Beneath H Q x.v s) : Kept H Q N vault y ∧ Beneath H Q y.v s := by
  induction h with
  | here => exact ⟨k, u⟩
  | then_ now _ m ih =>
    obtain ⟨k', r, d, i, e⟩ := ih.1.step nb m
    exact ⟨k', ih.2.move r d i e⟩

/-- `home` alone issues `a` in the ledger: nobody else owes any, and what is out is what it owes (`subAsset_sole_issuer_backed`). -/
def Sole (l : Ledger) (home : Key) (a : Asset) : Prop := (∀ e ∈ l, e.1 ≠ home → 0 ≤ net e.2.holds a) ∧ bearerCirculating home l a = -net (heldBy (SolanaSquared.get home l)) a

/-- What was counted at the accounts, each for no more than its record has of `a`, is no more than what is out. -/
theorem counted_le_circulating {m : List (Nat × Nat)} {home : Key} {a : Asset} (na : a ≠ native) : ∀ {l : Ledger}, (∀ e ∈ l, OwingAcc e.2) → (∀ e ∈ l, e.1 ≠ home → 0 ≤ net e.2.holds a) →
    (∀ e ∈ l, e.1 = home → net e.2.holds a ≤ 0) → (∀ e ∈ l, out m (slot e.1) ≤ rightsIn a (enc e.1 e.2)) → (outOf l m : Int) ≤ bearerCirculating home l a
  | [], _, _, _, _ => by simp [outOf, bearerCirculating, net]
  | e :: l, g, pos, own, low => by
    have ih := counted_le_circulating na (fun x q => g x (List.mem_cons_of_mem _ q)) (fun x q => pos x (List.mem_cons_of_mem _ q)) (fun x q => own x (List.mem_cons_of_mem _ q)) (fun x q => low x (List.mem_cons_of_mem _ q))
    have r := rights_le (k := e.1) (g e List.mem_cons_self) na
    have o := low e List.mem_cons_self
    by_cases h : e.1 = home
    · have z := own e List.mem_cons_self h
      have same : bearerCirculating home (e :: l) a = bearerCirculating home l a := by
        unfold bearerCirculating; rw [List.filter_cons_of_neg (by simpa using h)]
      rw [same]; simp only [outOf]; omega
    · have z := pos e List.mem_cons_self h
      have more : bearerCirculating home (e :: l) a = net e.2.holds a + bearerCirculating home l a := by
        unfold bearerCirculating; rw [List.filter_cons_of_pos (by simpa using h), List.flatMap_cons, net_append]
      rw [more]; simp only [outOf]; omega

theorem circulating_nonneg {home : Key} {a : Asset} : ∀ {l : Ledger}, (∀ e ∈ l, e.1 ≠ home → 0 ≤ net e.2.holds a) → 0 ≤ bearerCirculating home l a
  | [], _ => by simp [bearerCirculating, net]
  | e :: l, pos => by
    have ih := circulating_nonneg fun x q => pos x (List.mem_cons_of_mem _ q)
    by_cases h : e.1 = home
    · have same : bearerCirculating home (e :: l) a = bearerCirculating home l a := by
        unfold bearerCirculating; rw [List.filter_cons_of_neg (by simpa using h)]
      rw [same]; exact ih
    · have z := pos e List.mem_cons_self h
      have more : bearerCirculating home (e :: l) a = net e.2.holds a + bearerCirculating home l a := by
        unfold bearerCirculating; rw [List.filter_cons_of_pos (by simpa using h), List.flatMap_cons, net_append]
      rw [more]; omega

theorem get_of_mem_slots {e : Key × Account} : ∀ {l : Ledger}, l.Pairwise (fun a b => slot a.1 ≠ slot b.1) → e ∈ l → SolanaSquared.get e.1 l = some e.2
  | x :: l, p, h => by
    obtain ⟨p₁, p₂⟩ := List.pairwise_cons.1 p
    obtain ⟨k, a⟩ := x
    rcases List.mem_cons.1 h with rfl | h
    · simp [SolanaSquared.get]
    · have ne : k ≠ e.1 := fun q => p₁ e h (by rw [← q])
      simp only [SolanaSquared.get, ne, ite_false]; exact get_of_mem_slots p₂ h

/-- **Any count of `a` at the pools that their records allow is within what the venue owes.** -/
theorem rights_within (nb : ¬ Broken H Q) {v : Vault} {s : L2State} (u : Beneath H Q v s) {home : Key} {a : Asset} (na : a ≠ native) (sole : Sole s.accounts home a) {m : List (Nat × Nat)}
    (c : Charged H Q v.root (rightsIn a) m) : (((m.map (·.2)).sum : Nat) : Int) ≤ bearerCirculating home s.accounts a := by
  rw [charged_sum nb u c]
  refine counted_le_circulating na u.accounts sole.1 (fun e he q => ?_) fun e he => c.2 _ _ (beneath_has nb u he)
  have := circulating_nonneg sole.1
  rw [sole.2, ← q, get_of_mem_slots u.slots he] at this
  simp only [heldBy, Option.map_some, Option.getD_some] at this; omega

/-- **Nobody who leaves early takes what is another's.** From a frozen vault over the ledger `s`, in which accounts may owe rights, by any instructions in any order, lamports straight out, notes of lamports and notes of rights
among them:

* the vault's lamports are at least all that it still owes: the deposits that no batch took, the exits, and what every account of `s` still has;
* no account, and so no venue, has paid more than it had;
* of a right that one venue alone issues, no more was redeemed, out of all pools together, than is out, which is what the venue owes. -/
theorem frozen_subasset_unwind_preserves_vault_solvency (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) {s : L2State} (u : Beneath H Q v s) {x : Frozen}
    (run : Unwinds H Q N cfg vault ⟨v, [], []⟩ x) :
    still x.v.untaken x.v.inbox x.v.reclaimed + still x.v.exits 0 x.v.claimed + stays s.accounts x.v.escaped ≤ x.v.lamports ∧ (∀ e ∈ s.accounts, out x.v.escaped (slot e.1) ≤ lam e.2) ∧
      ∀ home a, a ≠ native → Sole s.accounts home a → (redeemed a x.burnt : Int) ≤ bearerCirculating home s.accounts a ∧ (redeemed a x.burnt : Int) ≤ -net (heldBy (SolanaSquared.get home s.accounts)) a := by
  obtain ⟨k, u'⟩ := run.kept nb (kept_at_freeze h f) u
  obtain ⟨a, b, _⟩ := beneath_solvent nb k.reached u'
  refine ⟨a, b, fun home a na sole => ?_⟩
  have w := rights_within nb u' na sole (k.burnt a)
  exact ⟨w, by rw [← sole.2]; exact w⟩

/-! ## A venue that has what its rights are worth -/

/-- The kinds of right that a venue has out, and what one of each is worth in the state it stands in. -/
structure Terms where
  kinds : List Word
  rate : Word → Nat

/-- Nobody's key takes what the account at `k` has, by any way but rights: its key proves no leg and no exit of a note of lamports, signs nothing that L1 reads, and its state is no ledger's root. -/
structure Keyless (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (k : Key) (w : VkAccount) : Prop where
  legs : ∀ to before com d0 nonce slot', N.proves (nar w.vk) (exitLeg H vault (nar k) (nar w.vk) to before com d0 nonce slot') = false
  notes : ∀ to cm nf₀ nf₁ n, N.proves (nar w.vk) (noteOut H vault (nar k) to cm nf₀ nf₁ n) = false
  takes : ∀ paid p to n, ¬ Takes H Q N vault (enc k (.vk w)) paid p to n
  inner : ∀ i R, ¬ Opens H Q (nar w.commitment) i R

/-- **A venue under the root**: an account whose key proves of rights what they are worth and nothing else, and which alone issues them. `rated` is the soundness of its key. -/
structure Venue (H : Comp) (Q : Asked) (N : Native M) (cfg : Config) (vault : Dg) (s : L2State) (k : Key) (w : VkAccount) (T : Terms) : Prop where
  here : (k, .vk w) ∈ s.accounts
  keyless : Keyless H Q N vault k w
  nodup : T.kinds.Nodup
  opened : ∀ κ ∈ T.kinds, cfg.subAssetOwner (cfg.subAsset k κ) = some (k, κ)
  rights : ∀ κ ∈ T.kinds, cfg.subAsset k κ ≠ native ∧ Sole s.accounts k (cfg.subAsset k κ)
  rated : ∀ p to nf₀ nf₁ kind q n, q < 2 ^ 64 → n < 2 ^ 64 → N.proves (nar w.vk) (rightPays H vault p (nar k) to (nar w.commitment) nf₀ nf₁ kind q n) = true → kind ∈ T.kinds ∧ n = q * T.rate kind

/-- How many of its right `a` a venue has out. -/
def owes (w : VkAccount) (a : Asset) : Nat := (-net w.port a).toNat

/-- What the rights that are still out are worth. -/
def worthLeft (cfg : Config) (k : Key) (w : VkAccount) (T : Terms) (l : List (Asset × Nat × Nat)) : Nat :=
  (T.kinds.map fun κ => (owes w (cfg.subAsset k κ) - redeemed (cfg.subAsset k κ) l) * T.rate κ).sum

/-- **The venue has what its rights are worth**, beside what left it; and it stands where the last batch left it. -/
def Covers (cfg : Config) (k : Key) (w : VkAccount) (T : Terms) (x : Frozen) : Prop :=
  worthLeft cfg k w T x.burnt + out x.v.escaped (slot k) ≤ lam (.vk w) ∧ ∀ e ∈ x.v.went, e.1 ≠ slot k

theorem stand_unmoved {i : Nat} {c : Dg} : ∀ {l : List (Nat × Dg)}, (∀ e ∈ l, e.1 ≠ i) → stand l i c = c
  | [], _ => rfl
  | e :: l, h => by simp only [stand, h e List.mem_cons_self, ite_false]; exact stand_unmoved fun x q => h x (List.mem_cons_of_mem _ q)

/-- Nothing that a frozen vault does without rights takes from such a venue. -/
theorem keyless_is_quiet (nb : ¬ Broken H Q) {v v' : Vault} {ps : List (Dg × Nat)} {now : Nat} (f : v.frozen = true) {s : L2State} (u : Beneath H Q v s) {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts)
    (key : Keyless H Q N vault k w) (un : ∀ e ∈ v.went, e.1 ≠ slot k) (m : Moves H Q N vault now v ps v') : out v'.escaped (slot k) = out v.escaped (slot k) ∧ ∀ e ∈ v'.went, e.1 ≠ slot k := by
  have rec_ : ∀ R, Opens H Q v.root (slot k) R → R = enc k (.vk w) := fun R o => opened_unique nb o (beneath_has nb u here)
  obtain ⟨mk, flk, ptk, e, keyedk, _⟩ := keyed_vk k w
  rw [e] at rec_
  have shut : ∀ i R, ¬ Opens H Q (stand v.went (slot k) (nar w.commitment)) i R := by rw [stand_unmoved un]; exact key.inner
  cases m with
  | deposit _ _ live => rw [f] at live; cases live
  | settle _ _ _ live => rw [f] at live; cases live
  | windOut live => rw [f] at live; cases live
  | claim => exact ⟨rfl, un⟩
  | reclaim => exact ⟨rfl, un⟩
  | escape i to R p n frozen opens takes some_ fits within rich =>
    have ne : i ≠ slot k := fun q => by subst q; exact key.takes _ _ _ _ (e ▸ rec_ R opens ▸ takes)
    exact ⟨by simp only [out, ne, ite_false, Nat.zero_add], un⟩
  | leave k' x m fl cm pt to com n t d0 began slot' frozen opens keyed unshown clock when at_ moves shown fits within rich =>
    have ne : slotOf k' ≠ slot k := fun q => by
      have := rec_ _ (q ▸ opens)
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl, -⟩ := this
      rw [key.legs] at shown; cases shown
    refine ⟨by simp only [out, ne, ite_false, Nat.zero_add], fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ne
    · exact un e he
  | note k' x m fl cm pt to nf₀ nf₁ n frozen opens keyed shown new two some_ fits within rich =>
    have ne : slotOf k' ≠ slot k := fun q => by
      have := rec_ _ (q ▸ opens)
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl, -⟩ := this
      rw [key.notes] at shown; cases shown
    exact ⟨by simp only [out, ne, ite_false, Nat.zero_add], un⟩
  | below i x' m fl cm pt to nm st us q j R p paid n frozen inst keyed nested opens takes some_ fits within rich =>
    have ne : slotOf i ≠ slot k := fun q => by
      have := rec_ _ (q ▸ inst)
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, -, -, -, rfl, -⟩ := this
      rw [q] at nested
      generalize hst : stand v.went (slot k) (nar w.commitment) = st₀ at nested shut
      cases nested with
      | here => exact shut _ _ opens
      | into _ _ _ _ _ _ _ _ _ _ _ _ _ inst' => exact shut _ _ inst'
    exact ⟨by simp only [out, ne, ite_false, Nat.zero_add], un⟩
  | home k' n ds frozen lies once new fits within rich =>
    refine ⟨out_elsewhere fun d hd => ?_, un⟩
    have tag : ∀ {x m a b c : Dg}, m.a = 1#64 → Opens H Q v.root (slotOf k') [k', x, m, a, b, c] → slotOf k' ≠ slot k := fun sol o q => by
      have := rec_ _ (q ▸ o)
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, -, rfl, -⟩ := this
      rcases keyedk with t | t <;> rw [t] at sol <;> exact absurd sol (by decide)
    cases lies with
    | here _ _ x m a b c sol opens => simp only [List.mem_singleton] at hd; subst hd; exact tag sol opens
    | further _ _ x m a b c i x' m' fl cm pt n' ds' sol opens inst keyed there =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact tag sol opens
      · intro q
        dsimp only at q
        have := rec_ _ (q ▸ inst)
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨-, -, -, -, rfl, -⟩ := this
        rw [q] at there
        generalize stand v.went (slot k) (nar w.commitment) = st₀ at there shut
        cases there with
        | here _ _ _ _ _ _ _ _ o => exact shut _ _ o
        | further _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o => exact shut _ _ o

theorem sum_drop {f g : Word → Nat} {κ : Word} {d : Nat} (at_ : f κ = g κ + d) : ∀ {l : List Word}, l.Nodup → κ ∈ l → (∀ x ∈ l, x ≠ κ → f x = g x) → (l.map f).sum = (l.map g).sum + d
  | x :: l, nd, h, same => by
    obtain ⟨nx, nd⟩ := List.nodup_cons.1 nd
    rcases List.mem_cons.1 h with rfl | h
    · have : l.map f = l.map g := List.map_congr_left fun y hy => same y (List.mem_cons_of_mem _ hy) fun q => nx (q ▸ hy)
      simp only [List.map_cons, List.sum_cons, this, at_]; omega
    · have ne : x ≠ κ := fun q => nx (q ▸ h)
      have ih := sum_drop at_ nd h fun y hy => same y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons, ih, same x List.mem_cons_self ne]; omega

theorem Venue.home_ {s : L2State} {k : Key} {w : VkAccount} {T : Terms} (V : Venue H Q N cfg vault s k w T) {v : Vault} (u : Beneath H Q v s) : wide (nar k) = k := (u.keys _ V.here).symm

/-- What was redeemed of a venue's right, with `q` more that a pool's record allows, is within what it owes. -/
theorem Venue.room (nb : ¬ Broken H Q) {s : L2State} {k : Key} {w : VkAccount} {T : Terms} (V : Venue H Q N cfg vault s k w T) {x : Frozen} (kept : Kept H Q N vault x) (u : Beneath H Q x.v s) {κ : Word}
    (hκ : κ ∈ T.kinds) {i q : Nat} {R : List Dg} (o : Opens H Q x.v.root i R) (has : out (burntOf (cfg.subAsset k κ) x.burnt) i + q ≤ rightsIn (cfg.subAsset k κ) R) :
    redeemed (cfg.subAsset k κ) x.burnt + q ≤ owes w (cfg.subAsset k κ) := by
  obtain ⟨na, sole⟩ := V.rights κ hκ
  have c := rights_within nb u na sole ((kept.burnt _).cons nb o has)
  rw [sole.2, get_of_mem_slots u.slots V.here] at c
  simp only [heldBy, Option.map_some, Option.getD_some, Account.holds, List.map_cons, List.sum_cons] at c
  unfold redeemed owes; omega

/-- **A venue that has the worth of its rights has it after everything.** -/
theorem Covers.step (nb : ¬ Broken H Q) {s : L2State} {k : Key} {w : VkAccount} {T : Terms} (V : Venue H Q N cfg vault s k w T) {now : Nat} {x y : Frozen} {ps : List (Dg × Nat)} (kept : Kept H Q N vault x)
    (u : Beneath H Q x.v s) (c : Covers cfg k w T x) (m : FrozenSubAssetUnwind H Q N cfg vault now x ps y) : Covers cfg k w T y := by
  cases m with
  | other _ v' frozen m new still_ =>
    obtain ⟨o, un⟩ := keyless_is_quiet nb frozen u V.here V.keyless c.2 m
    exact ⟨by rw [o]; exact c.1, un⟩
  | redeemSubAssetNote p xp mp fp cp pp h xh mh fh ch ph to nf₀ nf₁ kind q n frozen pool venue keyed apart right burn pays word new there two some_ has fits within rich =>
    refine ⟨?_, c.2⟩
    have hw := V.home_ u
    by_cases at_ : slotOf h = slot k
    · obtain ⟨mk, flk, ptk, e, _, _⟩ := keyed_vk k w
      have same := opened_unique nb (at_ ▸ venue) (beneath_has nb u V.here)
      rw [show enc (k, Account.vk w).1 (k, Account.vk w).2 = _ from e] at same
      simp only [List.cons.injEq, and_true] at same
      obtain ⟨rfl, rfl, -, -, rfl, -⟩ := same
      rw [at_, stand_unmoved c.2] at pays
      rw [hw] at right has ⊢
      obtain ⟨hκ, rfl⟩ := V.rated _ _ _ _ _ _ _ word.1 word.2 pays
      have room := V.room nb kept u hκ pool has
      have drop : worthLeft cfg k w T x.burnt = worthLeft cfg k w T ((cfg.subAsset k kind, slotOf p, q) :: x.burnt) + q * T.rate kind := by
        refine sum_drop ?_ V.nodup hκ fun κ hk ne => ?_
        · rw [redeemed_same, ← Nat.add_mul]; congr 1; omega
        · rw [redeemed_other fun q => ne ?_]
          have := V.opened κ hk
          rw [← q, right] at this
          exact (Prod.mk.inj (Option.some.inj this)).2.symm
      have := c.1
      simp only [out, at_, ite_true]; omega
    · have same : worthLeft cfg k w T ((cfg.subAsset (wide h) kind, slotOf p, q) :: x.burnt) = worthLeft cfg k w T x.burnt := by
        unfold worthLeft
        congr 1
        refine List.map_congr_left fun κ hk => ?_
        rw [redeemed_other fun e => at_ ?_]
        have := V.opened κ hk
        rw [← e, right] at this
        rw [← (Prod.mk.inj (Option.some.inj this)).1, slot_wide]
      simp only [out, at_, ite_false, Nat.zero_add]
      rw [same]; exact c.1

theorem Unwinds.covers (nb : ¬ Broken H Q) {s : L2State} {k : Key} {w : VkAccount} {T : Terms} (V : Venue H Q N cfg vault s k w T) {x y : Frozen} (run : Unwinds H Q N cfg vault x y) (kept : Kept H Q N vault x)
    (u : Beneath H Q x.v s) (c : Covers cfg k w T x) : Covers cfg k w T y := by
  induction run with
  | here => exact c
  | then_ now r m ih =>
    obtain ⟨k', u'⟩ := r.kept nb kept u
    exact ih.step nb V k' u' m

theorem port_owing {v : VkAccount} (g : OwingAcc (.vk v)) : OwingPort v.port := by
  cases g with
  | good g => cases g with | vk _ g => exact .good g.port
  | vk _ h => exact h

theorem le_sum_map {f : Word → Nat} {κ : Word} : ∀ {l : List Word}, κ ∈ l → f κ ≤ (l.map f).sum
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_sum_map (f := f) h; omega

/-- **Whoever holds a right is paid it, whoever left before.** The venue `k` has the worth of its rights. After any instructions, lamports out of accounts, notes of lamports and other rights, somebody has a finished check, under
the key of the pool `kp`, of a spend of `q` of the kind `kind` that the pool still has, and one under the venue's key of what those are worth. Then the vault pays that, in full. The venue has the worth of the others' still. -/
theorem every_right_is_paid (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) {s : L2State} (u : Beneath H Q v s) {k : Key} {w : VkAccount} {T : Terms} (V : Venue H Q N cfg vault s k w T)
    (covers : Covers cfg k w T ⟨v, [], []⟩) {x : Frozen} (run : Unwinds H Q N cfg vault ⟨v, [], []⟩ x) {kp : Key} {wp : VkAccount} (pool : (kp, .vk wp) ∈ s.accounts) {now q n : Nat} {to nf₀ nf₁ : Dg} {kind : Word}
    (burn : N.proves (nar wp.vk) (rightBurn H vault (nar kp) (nar k) to (stand x.v.went (slot kp) (nar wp.commitment)) nf₀ nf₁ kind q n) = true)
    (pays : N.proves (nar w.vk) (rightPays H vault (nar kp) (nar k) to (nar w.commitment) nf₀ nf₁ kind q n) = true) (word : q < 2 ^ 64 ∧ n < 2 ^ 64)
    (new : (slot kp, nf₀) ∉ x.marks ++ x.v.shown ∧ (slot kp, nf₁) ∉ x.marks ++ x.v.shown) (newThere : (slot k, nf₀) ∉ x.marks ++ x.v.shown ∧ (slot k, nf₁) ∉ x.marks ++ x.v.shown) (two : nf₀ ≠ nf₁)
    (some_ : 0 < q ∧ 0 < n) (has : (out (burntOf (cfg.subAsset k kind) x.burnt) (slot kp) + q : Int) ≤ net wp.port (cfg.subAsset k kind)) :
    n = q * T.rate kind ∧ ∃ y, FrozenSubAssetUnwind H Q N cfg vault now x [(to, n)] y ∧ y.burnt = (cfg.subAsset k kind, slot kp, q) :: x.burnt ∧ y.marks = (slot kp, nf₁) :: (slot kp, nf₀) :: x.marks ∧
      out y.v.escaped (slot k) = out x.v.escaped (slot k) + n ∧ Covers cfg k w T y := by
  obtain ⟨kept, u'⟩ := run.kept nb (kept_at_freeze h f) u
  have c := run.covers nb V (kept_at_freeze h f) u covers
  obtain ⟨hκ, worth⟩ := V.rated _ _ _ _ _ _ _ word.1 word.2 pays
  obtain ⟨na, sole⟩ := V.rights kind hκ
  have hw := V.home_ u
  have apart : slot kp ≠ slot k := fun e => by
    have q' := one_at_place u.slots pool V.here e
    obtain rfl := (Prod.mk.inj q').1
    obtain rfl := Account.vk.inj (Prod.mk.inj q').2
    have := circulating_nonneg sole.1
    rw [sole.2, get_of_mem_slots u.slots V.here] at this
    simp only [heldBy, Option.map_some, Option.getD_some, Account.holds] at this
    omega
  have rich := rights_of_vk (k := kp) (port_owing (u.accounts _ pool)) na
  have has' : out (burntOf (cfg.subAsset k kind) x.burnt) (slot kp) + q ≤ rightsIn (cfg.subAsset k kind) (enc kp (.vk wp)) := by omega
  have openP := beneath_has nb u' pool
  have openV := beneath_has nb u' V.here
  have room := V.room nb kept u' hκ openP has'
  have fits : out x.v.escaped (slot k) + n ≤ lam (.vk w) := by
    have a : (owes w (cfg.subAsset k kind) - redeemed (cfg.subAsset k kind) x.burnt) * T.rate kind ≤ worthLeft cfg k w T x.burnt :=
      le_sum_map (f := fun κ => (owes w (cfg.subAsset k κ) - redeemed (cfg.subAsset k κ) x.burnt) * T.rate κ) hκ
    have b : q * T.rate kind ≤ (owes w (cfg.subAsset k kind) - redeemed (cfg.subAsset k kind) x.burnt) * T.rate kind := Nat.mul_le_mul_right _ (by omega)
    have d := c.1
    omega
  obtain ⟨sol, _, within⟩ := beneath_solvent nb kept.reached u'
  have still_ := stays_ge (m := x.v.escaped) V.here
  have all := (owing_lamports (k := k) (u.accounts _ V.here)).1
  obtain ⟨mp, fp, pp, ep, _, _⟩ := keyed_vk kp wp
  obtain ⟨mh, fh, ph, eh, keyed, _⟩ := keyed_vk k w
  dsimp only at openP openV still_ all
  rw [ep] at openP has'
  rw [eh] at openV all
  have step : FrozenSubAssetUnwind H Q N cfg vault now x [(to, n)] _ :=
    .redeemSubAssetNote x (nar kp) (nar wp.vk) mp fp (nar wp.commitment) pp (nar k) (nar w.vk) mh fh (nar w.commitment) ph to nf₀ nf₁ kind q n kept.frozen openP openV keyed apart (by rw [hw]; exact V.opened _ hκ)
      burn (by rw [show slotOf (nar k) = slot k from rfl, stand_unmoved c.2]; exact pays) word new newThere two some_ (by rw [hw]; exact has') (by rw [all]; exact fits) (by omega) (by omega)
  refine ⟨worth, _, step, by rw [hw]; rfl, rfl, ?_, c.step nb V kept u' step⟩
  show out ((slot k, n) :: x.v.escaped) (slot k) = _
  simp only [out, ite_true]; omega

/-! ### From the notes behind the pool -/

section Notes

open PanZk.Pool.NoteLedger (Notes Input Break)
open PanZk.Zkvm.ShieldedPublicLiquidity (noteAsset)

variable {d : Nat} {scope : List Word} {P : PanZk.Pool.NoteLedger.Asked}

/-- What a finished check of a burn is of: a spend whose trace opens, under roots that the pool's settled notes `L₀` keep, of two notes of the asset `a` that those have not spent, for `q` and what its outputs carry. -/
def RightSpent (P : PanZk.Pool.NoteLedger.Asked) (d : Nat) (scope : List Word) (L₀ : Notes) (a : Asset) (q : Nat) (nf₀ nf₁ : Dg) : Prop :=
  ∃ (i₀ i₁ : Input d scope) (dropped : Nat), i₀.Hashed P ∧ i₁.Hashed P ∧ (i₀.anchor ∈ L₀.anchors ∧ i₁.anchor ∈ L₀.anchors) ∧ (i₀.nf = nf₀.words ∧ i₁.nf = nf₁.words) ∧
    (nf₀.words ∉ L₀.spent ∧ nf₁.words ∉ L₀.spent) ∧ (i₀.asset = noteAsset a ∧ i₁.asset = noteAsset a) ∧ i₀.value.toNat + i₁.value.toNat = q + dropped

/-- A balanced two-input note leg that actually executes is a burn of
the quantity withdrawn. The ledger checks both anchors and freshness,
including the second nullifier against the first. -/
theorem right_spent_of_act {L₀ L : Notes} {a : Asset} {q : Nat} {nf₀ nf₁ : Dg}
    {t : PanZk.Pool.NoteLedger.Act d scope} {x y : Input d scope}
    (ran : L₀.act t = some L) (hashed : t.Hashed P) (even : t.Even)
    (ins : t.ins = [x, y]) (assets : x.asset = noteAsset a ∧ y.asset = noteAsset a)
    (nfs : x.nf = nf₀.words ∧ y.nf = nf₁.words) (out : t.moved (noteAsset a) = -(q : Int)) :
    RightSpent P d scope L₀ a q nf₀ nf₁ ∧ nf₀ ≠ nf₁ := by
  simp only [Notes.act, ins, Option.map_eq_some_iff] at ran
  obtain ⟨_, spent, _⟩ := ran
  simp only [Notes.spendAll] at spent
  split at spent
  · rename_i first
    split at spent
    · rename_i second
      have fresh : y.nf ∉ x.nf :: L₀.spent := second.2
      rw [nfs.1, nfs.2] at fresh
      have hx := hashed.ins x (by rw [ins]; exact List.mem_cons_self)
      have hy := hashed.ins y (by rw [ins]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have value := even (noteAsset a)
      simp only [ins, PanZk.Pool.NoteLedger.taken, assets.1, assets.2, ite_true, out] at value
      refine ⟨⟨x, y, PanZk.Pool.NoteLedger.total (noteAsset a) t.outs + t.rest (noteAsset a),
        hx, hy, ⟨first.1, second.1⟩, nfs, ⟨?_, fun h => fresh (List.mem_cons_of_mem _ h)⟩, assets, by omega⟩, ?_⟩
      · rw [← nfs.1]; exact first.2
      · rintro rfl; exact fresh List.mem_cons_self
    · cases spent
  · cases spent

/-- The notes behind what the vault keeps of a pool (`ShieldedFrozenExit.Behind`, of every asset): the settled ones `L₀`, with those spent that left. `left` says how many of each asset. -/
structure NotesBehind (P : PanZk.Pool.NoteLedger.Asked) (d : Nat) (scope : List Word) (L₀ : Notes) (marks : List (List Word)) (left : Asset → Nat) (L : Notes) : Prop where
  good : PanZk.Pool.NoteLedger.Good P d scope L
  made : L.made = L₀.made
  anchors : L.anchors = L₀.anchors
  spent : ∀ n, n ∈ L.spent ↔ n ∈ marks ∨ n ∈ L₀.spent
  worth : ∀ a, L.live (noteAsset a) + left a ≤ L₀.live (noteAsset a)

theorem notes_at_freeze {L₀ : Notes} (g : PanZk.Pool.NoteLedger.Good P d scope L₀) : NotesBehind P d scope L₀ [] (fun _ => 0) L₀ := ⟨g, rfl, rfl, fun n => by simp, fun _ => Nat.le_refl _⟩

theorem noteAsset_inj {a b : Asset} (h : noteAsset a = noteAsset b) : a = b := (List.cons.inj h).1

/-- **The notes of a right that did not leave are worth what is left of it**: one more spend fits, and there is a ledger behind after it. -/
theorem right_note_fits {L₀ L : Notes} {marks : List (List Word)} {left : Asset → Nat} (b : NotesBehind P d scope L₀ marks left L) {a : Asset} {q : Nat} {nf₀ nf₁ : Dg} (sp : RightSpent P d scope L₀ a q nf₀ nf₁) (two : nf₀ ≠ nf₁)
    (new : nf₀.words ∉ marks ∧ nf₁.words ∉ marks) :
    (left a + q ≤ L₀.live (noteAsset a) ∧ ∃ L', NotesBehind P d scope L₀ (nf₁.words :: nf₀.words :: marks) (fun c => left c + if c = a then q else 0) L') ∨ ∃ y : Input d scope, Break P d L₀.made y := by
  obtain ⟨i₀, i₁, dropped, h₀, h₁, ⟨k₀, k₁⟩, ⟨e₀, e₁⟩, ⟨s₀, s₁⟩, ⟨a₀, a₁⟩, val⟩ := sp
  have f₀ : i₀.nf ∉ L.spent := by rw [e₀]; exact fun h => ((b.spent _).1 h).elim new.1 s₀
  have f₁ : i₁.nf ∉ (L.spend i₀).spent := by
    rw [e₁]
    intro h
    rcases List.mem_cons.1 h with e | h
    · exact two (Dg.words_inj (e.trans e₀)).symm
    · exact ((b.spent _).1 h).elim new.2 s₁
  have t₀ : i₀.anchor ∈ L.anchors := by rw [b.anchors]; exact k₀
  have t₁ : i₁.anchor ∈ (L.spend i₀).anchors := by show _ ∈ L.anchors; rw [b.anchors]; exact k₁
  have all : L.spendAll [i₀, i₁] = some ((L.spend i₀).spend i₁) := by simp only [Notes.spendAll, t₀, f₀, t₁, f₁, not_false_eq_true, and_self, ite_true]
  have hq : ∀ y ∈ [i₀, i₁], y.Hashed P := by
    intro y my
    simp only [List.mem_cons, List.not_mem_nil, or_false] at my
    rcases my with rfl | rfl <;> assumption
  rcases PanZk.Pool.NoteLedger.spendAll_ok [i₀, i₁] b.good hq all with ⟨g, _, v⟩ | ⟨y, _, br⟩
  · refine .inl ⟨?_, (L.spend i₀).spend i₁, g, b.made, b.anchors, fun n => ?_, fun c => ?_⟩
    · have x := v (noteAsset a)
      have y := b.worth a
      simp only [PanZk.Pool.NoteLedger.taken, a₀, a₁, ite_true] at x
      omega
    · show n ∈ i₁.nf :: i₀.nf :: L.spent ↔ _
      simp only [List.mem_cons, b.spent n, e₀, e₁, or_assoc]
    · have x := v (noteAsset c)
      have y := b.worth c
      by_cases e : c = a
      · subst e
        simp only [PanZk.Pool.NoteLedger.taken, a₀, a₁, ite_true] at x ⊢; omega
      · simp only [e, ite_false]; omega
  · rw [b.made] at br; exact .inr ⟨y, br⟩

/-- **Whoever has a note of a right is paid it.** The pool's record covers its notes of the right; `L` is the ledger of notes behind what the vault keeps of the pool. A check has finished of a spend of a note that did not leave, and
one of what it is worth. Then the vault pays that, and there is such a ledger after it. Or two blocks that the spend hashed collide. -/
theorem every_right_note_is_paid (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) {s : L2State} (u : Beneath H Q v s) {k : Key} {w : VkAccount} {T : Terms} (V : Venue H Q N cfg vault s k w T)
    (covers : Covers cfg k w T ⟨v, [], []⟩) {x : Frozen} (run : Unwinds H Q N cfg vault ⟨v, [], []⟩ x) {kp : Key} {wp : VkAccount} (pool : (kp, .vk wp) ∈ s.accounts) {now q n : Nat} {to nf₀ nf₁ : Dg} {kind : Word}
    {L₀ L : Notes} {marks : List (List Word)} {left : Asset → Nat}
    (seen : ∀ to nf₀ nf₁ q n, N.proves (nar wp.vk) (rightBurn H vault (nar kp) (nar k) to (stand x.v.went (slot kp) (nar wp.commitment)) nf₀ nf₁ kind q n) = true → RightSpent P d scope L₀ (cfg.subAsset k kind) q nf₀ nf₁)
    (covered : (L₀.live (noteAsset (cfg.subAsset k kind)) : Int) ≤ net wp.port (cfg.subAsset k kind)) (behind : NotesBehind P d scope L₀ marks left L)
    (same : out (burntOf (cfg.subAsset k kind) x.burnt) (slot kp) = left (cfg.subAsset k kind)) (kept : ∀ m ∈ marks, ∃ nf : Dg, nf.words = m ∧ (slot kp, nf) ∈ x.marks ++ x.v.shown)
    (burn : N.proves (nar wp.vk) (rightBurn H vault (nar kp) (nar k) to (stand x.v.went (slot kp) (nar wp.commitment)) nf₀ nf₁ kind q n) = true)
    (pays : N.proves (nar w.vk) (rightPays H vault (nar kp) (nar k) to (nar w.commitment) nf₀ nf₁ kind q n) = true) (word : q < 2 ^ 64 ∧ n < 2 ^ 64)
    (new : (slot kp, nf₀) ∉ x.marks ++ x.v.shown ∧ (slot kp, nf₁) ∉ x.marks ++ x.v.shown) (newThere : (slot k, nf₀) ∉ x.marks ++ x.v.shown ∧ (slot k, nf₁) ∉ x.marks ++ x.v.shown) (two : nf₀ ≠ nf₁) (some_ : 0 < q ∧ 0 < n) :
    (n = q * T.rate kind ∧ ∃ y L', FrozenSubAssetUnwind H Q N cfg vault now x [(to, n)] y ∧ Covers cfg k w T y ∧
        NotesBehind P d scope L₀ (nf₁.words :: nf₀.words :: marks) (fun c => left c + if c = cfg.subAsset k kind then q else 0) L') ∨ ∃ y : Input d scope, Break P d L₀.made y := by
  have fresh : ∀ nf : Dg, (slot kp, nf) ∉ x.marks ++ x.v.shown → nf.words ∉ marks := fun nf no hm => by
    obtain ⟨nf', e, there⟩ := kept _ hm
    obtain rfl := Dg.words_inj e
    exact no there
  rcases right_note_fits behind (seen _ _ _ _ _ burn) two ⟨fresh _ new.1, fresh _ new.2⟩ with ⟨fits, L', b'⟩ | br
  · obtain ⟨worth, y, step, _, _, _, c⟩ := every_right_is_paid nb h f u V covers run pool (now := now) burn pays word new newThere two some_ (by rw [same]; omega)
    exact .inl ⟨worth, y, L', step, c, b'⟩
  · exact .inr br

end Notes

/-! ### Venues that have it -/

/-- **A ladder at rest has what its bins are worth in lamports**: each bin under the cursor is paid its price and the others nothing, and all of them together have no more than what was paid for them. A right is a bin's whole position.
What a bin has of the other asset is no lamports, and a frozen vault has none of it (`only_lamports_are_owed`). -/
theorem ladder_rates_covered : ∀ (is : List Nat) (xs : List DarkLadderVenue.Lot) (k : Nat), is.Nodup → (is.map fun i => (DarkLadderVenue.payout i xs k).2).sum ≤ DarkLadderVenue.cost (xs.take k)
  | [], _, _, _ => Nat.zero_le _
  | i :: is, xs, k, nd => by
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
    have ih := ladder_rates_covered is (DarkLadderVenue.remove i xs) (DarkLadderVenue.remove i (xs.take k)).length nd
    have c := (DarkLadderVenue.tap_conserves xs k i).2
    rw [List.map_congr_left fun j hj => by rw [DarkLadderVenue.tap_out xs k (fun e => ni (e ▸ hj) : j ≠ i)]] at ih
    simp only [List.map_cons, List.sum_cons]; omega

/-- **A market with an outcome has what its legs are worth**, whatever the outcome is: of no leg are more out than sets were made, and what the legs of a set are paid adds up to what it was made for. -/
theorem market_rates_covered {Ω : Type} {K q : Nat} (B : PartitionMarket.Basis Ω K q) (ω : Ω) (sets : Nat) (n : Nat → Nat) (le : ∀ i < K, n i ≤ sets) : PartitionMarket.total K (fun i => n i * B.pay ω i) ≤ sets * q := by
  have all : sets * q = PartitionMarket.total K fun i => sets * B.pay ω i := by rw [PartitionMarket.total_mul, B.unity ω]
  rw [all]
  have : ∀ j ≤ K, PartitionMarket.total j (fun i => n i * B.pay ω i) ≤ PartitionMarket.total j fun i => sets * B.pay ω i := by
    intro j
    induction j with
    | zero => intro _; exact Nat.le_refl _
    | succ j ih => intro hj; have := ih (by omega); have := Nat.mul_le_mul_right (B.pay ω j) (le j (by omega)); simp only [PartitionMarket.total]; omega
  exact this K (Nat.le_refl _)

/-! ### What fails without each of these -/

/-- **The ordinary port of a step account has no right out**: its accounts have no less than nothing of anything, a venue among them, so where the venue alone issues a right nobody has any. -/
theorem settled_ledgers_owe_no_rights {s : L2State} (g : Book.Good s) {home : Key} {w : VkAccount} (at_ : SolanaSquared.get home s.accounts = some (.vk w)) {a : Asset} (sole : Sole s.accounts home a) : bearerCirculating home s.accounts a = 0 := by
  have c := circulating_nonneg sole.1
  have : GoodAcc (.vk w) := g.ledger.accounts _ (mem_key_of_get at_)
  have p : 0 ≤ net w.port a := by
    cases this with
    | vk _ gv => exact net_nonneg_of_solvent (solvent_of_good gv.port)
  rw [sole.2, at_] at c ⊢
  simp only [heldBy, Option.map_some, Option.getD_some, Account.holds] at c ⊢; omega

/-- **Where somebody else owes the right too, its pools have more of it than the venue has worth for**: the venue owes 5, a stranger 5, and a pool has 10. At one lamport each the notes are worth 10, and the venue has 5. -/
#tooth tooth_without_a_sole_issuer :
    let a : Asset := 9#64
    let l : Ledger := [(1#400, .vk ⟨0#400, none, 0#400, [(native, 5), (a, -5)], 0⟩), (2#400, .vk ⟨0#400, none, 0#400, [(native, 0), (a, -5)], 0⟩), (3#400, .vk ⟨0#400, none, 0#400, [(native, 0), (a, 10)], 0⟩)]
    ¬ Sole l 1#400 a ∧ net (SolanaSquared.held l) a = 0 ∧ owes ⟨0#400, none, 0#400, [(native, 5), (a, -5)], 0⟩ a = 5 ∧ rightsIn a (enc 3#400 (.vk ⟨0#400, none, 0#400, [(native, 0), (a, 10)], 0⟩)) = 10 := by
  refine ⟨fun h => ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have := h.1 (2#400, .vk ⟨0#400, none, 0#400, [(native, 0), ((9#64 : Asset), -5)], 0⟩) (by simp) (by kernel_decide)
  exact absurd this (by kernel_decide)

/-- **Where what a right is paid is not counted at its venue, the vault comes to owe more than it has.** The venue has 5 and another account 5, the vault 10. Five are paid for a right: counted, 5 are owed and 5 are there. Not
counted, 10 are owed; and the same check lets the venue's 5 be paid again. -/
#tooth tooth_without_the_venues_debit :
    let l : Ledger := [(1#400, .vk ⟨0#400, none, 0#400, [(native, 5)], 0⟩), (2#400, .vk ⟨0#400, none, 0#400, [(native, 5)], 0⟩)]
    stays l [] = 10 ∧ stays l [(slot 1#400, 5)] = 5 ∧ stays l [] > 10 - 5 ∧ out [] (slot 1#400) + 5 ≤ lam (.vk ⟨0#400, none, 0#400, [(native, 5)], 0⟩) ∧
      ¬ out [(slot 1#400, 5)] (slot 1#400) + 5 ≤ lam (.vk ⟨0#400, none, 0#400, [(native, 5)], 0⟩) := by
  decide +kernel

theorem two_in_one_hole : ∀ (n : Nat) (f : Nat → Nat), (∀ i ≤ n, f i < n) → ∃ i j, i < j ∧ j ≤ n ∧ f i = f j
  | 0, f, h => absurd (h 0 (Nat.le_refl _)) (Nat.not_lt_zero _)
  | n + 1, f, h => by
    by_cases c : ∃ i, i ≤ n ∧ f i = f (n + 1)
    · obtain ⟨i, hi, e⟩ := c; exact ⟨i, n + 1, by omega, Nat.le_refl _, e⟩
    · have no : ∀ i ≤ n, f i ≠ f (n + 1) := fun i hi e => c ⟨i, hi, e⟩
      obtain ⟨i, j, lt, le, e⟩ := two_in_one_hole n (fun i => if f i = n then f (n + 1) else f i) fun i hi => by
        have a := h i (by omega); have b := h (n + 1) (Nat.le_refl _); have d := no i hi
        split <;> omega
      have a := no i (by omega); have b := no j le
      refine ⟨i, j, lt, by omega, ?_⟩
      split at e <;> split at e <;> omega

/-- **Two kinds of one venue have one id**, whichever venue it is: an id has 63 bits to differ in, and a kind 64. So an id alone does not say what it is worth, and a redemption asks for the kind that the ledger opened it with (`right`). -/
#tooth tooth_two_kinds_have_one_id : ∀ home : Key, ∃ κ κ' : Word, κ ≠ κ' ∧ SolanaSquared.subAsset home κ = SolanaSquared.subAsset home κ' := by
  intro home
  have high : ∀ κ : Word, 2 ^ 63 ≤ (SolanaSquared.subAsset home κ).toNat := fun κ => by
    refine Nat.ge_two_pow_of_testBit (i := 63) ?_
    show (SolanaSquared.subAsset home κ).getLsbD 63 = true
    simp only [SolanaSquared.subAsset, BitVec.getLsbD_or, show (1#64 <<< 63 : BitVec 64).getLsbD 63 = true by decide, Bool.or_true]
  obtain ⟨i, j, lt, le, e⟩ := two_in_one_hole (2 ^ 63) (fun i => (SolanaSquared.subAsset home (BitVec.ofNat 64 i)).toNat - 2 ^ 63) fun i _ => by
    have := (SolanaSquared.subAsset home (BitVec.ofNat 64 i)).isLt; have := high (BitVec.ofNat 64 i); omega
  refine ⟨BitVec.ofNat 64 i, BitVec.ofNat 64 j, fun q => ?_, BitVec.eq_of_toNat_eq ?_⟩
  · have := congrArg BitVec.toNat q
    simp only [BitVec.toNat_ofNat] at this; omega
  · have := high (BitVec.ofNat 64 i); have := high (BitVec.ofNat 64 j); omega

/-! ## Finished checks of the venues' circuits -/

section Circuits

open Dsig.Compiler.SlabCall (Circuit Step Def)
open PanZk.Zkvm.MosaicVkRegistry (checkBaseSat checkBaseSat_eq_true_iff)

/-- Word `i` of a witness kept as one number. -/
def wordAt (w i : Nat) : Word := BitVec.ofNat 64 (w >>> (64 * i))

def packed : List Word → Nat
  | [] => 0
  | x :: l => x.toNat + 2 ^ 64 * packed l

/-- A schedule run on such a witness, each word it defines put in its place. -/
def fill : List Step → Nat → Nat
  | [], w => w
  | s :: ss, w =>
    match s.dsts.foldl (fun acc i => acc ||| ((s.exec (wordAt w) i).toNat <<< (64 * i))) w with
    | 0 => fill ss 0
    | n + 1 => fill ss (n + 1)

/-- The witness that a circuit's schedule makes of its first words. -/
def witnessOf (c : Circuit) (ds : List Def) (ins : List Word) : Nat → Word :=
  wordAt (match c.steps (fun _ => none) ds with
    | some ss => fill ss (packed ins)
    | none => 0)

/-- A redemption of a bin of a ladder, checked: the two accounts, who is paid, the nullifiers, which bin and how it was entered, how many, and the ladder circuit's public words with their witness. -/
structure LadderCheck where
  p : Dg
  h : Dg
  to : Dg
  nf₀ : Dg
  nf₁ : Dg
  bin : Nat
  side : DarkLadderVenue.EntrySide
  q : Nat
  pub : List Word
  wit : Nat → Word

/-- The state a ladder stands in: the digest of its book, which the circuit's first four public words are, and then the cursor and what it holds. The digest is of the prices alone, and with it alone a check could name any cursor. -/
def ladderState (H : Comp) (pub : List Word) : Dg :=
  chain H [⟨pub.getD 0 0#64, pub.getD 1 0#64, pub.getD 2 0#64, pub.getD 3 0#64⟩, ⟨pub.getD 4 0#64, pub.getD 5 0#64, pub.getD 6 0#64, 0#64⟩]

/-- What the bin's price is in the book that the witness opens. -/
def LadderCheck.price (c : LadderCheck) : Nat := (c.wit (10 + c.bin)).toNat

/-- The circuit holds, and the bin is one of its four and under the cursor, so it is paid its price. -/
def LadderCheck.ok (c : LadderCheck) : Bool := checkBaseSat DarkLadderVenue.darkLadderCircuit.base c.pub c.wit && decide (c.bin < (c.pub.getD 4 0#64).toNat)

def LadderCheck.says (H : Comp) (vault : Dg) (c : LadderCheck) : Dg :=
  rightPays H vault c.p c.h c.to (ladderState H c.pub) c.nf₀ c.nf₁ (DarkLadderVenue.binSubAssetKind c.bin c.side) c.q (c.q * c.price)

/-- L1 with the finished checks `cs` under the ladder's key, `SSQMOSVK1` of its circuit. -/
def withLadder (H : Comp) (vault : Dg) (base : Native M) (cs : List LadderCheck) : Native M :=
  { base with proves := fun x d => (x == nar DarkLadderVenue.darkLadderMosaicVk && cs.any fun c => c.ok && d == c.says H vault) || base.proves x d }

/-- The four prices used by redemption, in the circuit's input order. -/
def LadderCheck.book (c : LadderCheck) : List DarkLadderVenue.Lot :=
  [⟨0, (c.wit 10).toNat⟩, ⟨1, (c.wit 11).toNat⟩, ⟨2, (c.wit 12).toNat⟩, ⟨3, (c.wit 13).toNat⟩]

/-- **What a finished check under the ladder's key says**: there is a book of four bins whose digest is in the state the ladder stands in, in order of price, the cursor is above the bin, and the lamports held are what the bins under it
cost. -/
theorem ladder_check_sound {c : LadderCheck} (ok : c.ok = true) :
    let k := c.pub.getD 4 0#64
    let y := c.pub.getD 6 0#64
    let digest := Dsig.Compiler.SlabDsl.turboShake1Block32 DarkLadderVenue.darkLadderCommitTag
      [c.wit 10, c.wit 11, c.wit 12, c.wit 13]
    c.bin < k.toNat ∧ DarkLadderVenue.Ordered c.book ∧ k.toNat ≤ 4 ∧
      c.book[c.bin]? = some ⟨c.bin, c.price⟩ ∧ c.pub.take 4 = digest ∧
      y.toNat = DarkLadderVenue.cost (c.book.take k.toNat) ∧
      ∃ x bp lo hi : Word, c.pub = digest ++ [k, x, y, bp, lo, hi] ∧
        x.toNat + k.toNat = 4 ∧ lo.toNat ≤ k.toNat ∧ k.toNat ≤ hi.toNat ∧
        bp.toNat * k.toNat = y.toNat + DarkLadderVenue.discount bp.toNat c.book := by
  unfold LadderCheck.ok at ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  have sat : DarkLadderVenue.darkLadderCircuit.Sat c.pub c.wit := ⟨(checkBaseSat_eq_true_iff _ _ _).1 ok.1, fun b hb => by cases hb⟩
  obtain ⟨commit, k, x, y, bp, lo, hi, p₀, p₁, p₂, p₃, wires, e, com, ord, all, lower, upper, cost_, opt⟩ :=
    DarkLadderVenue.darkLadderCircuit_sat_sound sat
  simp only [List.cons.injEq, and_true] at wires
  obtain ⟨rfl, rfl, rfl, rfl⟩ := wires
  have four : commit.length = 4 := by rw [com]; exact Dsig.Compiler.SlabDsl.turboShake1Block32_length _ _ _
  have cursor : k = c.pub.getD 4 0#64 := by
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), four]; rfl
  have held : y = c.pub.getD 6 0#64 := by
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), four]; rfl
  have bin := ok.2
  rw [← cursor] at bin
  dsimp only
  rw [← cursor, ← held, ← com]
  refine ⟨bin, ord, by omega, ?_, by rw [e, List.take_left' four], cost_, x, bp, lo, hi, e, all, lower, upper, ?_⟩
  · unfold LadderCheck.price
    have cases_ : c.bin = 0 ∨ c.bin = 1 ∨ c.bin = 2 ∨ c.bin = 3 := by omega
    rcases cases_ with h | h | h | h <;> rw [h] <;> rfl
  · rw [cost_]; exact opt

theorem LadderCheck.ordered {c : LadderCheck} (ok : c.ok = true) : DarkLadderVenue.Ordered c.book :=
  (ladder_check_sound ok).2.1

/-- A pair of finished checks names a single redemption. A checked ladder
opening can supply the valuation directly. The burn must still verify under
the pool key at the pool's current state. -/
inductive RedemptionChecks (H : Comp) (vault : Dg) :
    Native M → Dg → Dg → Dg → Dg → Dg → Dg → Dg → Dg → Dg → Word → Nat → Nat → Prop where
  | native {N : Native M} {poolKey venueKey p h to cp ch nf₀ nf₁ : Dg} {kind : Word} {q n : Nat}
      (burn : N.proves poolKey (rightBurn H vault p h to cp nf₀ nf₁ kind q n) = true)
      (pays : N.proves venueKey (rightPays H vault p h to ch nf₀ nf₁ kind q n) = true) :
      RedemptionChecks H vault N poolKey venueKey p h to cp ch nf₀ nf₁ kind q n
  | ladder {base : Native M} {cs : List LadderCheck} {c : LadderCheck} {poolKey cp : Dg}
      (recorded : c ∈ cs) (ok : c.ok = true)
      (burn : base.proves poolKey (rightBurn H vault c.p c.h c.to cp c.nf₀ c.nf₁
        (DarkLadderVenue.binSubAssetKind c.bin c.side) c.q (c.q * c.price)) = true) :
      RedemptionChecks H vault (withLadder H vault base cs) poolKey (nar DarkLadderVenue.darkLadderMosaicVk)
        c.p c.h c.to cp (ladderState H c.pub) c.nf₀ c.nf₁
        (DarkLadderVenue.binSubAssetKind c.bin c.side) c.q (c.q * c.price)

/-- Both checks finish at the same verifier, including the valuation computed
from the submitted book. -/
theorem RedemptionChecks.accepted {poolKey venueKey p h to cp ch nf₀ nf₁ : Dg} {kind : Word} {q n : Nat}
    (checks : RedemptionChecks H vault N poolKey venueKey p h to cp ch nf₀ nf₁ kind q n) :
    N.proves poolKey (rightBurn H vault p h to cp nf₀ nf₁ kind q n) = true ∧
    N.proves venueKey (rightPays H vault p h to ch nf₀ nf₁ kind q n) = true := by
  cases checks with
  | native burn pays => exact ⟨burn, pays⟩
  | @ladder base cs c poolKey cp recorded ok burn =>
    constructor
    · simp only [withLadder, burn, Bool.or_true]
    · simp only [withLadder, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
      exact .inl ⟨c, recorded, by simp only [LadderCheck.says, ok, beq_self_eq_true, Bool.true_and]⟩

/-- A book of bins at 10, 20, 30 and 40 with the cursor after the second, which holds 30 lamports. -/
def ladderPub : List Word := [0x09c3c718fc8750ea#64, 0xebd738d2113f5750#64, 0xd206aff8794e3d78#64, 0x2a010a0220c6dc06#64, 2#64, 2#64, 30#64, 25#64, 0#64, 4#64]
def ladderWit : Nat → Word := witnessOf DarkLadderVenue.darkLadderCircuit DarkLadderVenue.darkLadderDefs (ladderPub ++ [10#64, 20#64, 30#64, 40#64])

theorem ladder_book_checks : (checkBaseSat DarkLadderVenue.darkLadderCircuit.base ladderPub ladderWit && decide ((ladderWit 11).toNat = 20)) = true := by
  kernel_decide

/-- Keeping this book witness but substituting a zero holding for the cost
of the first two bins cannot pass, even with the original digest. -/
#tooth tooth_ladder_empty_cost_refused : ∀ c : LadderCheck, c.wit = ladderWit →
    c.pub.getD 6 0#64 = 0#64 → c.ok ≠ true := by
  intro c same empty ok
  have projected : ∀ pub w, checkBaseSat DarkLadderVenue.darkLadderCircuit.base pub w = true →
      DarkLadderVenue.darkLadderCircuit.base.pubIoWords.map w = pub := by
    intro pub w good
    simp only [checkBaseSat, Bool.and_eq_true, beq_iff_eq] at good
    exact good.1.1.1.2
  have checked := ladder_book_checks
  rw [LadderCheck.ok, Bool.and_eq_true] at ok
  rw [Bool.and_eq_true] at checked
  have eq := projected _ _ ok.1
  rw [same, projected _ _ checked.1] at eq
  rw [← eq] at empty
  exact absurd empty (by decide)

/-- **There is a finished check under the ladder's key**: of a redemption of the bin at 20, one right for 20 lamports, whoever is paid. -/
theorem ladder_key_pays (H : Comp) (vault : Dg) (base : Native M) (p h to nf₀ nf₁ : Dg) (side : DarkLadderVenue.EntrySide) :
    ∃ cs : List LadderCheck, (∀ c ∈ cs, c.ok = true) ∧ (withLadder H vault base cs).proves (nar DarkLadderVenue.darkLadderMosaicVk)
      (rightPays H vault p h to (ladderState H ladderPub) nf₀ nf₁ (DarkLadderVenue.binSubAssetKind 1 side) 1 20) = true := by
  have k := ladder_book_checks
  rw [Bool.and_eq_true, decide_eq_true_eq] at k
  have ok : (⟨p, h, to, nf₀, nf₁, 1, side, 1, ladderPub, ladderWit⟩ : LadderCheck).ok = true := by
    unfold LadderCheck.ok; rw [k.1]; rfl
  refine ⟨[⟨p, h, to, nf₀, nf₁, 1, side, 1, ladderPub, ladderWit⟩], by simpa using ok, ?_⟩
  have price : (⟨p, h, to, nf₀, nf₁, 1, side, 1, ladderPub, ladderWit⟩ : LadderCheck).price = 20 := k.2
  simp only [withLadder, beq_self_eq_true, List.any_cons, ok, Bool.true_and, LadderCheck.says, price, Nat.one_mul, Bool.or_eq_true, List.any_nil, Bool.or_false]
  exact .inl trivial

/-- A fill of a dealer of three legs with a liquidity of 2^30: it takes 1,515 with a fee of 15 at 30 and 10 in 10,000, and comes to hold 3,000 of the second leg and of the third. -/
def dealerPub : List Word :=
  [1889785709822661750#64, 16452328867237359690#64, 8622636702468156904#64, 13758997523068409465#64, 1740760343650625794#64, 12613978365644269899#64, 15213567565898592926#64,
   10649648657638459494#64, 1073741824#64, 30#64, 10#64, 10000#64, 0#64, 1515#64, 15#64]

def joined : List Nat → Nat
  | [] => 0
  | x :: l => x + 2 ^ 512 * joined l

/-- The words of its witness, eight in each number, the first lowest: the public ones, its books before and after, the prices with their three atoms, what the circuit is shown of the fee and of the exponentials, and then what
`scoringDealerDefs` makes of those. They are written out because the schedule's run is more than a kernel should be asked for. -/
def dealerWit : Nat → Word := wordAt <| joined
  [ 0x93cb2707a5418866d3217318a3ca329eaf0dda7de8b0694b18286c4f4261e902bef1c75953f8d67977a9c2656ddc2de8e45269efc396704a1a39de172f96d476
  , 0x65700a77000000000000000f00000000000005eb00000000000000000000000000002710000000000000000a000000000000001e0000000040000000
  , 0xbb8000000000000000000000000656ffebf0000000065701062000000000000000000000000000000000000000000000000000000006570068f
  , 0x40000000000000000000000000000001000000000000000100000000000000021000000000000000100000000000000020000000000000000000000000000bb8
  , 0x40000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000
  , 0xbb80000000000000bb800000000000000000000000000000bb80000000000000bb800000000000000000000000000000000000000000000270f
  , 0x158e9c5c80f34edd00000000256ffebf000000000000000000000000000000000000000000000fa00000000000000bb80000000000000bb80000000000001770
  , 0xbb800000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000009a900141
  , 0xffffffffffffffff000000009a8ff589158e99a0389552b50000000025700a770000000000000000
  , 0xffffffffffffffff000000009a8ff589158e99a0389552b50000000025700a7700000000000000000000000000000bb800000000000000000000000000000000
  , 0x6570068f0000000065700a773152454c41454447524400000000000000000000000000000000000000000000000000000000000000000000000000000000
  , 0x1f0000000000000000000000000000000000000000000000000000
  , 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  , 0xcb2405b4c8ba549845c61ba5d3963029000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  , 0x7880044449c5afa22a2068a99174a97e50065306a68a132802e0004359fc018b006ea700a60312770082e673210a66b2eb4cd8645095104d4128b603aa09a2f1
  , 0x322e9564054f9e154d962a4018acee01666ce0012115d5002b80534192941083189b06228aec4ea6c30d4f41001000cb189bdc8a14a8dca06a9ddfaa865cc666
  , 0x76f57c5b6d7e029615322ea79d674a9100c54a00038d446d526060d068214c54a0850a32b997c7a9e75244454779cc1009020a35700ea50166fc70341cf90014
  , 0x7b7111186a39635b6db3e283d2ad12ba72837f1649a9dcd44cc441710a6048cfca3af815524bbd58b14f684b652d3c84fc08dc92e5bdc55b32226c821f8eba7a
  , 0x19c80497543f0f19d8e14070f49a6f617af862426aa26164da0ae13229a422e0317eec03267867e03fecfec6b3b1a28e03e8fa3e7980da4ee2351e035d194462
  , 0xbc504a67ff47d60a59e87f2a8f87ffbb733d1f211c8886f61dc1f48ccbe806da02925ecead8b5968392bc93d380814c5783ec4f4ebf973df2a918c01cf98bb49
  , 0x5e5695b1a9e05dddce804c89924a4a085f448151f3d372b7d6a93a9d1ad60a957a3ddeab494508b1a6c7a94b672bb4c52f33609fba09d19dd7b5c8877ef26508
  , 0xe6e8f440d19c5b6d8501efde24f3ff94deedd6f440a9a3ed3a5f6c3edb4cfb4cc8eebfca5cee7b5e75a52eaf1af08a32cdfea42cdc6a9d3c344f515709fa70aa
  , 0xc45c6d528e7bc9468b4c914a07f97273a706ec9ed3f416a9a1ca20e962913ad1270f90b6090b05573beb5823baea73085690a4d3397f347d6cc381a69e07c7d5
  , 0xcd5815527065e3ba1c8b2dbf6ee59c64cd74c5a19fcce4c5892d0b7902c4f5d0a4dc88b406514e555acaf7ec63f88f89fb2be18c4437c09670f23d0a3b3c6bc8
  , 0xa6e7c941107271c89a9b5ddeb411860d18d6b1f4acc7615465a5a7fe7d334ab04ed023ea112b1a3575a086ab8aed538c3a615c025a1b1dba4d68ff4c41435fff
  , 0xebb131cd62730bbcca9045565349b1d682a0c15e6decd3a849082a94a1858eb56355f09db5375426eb128998c8bfe7a2111143a21eaa14a9c135c482b67e0898
  , 0xda32120d35f8339b330440dcda97662f13808f691cb25e3de6c33c9a6425bb2ecd48ce03e8ec15e2a8f5a5e5b6d289f0d50e53d216a80ca492fce1d1acfc67e6
  , 0x9ef4f40457a8ed5c7929e90598df61298c66dc7246394f71965ae3b39b8677f4ead689471d6106254633f50ec82ad68c5406b4ce3b36ca8d968ab0f39cc7a446
  , 0x1b73c5c2705f71014f6dbf217ac59d2b876a56b102a88cdb66ef20f8038eb92c0bc5727c3fbb19e1d437704c9d253da51790f0254c9c0840dc4e6c664318cfe7
  , 0x33bcfcf33680972c861a52dffebbf24366f9ae9fb11cf9b8a6f610c3f7a543cdf59575ca4a2347333f5f0f46c47e3587b6b75010eae046bdd943cfd1ad074090
  , 0xd94d499128b99bb092c531282cd5455acef2995b58db27613dd308e9fcda58c71edcc852595ce11ef1ba89aa1ffa35f91966cf029b0dd292dc4223ab776bb790
  , 0xa6670db7132e27cbb5c08af4dd03e18a061a0a3e4d300ec86c3fd348021a2c29911414b228181368038259654087104484cf3cb79de30c0fb6ae457d5cb7ff24
  , 0x804cadad2bf4e1dcb2d420561ca08ee3c96aac3a26dcb3708cd6586f7b48b1205f099ddf312a781e4af20717f8906a01437ba1dfc9f8a9b4a2960348c108d119
  , 0xda16ea065b0d3b58498d73abb5ea4a34d1183b1ed32b15f426bde26836b7baa188a5ba5245828a98fc57e5d91cb8bd0d1de26b48727a3dde5f15a57bc88dec46
  , 0xaff77ba421820d2c97f49f1303bb3b374e41faa27847384263a811c11dd8231dd4e2a4fe76a2f48d126be9d10d4b5fce8c6bfbf53629a06286dc553311682148
  , 0xdff08e001144f69f787637555476ffc26efa2c4dee9b61e04b1e8129a7379670be8cc43a88a9a0d8b22011b0d66a897fc1920ab9beb0e0c31d6bec8fe02820b7
  , 0xf005199580930233de1ec1e7c6d5774c83fe0e782b26775b450cfdcecd1dd791fde07d550c6d21c4bede30f122992f2e0ff68678649c84a748b08d9fa427a5a4
  , 0x8fe6fd5b941c02daeaa3c0562844ad2e661aed86f34176e659428f3ab3f23bd44e45f7ef9deb9fdcc4054fc55e483cae45d36c96d9fcb29bac733c70daef6cf4
  , 0xb8cd8c6075eb43ac909f0644ce5aceeb05228e7d78df78bdc848a7ee9bb1fe87cf2c6708948d9944478b270a174850abb60459afc717e72ab4130f7f28473a6c
  , 0x6a5676df69f707340102caa79fc6777e1952bca172a12d5e84a7ce82dd36516eaf33f5807c72a96720843d8cb309b4c6a73520dc51774dfc40d173c3e5629814
  , 0xc25206040af422592d0272d08eb71e3eec2989b46686c5fd6ccf915e00c3ac47b91eb806773c275a0af3a6d4ba053bae1dd71747ca1189f7c68189400d707274
  , 0xa8d92cb230b50c3c52b622e77ab4331d67795ddeef8720a063d0e9ed27f31d44b03a2368052a7f6452d70f70c05d5197b5edd23504cdab0422d2f438ecc6fd36
  , 0xff1a0dc3985541d7f62d5f3bbb9a241b55cca30845ae25f363b2a3165564b73b8b5fee96ff5fa1a7db9491e8726a499c6a61c40c16ba5156fa24e3a973a7c8d3
  , 0xd15ca9575fac5340bf5455b567af014bb653d82b8b930228c9750f99562c2ff2fa7c39537c0140db3412e477983dc564fd9af03cbe554309f1060390f7ec2cf2
  , 0x651bd05cd52b335051293c8ac11628898c25d48cc1e176d0ac70b62ca9fd4744d25360ea0a6a9839001ea7ce2ef7b99ec3575b2f6d5d6589879ee3c8570cd0e9
  , 0x99d53e0bf51d62ec22a0f35c43119af4a503e196fe4879138e752e7c62fced9d2e317c3c303c884b250f4d5d4d96e3322c0d3d707c11ef8e4d395b5a7bc5712f
  , 0x7e0f6a48b41da4ba5c3f2153d72e99dcd646505e2dc0dbea8ff9384fe5c3c03a8c056820dbe355bbf64b1712b0f39de652370289f6151518aeeca723b17a04cd
  , 0x3e50d6f677cb4b5e24d23cb71d48dd7b9dc8848e2e1710e83cfa15d2cad3270ac04e3cbc957769b1ec3597afbee55b69cf59ea87d61f3a43c508b5f879e9aa19
  , 0x819908d661cebf425646b373f7461bbf798e8d764f9c612dbef1c75953f8d67977a9c2656ddc2de8e45269efc396704a1a39de172f96d476314718a24490157c
  , 0x5a72ab017bff773c38d32ca9bb02367e4f13ed8c3d25cc3c204f5000d61fa8138e8184421efd6d971f78ab7ba4905d3f9e3f551bfafae1cc9fb0201e2345b8aa
  , 0x331c09b0c606c5ff90c8c073ad5998cc1e97ba058d509cff2b301a5ea4a7f96630677309067a0c67c800dee118bc311791d30f6e0d2c63d0268174a1258d9200
  , 0xbb80000000000000bb8000000000000000000000000656ffebf00000000657010623152454c414544475244403df65516e02eed30989ef79dccdb80
  , 0x1f0000
  , 0x800000000000000000000000000000000000000000000000
  , 0x8082e3af299aa9aee8b131e04605104de988121faa09a221e1516db4c8b9ab254dc61ba5ec07b0e8000000000000000000000000000000000000000000000000
  , 0xfcd3bb00001000cb00195c9be1e8dca0555b5fd545c6c666502103444a870fa284d468a99173560450065307581fb50202e17742c9e8ebd8fe9af00112131276
  , 0x5f524442b3b18c1b0b040a356fe1e502661a3d3e98bd4014322e6a8b62099e150f362a6498acee0264aa75ae4115d5012b80ad09909c1083189bda4bbbe64ea6
  , 0x93a4ce78d34624238c3493e55583002b66d49ad9337ede8078c59f7b624ce2d315322e5ace412a9124c54a0530254412ee60602f86414c4e00850a32b6606790
  , 0x171371ce9bae6df0d51296931ab53b43edf679cf7841d6d1e9107e2dca683e8c4710d0bc686827296c71ea36097dc77f6cc683342bb8a124314626a9c65d7ebb
  , 0x1473f5618817366b91e990a2596c99bf0cf79659af2ab7ff3f840f7a7bb117bd639a06f4146260e78404b4affe6bcd7bc3e7343905161c86de13153022f6c4ba
  , 0xb6d33ca3c0acf5c4bde2ca298983613e04c26f1018b1853a787e2bff4aafd067bf0f40b3a6b082973c436c9f672641234667f685971117ac22646647d3332bcc
  , 0x2a7743d5029daf4bd82cbf9f5fbec8af61cd5eed17c85830c62012d25b36a2d6b70674574a7ef1efc81c00f7ccf5529753f7e0336f961981505167d14c322378
  , 0x733212d7f0f862c467ca168672d6836236e8a02881655d77916f92a25dabe7308b330bb1aaf539da493d9301c344d3a7f12d1c87b1ad05bc03b0e538e91a1d01
  , 0x5505e245c9246415e202e23bea42acca7e2d16dab4805bfcefd56d1f12d5be18c7f3b0499312077cc156fdea16084b17a74bf2f116c39705ef63dedfb3302652
  , 0x5e32c3acf9e78d97fed9b8e65c8f614e300c95278458e5136581e46a8b3ec76b8bffbff2f12f943dd3be3d184e9e5edef3e0f812686f12160fa85b76521f4300
  , 0xca0dc94d35439f43bd2f1efa0ef13ef66b739ae598b79d698f2d61ec34ef6c816fd3f5e1c24347b09264da53502f063b3c7ccea467f480fc5f414c2c07a8a718
  , 0xb5ccbda6f227150a52c2f4686188eac306a717e938076673ca7e476776dbdb753e31a3617af7545060232075670022219d617fcb51abff40fde61d1dd04ea8fe
  , 0xcaeb997dcc3afce0686df73a9d28f8c7b8e216d76bd8c00a98b2cb0168614c68c56bae7191ea461ee8ca4a2364fcdaf592ce05363e862de89aff4ab1a7cdac2f
  , 0x34236f779342308a5df08727a52fefc172dad8ac709eed961692e3caa6257b7714e8adfa3a3a480c2c71bd7b9c121c50379cfa4721cfd9926c99fd24a0d64cd1
  , 0x61c85210d9e5f369294cd31a7cc07183324bf532aed6f15e66e4b544ccf70669fccd145b2c88ceadfa3b5074248a8cc8654b2bb49852597e4776103dbb291deb
  , 0xe13824f91d26aabeac25bca587f72c314998c9b92f20fc38a96e24ea77325fb00accf6462383f11ef62d2479004505ab00eb235f24c174429b4546e701ba0b57
  , 0x9ba6739c6e5b884aee2f24c7e9f017c230373792b4b1a6c99eefa2736b5cb7964ad74cd91ab713903fbae39b3a63793871930dcbaee6ca9e4647b70231a32317
  , 0xd7428589bb16c1dfb66cc99e81bc41d47f836584d7ced5e17c6a3bdd976b231c1320538c9297435457f02b9de73ff90af5cdf99a9f386a4ec26bbe243f33d56
  , 0x81d0a1d058307392199b08a54865a83011d24ad9c06e66fa7d0c4b988044ab2b2d4739d1442e2c8782c64546be6b67903549a335081b1438ef7368af9eb5562d
  , 0xbbdf400cb6c740ad8e207ede92cb882577472e7a33bdf1c5ec5043dee3bdf3c3b653d49bc576e83b19b9440de3ae00af43a3fc7400dcb9a17d61f7c06d1532d9
  , 0x848d4ec64b829cb61ae7c0d23db9a2d531a91baf9e7b081487a12371c96258c5bca9a8a94b7665f2050f7d0b344e3444f0e63188e1f18e08a09708d63ef09049
  , 0xa675a7310f41b897243b16483f7c356259773885b9236d643be5aab18b8de8233300ed7cf68cecbeb09087126beddaa037afe52a059f36967c3ec0b0af3dbcef
  , 0xc602b2f4dd63a3ebc4adabbf36432d6c06aaf5166b5f2ae6717d1658b6f80f43943f235cdfd5df79d8d63252df5ee15eff16c8e95e08af44dca5dd0f3d41ad6b
  , 0xcde10e8e682b311fd200aa0508f8d8bfdcd9ca13183bc348978505049f9a50ace27b2830aaa479ea38a36af91ee8c02e31eb0dee03b09b18f8a532755a1b4250
  , 0x510f33063e73babc4722d0eef08fe9df0ddbe22cbaa66a6906773ace649b597afafef64c5d3b85867f0d3f2928b8a0a12e9df517521cf9b6bc2deb4e543fe184
  , 0xdde402ad92f9c1298b7f6689530e104522464ab8aec78ff62f72fc178dadccd67147e0985ddb7e811e3d2a730377076f659377585dde5eb4ab0dd0a0cf18cc63
  , 0xf67322f1acbfdde086866e1c307b668c45f9c98231bf98c2b7c0e43aebc3dee795157bd74d8d75f2ef1c6750d491b3e3e0d49de9cc6c37b993a340c8b90a6c6c
  , 0x896df8a8534bbdee598f7aeb0d7190b88e98173551fb47dd2998c552377dda16df0230bc3c73cc19647cfb84cb7333aecfce9e3558ac7e5e3f297b2e3d383042
  , 0x775237223b5d6a5309e4a5cce5bd510ed4b9ce94dbee79cf10dbe352c26a2139010c8d63558ad6b1eccfd8b448f6c95639dbd27f43ff41ab4e1b84f83399c3b4
  , 0xa07c3a7b4f5c73a1a7d5138886337ee2e0b234ce6301e33f90acb73e02d8af88c2d9ad5738028124e396b3d74102fa1071170a575cdbf2598f0cd0ccec57ebd1
  , 0x41633543f2b3e139922265ad986d3444ffb654a73ff54b1ceba8c4010572553cbfafb4742474ab26f59bab599044590d47448ca604a8f4f26165f0764e192f3e
  , 0x69ae12f679b21b312a9e81183066f30759bfd399c7ab09bdf4b903da7d7ab7ef7c413595bd640d5a0f994434c2faf45a2b74c039c9c17bd10f83e95088a69650
  , 0x928e8a15f56f5fc32b5104c8c25b721c35f4da9ff057c5a543375cb6ed73e49530738055e72b9f1b0cba94c8909b82648bf1c50ed9aa22305c81d05b446f98c
  , 0xaf0dda7de8b0694b18286c4f4261e902e102c1a3b15bf6a52f841ab7c8d9c164bb8c45b38c4f3de99feaf4e241315afbbeb1754d01c69763aa5c4903a4a52bf7
  , 0xb587e60bea64178739c7aa1c82af5a4b710058b4cb71dcbc5464c857bae4ce3d59ec97a8759a9656ceba5fd21343b1f693cb2707a5418866d3217318a3ca329e
  , 0xefe695ece0269b18f26544879aadd54467fab9f9a06b671a74dbb4d2dd5f70cd020d55275402948e578c6e756a2ac01bc46c33be51ddc0743021fe44cd45aacc
  , 0x4000000000000000b1492396bbfecde45a8e76473ed8470f51980d8a2c08809cb32bf06281b1a5d71d62cc9cf3b98043336dfb8089da27a7db9e00357bfbca8e
  , 0xcae00936fffffffffff00040fffffffffffff877c00000003fffffffffffffffc0000000410000000000000000000000000000020000000000000001
  , 0xfffffffffffffff800000000000000000000000000000000ffffffffffffffe300000000657010620000000065701062fffffffffffff6c100000000cae016f1
  , 0x3fffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000fffffffffffffffffffffffffffffff8ffffffffffffffff
  , 0x4000000000000000400000000000000040000000000000004000000000000000400000000000000030000000000000000000000000000004
  , 0x8000000000000000000000000000000080000000000000004000000000000000
  , 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000
  , 0x40000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000
  , 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000
  , 0x400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000
  , 0x4000000000000000000000000000000000000000000000000000000000000000
  , 0xf0000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000
  , 0x3c000000000000000
  , 0x0
  , 0xc000000000000000000000000000000300000000000000030000000000000000c000000000000000000000000000000000000000000000000000000000000000
  , 0xbb800000000000000000000000000000bb800000000000000000000000000000000000000000000000000000000000017a
  , 0x17600000000000000010000000000000000800000000000000000000000000000bb00000000000000bb00000000000000008000000000000000
  , 0xfffffffffffffff1ffffffffffffffff00000000000002f100000000000002f10000000000000000c00000000000000000000000000000000000000000000177
  , 0xffffffffffffffffffffffffffffffff0000000000000bb80000000000000bb80000000000000bb80000000000000bb800000000000000000000000000000000
  , 0x17700000000000000bb8ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  , 0xffffffffffffffff000000000000232800000000000023280000000000001770ffffffffffffffff0000000000001770ffffffffffffffff0000000000002ee0
  , 0xffffffffffffe88f0000000000002ee0ffffffffffffffff000000000000232800000000000023280000000000001770ffffffffffffe88f0000000000002ee0
  , 0x1d4c0ffffffffffffffff0000000000002ee20000000000002ee00000000000001f400000000000002ee00000000000002328
  , 0x249f000000000000000000000000000000000000000000000000000000000000249f0000000000001f40000000000000000000000000000007530
  , 0x80000000fffffffffffffffffffffffffffff0ff0000000000000000000000000000000000000000000270ff0000000000000f000000000000000000
  , 0xc0000000
  , 0x0
  , 0x3fffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  , 0x2000000000000020000000000000000200000000000000200000000000000008000000000000002000000000000000200000000000000000000000656ffebf
  , 0x120000000000000000000000020000000200000000000000000002000000000002000000000000000
  , 0x40000000ffffffffffffffff000000003fffffff0000000000000001000000000000000000000000000000000000000000000000
  , 0x13520028200000000000000000000000e56ffebfffffffffffffffff0000000000000000000000000000000000000000656ffebf0000000000000000
  , 0x2ee000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000001352002820000000809a1ce3
  , 0x2ee00000000000002ee00000000000000000000000000000000000000000000000000000000000000000000000000000000
  , 0x2ee000000000000000000000000000002ee00000000000002ee00000000000000000000000000000000
  , 0x20000000000000000800000000000000200000000000000020000000000000000000000065700a773fffffffffffffff00000000000002ee0000000000000000
  , 0x20000000000000000000000020000000200000000000000000002000000000002000000000000000002000000000000020000000000000000200000000000000
  , 0x3fffffff0000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
  , 0xffffffffffffffff000000000000000000000000000000000000000065700a77000000000000000000000000000000000000000040000000ffffffffffffffff
  , 0xffffffffffffffffffffffffffffffff000000001351feb1200000003ad48423000000001351feb1200000000000000000000000e5700a77
  , 0x2ee0000000000000000000000000000000000000000000000000000000000000000
  , 0x2ee00000000000002ee00000000000000000000000000000000000000000000000000000000000000000000000000000000
  , 0x20000000000000000000000065700a773fffffffffffffff00000000000002ee00000000000000000000000000000000000000000000000000000000000002ee
  , 0x2000000000002000000000000000002000000000000020000000000000000200000000000000200000000000000008000000000000002000000000000000
  , 0x1200000000000000000000000200000002000000000000000
  , 0x65700a77000000000000000000000000000000000000000040000000ffffffffffffffff000000003fffffff00000000000000010000000000000000
  , 0x1351feb1200000003ad48423000000001351feb1200000000000000000000000e5700a77ffffffffffffffff00000000000000000000000000000000
  , 0xff0000000000000040abcf9cf21df4472b1d35fcb988a192ffffffffffffffffffffffffffffffff ]

/-- The dealer circuit has fifteen public words, including the two commitments,
cash flows and fee. The message covers the full ordered list under its own tag
and names the vault. -/
def dealerWords (vault : Dg) (pub : List Word) : List Dg :=
  vault :: pub.map (fun w => ⟨20#64, w, 0#64, 0#64⟩)

def dealerMessage (H : Comp) (vault : Dg) (pub : List Word) : Dg :=
  chain H (dealerWords vault pub)

structure DealerCheck where
  pub : List Word
  wit : Nat → Word

/-- Dispatch dealer messages at the vault's native verification interface.
The base cannot override a failed check under the dealer's key. -/
def withDealer (H : Comp) (vault : Dg) (base : Native M) (cs : List DealerCheck) : Native M :=
  { base with proves := fun key msg =>
      if key == nar ScoringDealer.scoringDealerMosaicVk then
        cs.any (fun c => msg == dealerMessage H vault c.pub && checkBaseSat ScoringDealer.scoringDealerCircuit.base c.pub c.wit)
      else base.proves key msg }

/-- The accepted witness is in the submitted list and satisfies the circuit
on the exact public words of the queried message. -/
theorem dealer_check_sound {base : Native M} {cs : List DealerCheck} {pub : List Word} (nb : ¬ Broken H Q)
    (query : ChainIn H Q Dg.zero (dealerWords vault pub))
    (asked : ∀ c ∈ cs, ChainIn H Q Dg.zero (dealerWords vault c.pub))
    (ok : (withDealer H vault base cs).proves (nar ScoringDealer.scoringDealerMosaicVk)
      (dealerMessage H vault pub) = true) :
    ∃ c ∈ cs, c.pub = pub ∧ ScoringDealer.scoringDealerCircuit.Sat pub c.wit := by
  simp only [withDealer, ite_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨c, mem, eq, sat⟩ := ok
  have words := congrArg (List.map Dg.b) (List.cons.inj (chain_eq nb query (asked c mem) eq)).2
  simp only [List.map_map, Function.comp_def] at words
  change pub.map id = c.pub.map id at words
  rw [List.map_id, List.map_id] at words
  subst pub
  exact ⟨c, mem, rfl, (checkBaseSat_eq_true_iff _ _ _).1 sat, fun b hb => by cases hb⟩

set_option maxHeartbeats 1000000 in
theorem dealer_book_checks : checkBaseSat ScoringDealer.scoringDealerCircuit.base dealerPub dealerWit = true := by
  kernel_decide

/-- A finished native check under the dealer's key, for this vault, both
commitments, cash in 1515 and fee 15. -/
theorem dealer_key_accepts (H : Comp) (vault : Dg) (base : Native M) :
    (withDealer H vault base [⟨dealerPub, dealerWit⟩]).proves (nar ScoringDealer.scoringDealerMosaicVk)
      (dealerMessage H vault dealerPub) = true ∧
    ScoringDealer.scoringDealerCircuit.Sat dealerPub dealerWit := by
  refine ⟨?_, (checkBaseSat_eq_true_iff _ _ _).1 dealer_book_checks, fun b hb => by cases hb⟩
  simp only [withDealer, beq_self_eq_true, ite_true, List.any_cons, dealer_book_checks, Bool.true_and, Bool.true_or]

/-- The submitted dealer witness grants no acceptance at an unrelated key. -/
#tooth tooth_dealer_wrong_key : ∀ (base : Native M) key, key ≠ nar ScoringDealer.scoringDealerMosaicVk →
    base.proves key (dealerMessage H vault dealerPub) = false →
    (withDealer H vault base [⟨dealerPub, dealerWit⟩]).proves key (dealerMessage H vault dealerPub) = false := by
  intro base key wrong refused
  simpa only [withDealer, beq_iff_eq, ite_eq_right wrong] using refused

/-- Replacing just the fee 15 by 16 fails even if the attacker submits an
opening of the modified message with the original witness. -/
#tooth tooth_dealer_tampered_fee : ∀ (base : Native M),
    let forged := dealerPub.set 14 16#64
    (withDealer H vault base [⟨forged, dealerWit⟩]).proves (nar ScoringDealer.scoringDealerMosaicVk)
      (dealerMessage H vault forged) = false := by
  intro base forged
  have bad : checkBaseSat ScoringDealer.scoringDealerCircuit.base forged dealerWit = false := by
    have honest := dealer_book_checks
    apply Bool.eq_false_iff.2
    intro altered
    simp only [checkBaseSat, Bool.and_eq_true, beq_iff_eq] at honest altered
    exact absurd (honest.1.1.1.2.symm.trans altered.1.1.1.2) (show dealerPub ≠ dealerPub.set 14 16#64 by decide)
  simp only [withDealer, beq_self_eq_true, ite_true, List.any_cons, bad, Bool.true_and, List.any_nil, Bool.or_false]

/-- **The band circuit accepts**: under one posted set, the commitment of four sold bands of one each has a proof, whatever its salt. -/
theorem band_key_accepts (s t : Word) :
    ∃ w, SolanaSquared.PolytopeVault.bandCircuit.Sat (1#64 :: SolanaSquared.PolytopeVault.bandCommit 1#64 1#64 1#64 1#64 s t) w :=
  SolanaSquared.PolytopeVault.bandCircuit_admits_unit s t

end Circuits

/-! ## A key as it is asked to be -/

/-- **The premises about a venue's key have a model**: a key that proves the worth of a right and nothing else, at a rate for each kind, and that does prove it. The hash here keeps the last block, which has the tag and the amounts. -/
theorem a_venue_key_there_is (base : Native M) (kinds : List Word) (rate : Word → Nat) (k : Key) (w : VkAccount) (never : ∀ paid p to n, ¬ Takes (fun _ y => y) (fun _ _ => False) base vault (enc k (.vk w)) paid p to n) :
    ∃ N : Native M, Keyless (fun _ y => y) (fun _ _ => False) N vault k w ∧
      (∀ p to nf₀ nf₁ kind q n, q < 2 ^ 64 → n < 2 ^ 64 → N.proves (nar w.vk) (rightPays (fun _ y => y) vault p (nar k) to (nar w.commitment) nf₀ nf₁ kind q n) = true → kind ∈ kinds ∧ n = q * rate kind) ∧
      ∀ p to nf₀ nf₁, ∀ kind ∈ kinds, ∀ q, q < 2 ^ 64 → q * rate kind < 2 ^ 64 → N.proves (nar w.vk) (rightPays (fun _ y => y) vault p (nar k) to (nar w.commitment) nf₀ nf₁ kind q (q * rate kind)) = true := by
  let N : Native M := { base with proves := fun _ d => d.a == 19#64 && decide (d.b ∈ kinds) && decide (d.d.toNat = d.c.toNat * rate d.b) }
  have back : ∀ {paid p to n}, Takes (fun _ y => y) (fun _ _ => False) N vault (enc k (.vk w)) paid p to n → Takes (fun _ y => y) (fun _ _ => False) base vault (enc k (.vk w)) paid p to n := by
    generalize enc k (.vk w) = R
    intro paid p to n h
    clear never
    induction h with
    | itself k x m a b c paid p sol asked => exact .itself k x m a b c paid p sol asked
    | oneTime k x m fl cm pt to paid ps path tag sig => exact .oneTime k x m fl cm pt to paid ps path tag sig
    | signer k m fl cm pt to paid pk tag made signed => exact .signer (N := base) k m fl cm pt to paid pk tag made signed
    | owner k m fl cm pt to paid prog circuit owner i o tag made signed => exact .owner (N := base) k m fl cm pt to paid prog circuit owner i o tag made signed
    | runs k m fl pt to paid prog circuit owner i o tag made run signed => exact .runs (N := base) k m fl pt to paid prog circuit owner i o tag made run signed
    | treasury k m fl pt to paid floor circuit owner c n ws tag made sat signed => exact .treasury (N := base) k m fl pt to paid floor circuit owner c n ws tag made sat signed
    | unmade k x fl cm to floored number l paid n p plain hashed at_ _ ih => exact .unmade k x fl cm to floored number l paid n p plain hashed at_ ih
  refine ⟨N, ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun paid p to n h => never _ _ _ _ (back h), ?_⟩, ?_, ?_⟩
  · rintro i R ⟨_, _, _, _, _, _, _, _, _, _, ask, _⟩; exact ask.1
  · intro p to nf₀ nf₁ kind q n hq hn h
    have h : ((19#64 : Word) == 19#64 && decide (kind ∈ kinds) && decide ((w64 n).toNat = (w64 q).toNat * rate kind)) = true := h
    rw [w64_toNat hq, w64_toNat hn] at h
    simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  · intro p to nf₀ nf₁ kind hk q hq hn
    show ((19#64 : Word) == 19#64 && decide (kind ∈ kinds) && decide ((w64 (q * rate kind)).toNat = (w64 q).toNat * rate kind)) = true
    rw [w64_toNat hq, w64_toNat hn]
    simp [hk]

/-! ## While the vault lives -/

section Live

open PanZk.Zkvm.ScoringDealer
open PanZk.Zkvm.AccountableLiveness (Desk Since' Audits auditMissingShares silent over count waits takeoverWindow)

/-- Orders filled by a dealer one after another, each at its price and with its fee. -/
def Filled (P : Potential) (kappa kappa' bps : Nat) : DealerState → List FillWithFee → Prop
  | _, [] => True
  | s, f :: fs => f.admissible P kappa kappa' bps s ∧ Filled P kappa kappa' bps (f.effectiveFill.next s) fs

/-- Check every coordinate of every fill in order, charging the fee
before the next order is checked against the resulting inventory. -/
def checkFills (P : Potential) (k k' bps : Nat) : DealerState → List FillWithFee → Bool
  | _, [] => true
  | s, f :: fs =>
    let inventory := f.fill.nextInventory s.inventory
    decide (0 < bps ∧ dispersionFee k k' bps f.netDeltaLegs ≤ f.fee ∧
      f.fill.receive.length = s.inventory.length ∧ f.fill.deliver.length = s.inventory.length ∧
      f.fill.debit ≤ P.value inventory - P.value s.inventory) &&
    (List.range s.inventory.length).all (fun i =>
      decide (valueAt f.fill.deliver i ≤ valueAt s.inventory i + valueAt f.fill.receive i)) &&
    inventory.any (· == 0) && checkFills P k k' bps (f.effectiveFill.next s) fs

theorem filled_of_checks {P : Potential} {k k' bps : Nat} {s : DealerState} {fs : List FillWithFee}
    (ok : checkFills P k k' bps s fs = true) : Filled P k k' bps s fs := by
  induction fs generalizing s with
  | nil => exact True.intro
  | cons f fs ih =>
    rw [checkFills] at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      List.any_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨_, fee, hr, hd, debit⟩, covered⟩, n, mem, rfl⟩, tail⟩ := ok
    obtain ⟨i, bound, eq⟩ := List.getElem_of_mem mem
    refine ⟨⟨fee, hr, hd, covered, ⟨i, bound, ?_⟩, debit⟩, ih tail⟩
    simp [valueAt, List.getElem?_eq_getElem bound, eq]

/-- Delivery of a thousand units of one leg needs a fee of four.
Offering three for the identical delivery fails. -/
#tooth tooth_checked_order_needs_fee :
    let P : Potential := ⟨fun _ => 0, fun _ _ _ => by omega⟩
    let s : DealerState := { cash := 20, inventory := [1000, 0] }
    let f : Fill := ⟨[0, 0], [1000, 0], 0⟩
    checkFills P 30 10 10000 s [⟨f, 4⟩] = true ∧ checkFills P 30 10 10000 s [⟨f, 3⟩] = false := by
  kernel_decide

def fees (fs : List FillWithFee) : Nat := (fs.map (·.fee)).sum

theorem filled_life (P : Potential) (kappa kappa' bps : Nat) : ∀ (fs : List FillWithFee) (s : DealerState), Filled P kappa kappa' bps s fs →
    s.potential P + (fees fs : Int) ≤ (ScoringDealer.run s (fs.map (·.effectiveFill))).potential P
  | [], _, _ => by simp [fees, ScoringDealer.run]
  | f :: fs, s, ⟨a, r⟩ => by
    have ih := filled_life P kappa kappa' bps fs _ r
    have one : s.potential P + (f.fee : Int) ≤ (f.effectiveFill.next s).potential P := by
      obtain ⟨_, _, _, _, _, hdeb⟩ := a
      simp only [DealerState.potential, Fill.next, FillWithFee.effectiveFill, Fill.nextInventory] at *
      omega
    simp only [fees, List.map_cons, List.sum_cons, ScoringDealer.run] at ih ⊢
    omega

/-- **All that anybody gets out of a dealer is its subsidy less the fees**, at any outcome, by any orders, whoever and however many sent them and however they were cut. -/
theorem orders_take_the_subsidy_less_the_fees (P : Potential) (kappa kappa' bps : Nat) (deposit : Int) (K : Nat) (fs : List FillWithFee) (ok : Filled P kappa kappa' bps (founded deposit K) fs) (i : Nat)
    (hi : i < (ScoringDealer.run (founded deposit K) (fs.map (·.effectiveFill))).inventory.length) :
    deposit - (ScoringDealer.run (founded deposit K) (fs.map (·.effectiveFill))).wealth i ≤ P.subsidy K - (fees fs : Int) := by
  have life := filled_life P kappa kappa' bps fs _ ok
  have low := wealth_ge_potential P _ i hi
  simp only [DealerState.potential, founded, Potential.subsidy] at life low ⊢
  omega

/-- **An order cut small pays no fee.** At 30 and 10 in 10,000, an order of 1,000 of one leg of two pays 4, and a thousand orders of one pay nothing. `dispersionFee` rounds down. What the dealer can lose is not moved by it. -/
#tooth tooth_small_orders_pay_no_fee : dispersionFee 30 10 10000 [1000, 0] = 4 ∧ 1000 * dispersionFee 30 10 10000 [1, 0] = 0 := by decide +kernel

variable {K X C E : Type} {n : Nat} {ShareVk Share Proof : Type} {S : PanZk.Zkvm.SolanaSquared.Mempool.Sealing K X C E} {R : AccountableLiveness.Rule n ShareVk Nat Share}
  {says : Nat → PanZk.Zkvm.SolanaSquared.Mempool.Word_ K X → Prop} [∀ i w, Decidable (says i w)] {D : AccountableLiveness.Duty Proof}

open SolanaSquared.Mempool (Post Became)

/-- A payer outside the settlement role. An unrestricted duty lets a payer
settle its own batch and earn a fee even while refunds are disabled. -/
def OutsideDuty (D : AccountableLiveness.Duty Proof) (payer : Dg) : Prop :=
  ∀ root lo hi ds es root' proof, D.verifies payer root lo hi ds es root' proof = false

/-- A live step never refunds a fee. It can only credit the exact purse and
bounty to the authorized settler. An excluded payer cannot be that settler. -/
theorem live_fees_stay {now : Nat} {st st' : Desk C E n Share} {ps : List (Dg × Nat)}
    (live : st.m.p.v.frozen = false) (go : AccountableLiveness.Step S R says D H Q N vault now st ps st') :
    (∃ more, st'.fees = st.fees ++ more) ∧
    (st'.earned = st.earned ∨ ∃ who, st'.earned = (who, st.purse st'.m.p.v.inbox + st.bounty D now st'.m.p.v.inbox) :: st.earned ∧
      (who = D.leader now ∨ waits st.m.p now (takeoverWindow st.m.p) = true ∧ st.m.p.v.inbox < st'.m.p.v.inbox) ∧
      ∀ (i : Nat) (payer : Dg) (a : Nat), st.m.p.v.deposits[i]? = some (payer, a) → OutsideDuty D payer → who ≠ payer) := by
  cases go with
  | post x back l fee _ => exact ⟨⟨[fee], rfl⟩, .inl rfl⟩
  | settle who inbox' es root' proof _ on resolved recorded covered timely proved turn =>
    refine ⟨⟨[], (List.append_nil _).symm⟩, .inr ⟨who, rfl, turn, ?_⟩⟩
    rintro i payer a _ excluded rfl
    unfold OutsideDuty at excluded
    rw [excluded] at proved
    contradiction
  | refund i back a fee frozen => rw [live] at frozen; cases frozen
  | _ => exact ⟨⟨[], (List.append_nil _).symm⟩, .inl rfl⟩

/-- The four entries written together by one post are indexed by the same number. -/
structure Prepaid (C E : Type) where
  i : Nat
  t : Nat
  order : Post C E
  payer : Dg
  amount : Nat
  fee : Nat

def Prepaid.recorded (o : Prepaid C E) (st : Desk C E n Share) : Prop :=
  st.m.q.posts[o.i]? = some (o.t, o.order) ∧ st.m.p.sent[o.i]? = some o.t ∧
  st.m.p.v.deposits[o.i]? = some (o.payer, o.amount) ∧ st.fees[o.i]? = some o.fee

/-- The suffix beginning at an actual post, up to and including the first freeze.
Events are newest first, so a settlement receipt can be located in this very run. -/
inductive PrepaidRun (S : Mempool.Sealing K X C E) (R : AccountableLiveness.Rule n ShareVk Nat Share)
    (says : Nat → Mempool.Word_ K X → Prop) [∀ i w, Decidable (says i w)] (D : AccountableLiveness.Duty Proof)
    (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) :
    Prepaid C E → List (Nat × Desk C E n Share × Desk C E n Share) → Nat → Desk C E n Share → Prop where
  | post {st : Desk C E n Share} {clock now : Nat} (h : Since' S R says D H Q N vault clock st)
      (on : clock ≤ now) (live : st.m.p.v.frozen = false) (x : Post C E) (back : Dg) (a fee : Nat) :
      PrepaidRun S R says D H Q N vault ⟨st.m.p.v.deposits.length, st.m.p.counts now, x, back, a, fee⟩
        [(now, st, st.posted now x back a fee)] now (st.posted now x back a fee)
  | more {st st' : Desk C E n Share} {clock now : Nat} {o events ps}
      (prefixRun : PrepaidRun S R says D H Q N vault o events clock st)
      (on : clock ≤ now) (live : st.m.p.v.frozen = false)
      (step : AccountableLiveness.Step S R says D H Q N vault now st ps st') :
      PrepaidRun S R says D H Q N vault o ((now, st, st') :: events) now st'

variable {o : Prepaid C E} {events : List (Nat × Desk C E n Share × Desk C E n Share)}
  {clock : Nat} {st : Desk C E n Share}

theorem PrepaidRun.since (h : PrepaidRun S R says D H Q N vault o events clock st) :
    Since' S R says D H Q N vault clock st := by
  induction h with
  | post h on live x back a fee => exact .then_ _ on h (.post _ x back a fee live)
  | more _ on _ step ih => exact .then_ _ on ih step

theorem Prepaid.recorded_step {st' : Desk C E n Share} {ps : List (Dg × Nat)} {now : Nat}
    (r : o.recorded st) (live : st.m.p.v.frozen = false)
    (step : AccountableLiveness.Step S R says D H Q N vault now st ps st') : o.recorded st' := by
  obtain ⟨p, t, d, f⟩ := r
  cases step with
  | post =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [Desk.posted]
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 p).1]; exact p
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 t).1]; exact t
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 d).1]; exact d
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 f).1]; exact f
  | resolve q' turn same => exact ⟨by show q'.posts[o.i]? = _; rw [same]; exact p, t, d, f⟩
  | rest ps v' mv same => exact ⟨p, t, by show v'.deposits[o.i]? = _; rw [same]; exact d, f⟩
  | refund _ _ _ _ frozen => rw [live] at frozen; cases frozen
  | _ => exact ⟨p, t, d, f⟩

theorem PrepaidRun.recorded (h : PrepaidRun S R says D H Q N vault o events clock st) : o.recorded st := by
  induction h with
  | @post st clock now reached on live x back a fee =>
    obtain ⟨⟨_, _, port⟩, _, plen, _⟩ := AccountableLiveness.since_facts reached
    have tlen := (since_timed port).all
    have flen := (AccountableLiveness.purse_is_conserved reached).1
    dsimp only [Prepaid.recorded, Desk.posted]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), plen, Nat.sub_self]; rfl
    · rw [List.getElem?_append_right (by omega), tlen, Nat.sub_self]; rfl
    · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · rw [List.getElem?_append_right (by omega), flen, Nat.sub_self]; rfl
  | more _ _ live step ih => exact Prepaid.recorded_step ih live step

theorem fee_in_purse {k : Nat} (r : o.recorded st) (pending : st.m.p.v.inbox ≤ o.i) (taken : o.i < k) :
    o.fee ≤ st.purse k := by
  have m : ((st.fees.take k).drop st.m.p.v.inbox)[o.i - st.m.p.v.inbox]? = some o.fee := by
    rw [List.getElem?_drop, Nat.add_sub_of_le pending, List.getElem?_take_of_lt taken]
    exact r.2.2.2
  have le : ∀ l : List Nat, o.fee ∈ l → o.fee ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hm
      rw [List.sum_cons]
      rcases List.mem_cons.1 hm with e | h
      · omega
      · have := ih h; omega
  exact le _ (List.mem_of_getElem? m)

/-- Every unvouched expiry of this prepaid order uses the shares of this entry,
the actual payment destination, and the bond states on the two sides of that step. -/
def OrderAudits (R : AccountableLiveness.Rule n ShareVk Nat Share)
    (says : Nat → Mempool.Word_ K X → Prop) [∀ i w, Decidable (says i w)]
    (o : Prepaid C E) (events : List (Nat × Desk C E n Share × Desk C E n Share)) : Prop :=
  ∀ now before after, (now, before, after) ∈ events →
    before.m.q.outs.length = o.i → o.i < after.m.q.outs.length →
    ∀ to l c e, o.order = .sealed to l c e → o.t + R.keys < now →
    ¬ Mempool.Vouched (K := K) (M := X) n R.t says (.none_ o.i) →
      let r : AccountableLiveness.Record n Nat Share := ⟨o.t, now, o.i, [o.payer], before.shares o.i⟩
      o.recorded before ∧ after.b = (auditMissingShares R before.b r).getD before.b ∧
      (before.b.next ≤ AccountableLiveness.epochOf R r → count (AccountableLiveness.present R r) < R.t →
        auditMissingShares R before.b r = some after.b ∧
        (∀ j, AccountableLiveness.present R r j = true → after.b.stake j = before.b.stake j) ∧
        (∀ j, silent R before.b r j = true →
          over after.b.stake + amt after.b.rebates < over before.b.stake + amt before.b.rebates))

theorem PrepaidRun.audits (h : PrepaidRun S R says D H Q N vault o events clock st) :
    OrderAudits R says o events := by
  induction h with
  | post h on live x back a fee =>
    intro now before after ev idx advanced
    cases List.mem_singleton.1 ev
    exact absurd advanced (Nat.not_lt_of_ge (Nat.le_of_eq idx))
  | @more st st' clock now o events ps run on live step ih =>
    intro time before after ev idx advanced to l c e sealed_ late unsaid
    rcases List.mem_cons.1 ev with eq | prev
    · cases eq
      have recd := run.recorded
      have at_ := recd.1
      rw [sealed_, ← idx] at at_
      obtain ⟨back, amount, sent, hs, dep, next, audit⟩ :=
        AccountableLiveness.nothing_lapses_unaudited step at_ late (by rw [idx]; exact advanced) (by rw [idx]; exact unsaid)
      rw [idx, recd.2.2.1] at dep
      cases dep
      rw [idx] at hs next audit
      subst sent
      refine ⟨recd, next, fun fresh few => ?_⟩
      obtain ⟨paid, seats⟩ := audit fresh few
      exact ⟨paid, fun j => (seats j).1, fun j silent_ => AccountableLiveness.silence_never_pays paid silent_⟩
    · exact ih time before after prev idx advanced to l c e sealed_ late unsaid

/-- A portfolio opened by one order, with one dealer leg per market. The coefficients
are the net deliveries to the buyer. Dealer fees are included in the effective debits,
whereas the prepaid settlement fee goes to the settler. -/
structure Purchase (Ω : Type) where
  count : Nat
  markets : Nat → PartitionMarket.Market Ω
  seen : MarketRule.Seen
  envelope : ∀ m, SolanaSquared.PolytopeVault.Envelope (markets m)
  prompt : Bool
  cert : SolanaSquared.PolytopeVault.Cert
  posted : Nat
  fill : Nat → FillWithFee
  potential : Nat → Potential
  kappa : Nat
  kappa' : Nat
  bps : Nat

def Purchase.coef {Ω : Type} (p : Purchase Ω) (m i : Nat) : Int :=
  (p.fill m).netDeltaLegs.getD i 0

/-- The readings of an order's portion of the settled book at the two roots.
A missing call or a cancelled order can have no purchase. -/
structure TradingBook (Ω : Type) where
  order : Deposit → Option (Purchase Ω)
  dealer : Dg → Nat → Nat → DealerState
  position : Dg → Nat → SolanaSquared.PolytopeVault.Vault Ω

open SolanaSquared.PolytopeVault (Opened checkPolytopeMarginCert paidFor owedOn)

def TradingBook.Checked {Ω : Type} (b : TradingBook Ω) (pre post : Dg) (i : Nat) (d : Deposit)
    (p : Purchase Ω) : Prop :=
  d.asset = native ∧ 0 < p.count ∧
  (∀ m < p.count, (p.markets m).K = (b.dealer pre i m).inventory.length ∧
    checkFills (p.potential m) p.kappa p.kappa' p.bps (b.dealer pre i m) [p.fill m] = true ∧
    b.dealer post i m = (p.fill m).effectiveFill.next (b.dealer pre i m)) ∧
  (d.amount : Int) + (PanZk.Bushel.UnimodularClearing.sumGoods p.count fun m => (p.fill m).effectiveFill.debit) = p.posted ∧
  Opened p.seen p.count p.markets p.coef p.posted (b.position post i) ∧
  checkPolytopeMarginCert p.count p.markets p.envelope p.coef p.prompt p.posted p.cert = true

/-- The contract required of an application verifier, quantified over its actual
input slice. No order is assumed filled merely because a batch took a deposit. -/
def TradingBook.Verified {Ω : Type} (b : TradingBook Ω) (D : AccountableLiveness.Duty Proof) : Prop :=
  ∀ who pre lo hi ds es post proof, D.verifies who pre lo hi ds es post proof = true →
    ∀ i, lo ≤ i → i < hi → ∀ d, ds[i - lo]? = some d → ∀ p, b.order d = some p →
      b.Checked pre post i d p

def TradingBook.Covered {Ω : Type} (b : TradingBook Ω) (pre post : Dg) (i amount : Nat)
    (p : Purchase Ω) : Prop :=
  let w := b.position post i
  w.cash = (amount : Int) + (PanZk.Bushel.UnimodularClearing.sumGoods p.count fun m => (p.fill m).effectiveFill.debit) ∧
  (∀ m < p.count, (b.dealer pre i m).potential (p.potential m) + ((p.fill m).fee : Int) ≤
      (b.dealer post i m).potential (p.potential m)) ∧
  ∀ ω : Nat → PartitionMarket.Outcome Ω, (∀ m < p.count, PartitionMarket.ByState (p.markets m) p.seen.view (ω m)) →
      (∀ m < p.count, ∀ x, (w.markets m).outcome = some x → ω m = x) →
    (PanZk.Bushel.UnimodularClearing.sumGoods p.count fun m => paidFor (p.markets m) (owedOn w.out m) (ω m)) ≤
      w.cash + (PanZk.Bushel.UnimodularClearing.sumGoods p.count fun m => paidFor (p.markets m) (w.longs m) (ω m))

theorem TradingBook.Checked.covered {Ω : Type} {b : TradingBook Ω} {pre post : Dg} {i : Nat}
    {d : Deposit} {p : Purchase Ω} (h : b.Checked pre post i d p) :
    b.Covered pre post i d.amount p := by
  obtain ⟨_, _, fills, cash, opened, checked⟩ := h
  refine ⟨opened.cash.trans cash.symm, fun m hm => ?_, fun ω valid known => ?_⟩
  · obtain ⟨_, ok, eq⟩ := fills m hm
    have life := filled_life (p.potential m) p.kappa p.kappa' p.bps [p.fill m] (b.dealer pre i m) (filled_of_checks ok)
    simpa [eq, fees, ScoringDealer.run] using life
  · exact (SolanaSquared.PolytopeVault.polytope_vault_zero_liquidation (when_ := fun _ => True)
      opened checked (.refl _) |>.2 ω valid known).1

/-- The entry is one of the proof's exact public deposits. Under an
authenticated book opening, the entire slice replays to the recorded root. -/
def SettledSlice (D : AccountableLiveness.Duty Proof) (H : Comp) (Q : Asked) (vault : Dg)
    (before after : Desk C E n Share) (i : Nat) (d : Deposit) : Prop :=
  let lo := before.m.p.v.inbox
  let hi := after.m.p.v.inbox
  let ds := AccountableLiveness.slice before.m.q.outs lo hi
  ds[i - lo]? = some d ∧
    (∀ {Ω : Type} (b : TradingBook Ω), b.Verified D → ∀ p, b.order d = some p →
      b.Checked before.m.p.v.root after.m.p.v.root i d p ∧ b.Covered before.m.p.v.root after.m.p.v.root i d.amount p) ∧
    ∀ {P : Type} [Nonempty P] {cfg : Config} {be : Backend P} {law : Mempool.Law} {s : L2State},
    AccountableLiveness.Opening D H Q cfg be law vault before.m.p.v.root lo s →
    AccountableLiveness.slice cfg.deposits lo hi = ds →
    let u := Mempool.replay cfg law s ds
    (∃ as, Mempool.Took cfg be law s as u) ∧ u.inbox = hi ∧ Good u ∧ StateIn H Q u ∧ RootIn H Q u ∧ rootOf H u = after.m.p.v.root

theorem settled_slice {before : Desk C E n Share} {now hi i : Nat} {d : Deposit} {who root' : Dg}
    {es : List (Dg × Nat)} {proof : Proof} (lo : before.m.p.v.inbox ≤ i) (lt : i < hi)
    (entry : before.m.q.outs[i]? = some d)
    (proved : D.verifies who before.m.p.v.root before.m.p.v.inbox hi
      (AccountableLiveness.slice before.m.q.outs before.m.p.v.inbox hi) es root' proof = true) :
    SettledSlice D H Q vault before (before.settled D now who hi es root') i d := by
  have hit : (AccountableLiveness.slice before.m.q.outs before.m.p.v.inbox hi)[i - before.m.p.v.inbox]? = some d := by
    dsimp only [AccountableLiveness.slice]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le lo]
    exact entry
  refine ⟨hit, fun b law p order => ?_, ?_⟩
  · have checked := law _ _ _ _ _ _ _ _ proved i lo lt d hit p order
    exact ⟨checked, checked.covered⟩
  · intro P inst cfg be law s opening same
    change AccountableLiveness.slice cfg.deposits before.m.p.v.inbox hi =
      AccountableLiveness.slice before.m.q.outs before.m.p.v.inbox hi at same
    rw [← same] at proved
    have run := opening.executes proved
    rw [same] at run
    exact run

/-- The principal in the message is fixed even when the envelope lapses. -/
def principal : Post C E → Nat
  | .clear d => d.amount
  | .sealed _ a _ _ => a

theorem resolved_principal {i t now : Nat} {x : Post C E} {d : Deposit}
    (h : Became S n R.t R.keys says i t now x d) : d.amount = principal x := by
  cases h <;> rfl

/-- A receipt identifies the transition that took the order, the resolved
deposit, and the fee included in that transition's actual earnings. -/
def OrderPaid (S : Mempool.Sealing K X C E) (R : AccountableLiveness.Rule n ShareVk Nat Share)
    (says : Nat → Mempool.Word_ K X → Prop) [∀ i w, Decidable (says i w)] (D : AccountableLiveness.Duty Proof)
    (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (o : Prepaid C E)
    (events : List (Nat × Desk C E n Share × Desk C E n Share)) : Prop :=
  ∃ now before after who d,
    (now, before, after) ∈ events ∧ AccountableLiveness.Step S R says D H Q N vault now before [] after ∧
    o.recorded before ∧ before.m.p.v.inbox ≤ o.i ∧ o.i < after.m.p.v.inbox ∧
    before.m.q.outs[o.i]? = some d ∧ Became S n R.t R.keys says o.i o.t now o.order d ∧
    d.amount = principal o.order ∧ SettledSlice D H Q vault before after o.i d ∧ o.fee ≤ before.purse after.m.p.v.inbox ∧
    after.earned = (who, before.purse after.m.p.v.inbox + before.bounty D now after.m.p.v.inbox) :: before.earned ∧
    (who = D.leader now ∨ waits before.m.p now (takeoverWindow before.m.p) = true) ∧
    (OutsideDuty D o.payer → who ≠ o.payer)

theorem PrepaidRun.paid (h : PrepaidRun S R says D H Q N vault o events clock st) (taken : o.i < st.m.p.v.inbox) :
    OrderPaid S R says D H Q N vault o events := by
  induction h with
  | post h on live x back a fee =>
    obtain ⟨_, le, _, res, _⟩ := AccountableLiveness.since_facts h
    exact absurd taken (Nat.not_lt_of_ge (Nat.le_trans res le))
  | @more st st' clock now o events ps run on live step ih =>
    by_cases old : o.i < st.m.p.v.inbox
    · obtain ⟨time, pre, post, who, d, mem, receipt⟩ := ih old
      exact ⟨time, pre, post, who, d, List.mem_cons_of_mem _ mem, receipt⟩
    have un : st.m.p.v.inbox ≤ o.i := Nat.le_of_not_lt old
    have r := run.recorded
    obtain ⟨c, le, running⟩ := AccountableLiveness.since_running run.since
    have q := (running_paired running).queue
    cases step with
    | settle who inbox' es root' proof l forward resolved recorded covered timely proved turn =>
      have lt : o.i < inbox' := taken
      have hd := List.getElem?_eq_getElem (l := st.m.q.outs) (Nat.lt_of_lt_of_le lt resolved)
      obtain ⟨t, p, pos, became⟩ := (Mempool.in_order q).2 _ _ hd
      rw [r.1] at pos
      cases pos
      refine ⟨now, st, _, who, _, List.mem_cons_self, .settle st who inbox' es root' proof l forward resolved recorded covered timely proved turn,
        r, un, taken, hd, became.later (Nat.le_trans le on), resolved_principal (R := R) became,
        settled_slice un lt hd proved, fee_in_purse r un lt, rfl, turn.imp id And.left, ?_⟩
      intro excluded eq
      unfold OutsideDuty at excluded
      rw [eq, excluded] at proved
      contradiction
    | rest ps v' mv dep inbox =>
      have : o.i < v'.inbox := taken
      rw [inbox] at this
      exact absurd this old
    | _ => exact absurd taken old

/-- No reclaim can precede the first freeze. -/
theorem PrepaidRun.fresh (h : PrepaidRun S R says D H Q N vault o events clock st) :
    st.m.p.v.reclaimed = [] := by
  obtain ⟨⟨_, _, port⟩, _⟩ := AccountableLiveness.since_facts h.since
  have live := (reached_kept (port_reached port)).live
  cases h with
  | post _ _ l => exact (live l).1
  | more run _ l step =>
    obtain ⟨⟨_, _, previous⟩, _⟩ := AccountableLiveness.since_facts run.since
    have empty := ((reached_kept (port_reached previous)).live l).1
    cases step with
    | rest _ _ _ _ _ _ frozen => exact (live (frozen.trans l)).1
    | refund _ _ _ _ frozen => rw [l] at frozen; cases frozen
    | _ => exact empty

/-- From the deadline, the sender can return the deposit and its fee in the
same slot. The final state consumes both claims, even for a zero fee. -/
def ReturnOrder (S : Mempool.Sealing K X C E) (R : AccountableLiveness.Rule n ShareVk Nat Share)
    (says : Nat → Mempool.Word_ K X → Prop) [∀ i w, Decidable (says i w)] (D : AccountableLiveness.Duty Proof)
    (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (o : Prepaid C E) (now : Nat) (st : Desk C E n Share) : Prop :=
  ∃ frozen claimed refunded,
    (frozen = st ∨ AccountableLiveness.Step S R says D H Q N vault now st [] frozen) ∧
    frozen.m.p.v.frozen = true ∧ o.recorded frozen ∧
    AccountableLiveness.Step S R says D H Q N vault now frozen [(o.payer, o.amount)] claimed ∧
    AccountableLiveness.Step S R says D H Q N vault now claimed [] refunded ∧
    Since' S R says D H Q N vault now refunded ∧ refunded.m.p.v.reclaimed = o.i :: st.m.p.v.reclaimed ∧
    refunded.m.p.v.lamports + o.amount = st.m.p.v.lamports ∧
    refunded.earned = (o.payer, o.fee) :: st.earned ∧ refunded.fees[o.i]? = some 0

theorem PrepaidRun.return_order (h : PrepaidRun S R says D H Q N vault o events clock st)
    (pending : st.m.p.v.inbox ≤ o.i) {now : Nat} (on : clock ≤ now)
    (due : st.m.p.v.frozen = true ∨ max (o.t + st.m.p.window) st.m.p.v.settledAt + st.m.p.v.lease + st.m.p.v.wind < now) :
    ReturnOrder S R says D H Q N vault o now st := by
  obtain ⟨⟨_, _, port⟩, _⟩ := AccountableLiveness.since_facts h.since
  have r := h.recorded
  have fresh : o.i ∉ st.m.p.v.reclaimed := by rw [h.fresh]; simp
  have rich : o.amount ≤ st.m.p.v.lamports := by
    have x := still_ge fresh st.m.p.v.untaken st.m.p.v.inbox pending
      (by rw [Vault.untaken, List.getElem?_drop, Nat.add_sub_of_le pending]; exact r.2.2.1)
    have y := (port_solvent port).1
    omega
  let f : Desk C E n Share := { st with m := ⟨⟨{ st.m.p.v with frozen := true }, st.m.p.sent, st.m.p.window, st.m.p.gap⟩, st.m.q⟩ }
  have freeze : f = st ∨ AccountableLiveness.Step S R says D H Q N vault now st [] f := by
    rcases due with frozen | late
    · left; simp [f, ← frozen]
    by_cases frozen : st.m.p.v.frozen = true
    · left; simp [f, ← frozen]
    refine .inr (.freeze st (by simpa using frozen) (by omega) ?_)
    intro s hs
    have := (since_timed port).grow (o.i - st.m.p.v.inbox) _ s o.t hs
      (by rw [Nat.add_sub_of_le pending]; exact r.2.1)
    omega
  have claim : AccountableLiveness.Step S R says D H Q N vault now f [(o.payer, o.amount)] _ :=
    .rest f _ _ (.reclaim _ o.i o.payer o.amount rfl pending r.2.2.1 fresh rich) rfl rfl rfl rfl
  have restore :
      ∀ {u : Desk C E n Share}, AccountableLiveness.Step S R says D H Q N vault now f [(o.payer, o.amount)] u →
      Since' S R says D H Q N vault now u := by
    intro u take
    rcases freeze with e | go
    · rw [e] at take
      exact .then_ now on h.since take
    · exact .then_ now (Nat.le_refl _) (.then_ now on h.since go) take
  refine ⟨f, _, _, freeze, rfl, r, claim, .refund _ o.i o.payer o.amount o.fee rfl pending r.2.2.1 r.2.2.2,
    .then_ now (Nat.le_refl _) (restore claim) (.refund _ o.i o.payer o.amount o.fee rfl pending r.2.2.1 r.2.2.2),
    rfl, Nat.sub_add_cancel rich, rfl, ?_⟩
  exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 r.2.2.2).1

/-- An identified prepaid order cannot disappear as later orders are sent.
If it was taken, the run contains the precise fee-paying settlement. Otherwise
there is an executable path to return the amount and fee from its deadline. -/
def NoFreeOption (S : Mempool.Sealing K X C E) (R : AccountableLiveness.Rule n ShareVk Nat Share)
    (says : Nat → Mempool.Word_ K X → Prop) [∀ i w, Decidable (says i w)] (D : AccountableLiveness.Duty Proof)
    (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (o : Prepaid C E)
    (events : List (Nat × Desk C E n Share × Desk C E n Share)) (clock : Nat) (st : Desk C E n Share) : Prop :=
  (o.recorded st ∧ OrderAudits R says o events) ∧ (st.fees.drop st.m.p.v.inbox).sum + st.bond + amt st.earned = st.funded ∧
    ((o.i < st.m.p.v.inbox ∧ OrderPaid S R says D H Q N vault o events) ∨
    (st.m.p.v.inbox ≤ o.i ∧ ∀ now, clock ≤ now →
      (st.m.p.v.frozen = true ∨ max (o.t + st.m.p.window) st.m.p.v.settledAt + st.m.p.v.lease + st.m.p.v.wind < now) →
      ReturnOrder S R says D H Q N vault o now st))

theorem no_free_option_and_prepaid_order_nongriefdom
    (h : PrepaidRun S R says D H Q N vault o events clock st) :
    NoFreeOption S R says D H Q N vault o events clock st := by
  refine ⟨⟨h.recorded, h.audits⟩, (AccountableLiveness.purse_is_conserved h.since).2, ?_⟩
  rcases Nat.lt_or_ge o.i st.m.p.v.inbox with past | pending
  · exact .inl ⟨past, h.paid past⟩
  · exact .inr ⟨pending, fun _ on due => h.return_order pending on due⟩

/-- With the desk's deposit check, the funds in the coverage inequality are
the payer's recorded funds. The resolution, fee and certified position all
come from the one event that crossed the order's index. -/
theorem NoFreeOption.funded {Ω : Type} (h : NoFreeOption S R says D H Q N vault o events clock st)
    (paid : AccountableLiveness.PaidIn st) (taken : o.i < st.m.p.v.inbox)
    (b : TradingBook Ω) (verified : b.Verified D) :
    ∃ now before after d who, (now, before, after) ∈ events ∧
      AccountableLiveness.Step S R says D H Q N vault now before [] after ∧
      o.recorded before ∧ before.m.p.v.inbox ≤ o.i ∧ o.i < after.m.p.v.inbox ∧
      before.m.q.outs[o.i]? = some d ∧ Became S n R.t R.keys says o.i o.t now o.order d ∧
      d.amount = o.amount ∧ SettledSlice D H Q vault before after o.i d ∧
      o.fee ≤ before.purse after.m.p.v.inbox ∧
      after.earned = (who, before.purse after.m.p.v.inbox + before.bounty D now after.m.p.v.inbox) :: before.earned ∧
      (who = D.leader now ∨ waits before.m.p now (takeoverWindow before.m.p) = true) ∧
      (OutsideDuty D o.payer → who ≠ o.payer) ∧
      ∀ p, b.order d = some p →
        b.Checked before.m.p.v.root after.m.p.v.root o.i d p ∧
        b.Covered before.m.p.v.root after.m.p.v.root o.i o.amount p := by
  have matchesPost : principal o.order = o.amount := by
    have same := paid o.i o.t o.order o.payer o.amount h.1.1.1 h.1.1.2.2.1
    cases e : o.order <;> rw [e] at same
    · exact same.2
    · exact same
  obtain ⟨_, receipt⟩ := h.2.2.resolve_right (fun pending => Nat.not_lt_of_ge pending.1 taken)
  obtain ⟨now, before, after, who, d, mem, step, recorded, lo, hi, entry, became, face, slice, fee, earned, turn, outside⟩ := receipt
  have amount := face.trans matchesPost
  refine ⟨now, before, after, d, who, mem, step, recorded, lo, hi, entry, became, amount, slice, fee, earned, turn, outside,
    fun p requested => ?_⟩
  obtain ⟨checked, covered⟩ := slice.2.1 b verified p requested
  exact ⟨checked, amount ▸ covered⟩

#assert_std_axioms NoFreeOption.funded

namespace FourSales

set_option exponentiation.threshold 512

open SolanaSquared.PolytopeVault (ladder ladderEnv ladderCert)

def deposit : Deposit := ⟨native, 104, 1#400, some 2#400, none, none⟩
def start : DealerState := ⟨10, [0, 0, 0]⟩
def sale : FillWithFee := ⟨⟨[0, 1, 0], [0, 0, 0], 0⟩, 1⟩
def finish : Dg := ⟨1, 0, 0, 0⟩

def plan : Purchase Nat :=
  ⟨4, ladder, ⟨fun _ _ => none⟩, ladderEnv, true, ladderCert, 100, fun _ => sale,
    fun _ => ⟨fun _ => 0, fun _ _ _ => Int.natCast_nonneg _⟩, 1, 0, 1⟩

def duty : AccountableLiveness.Duty Unit :=
  ⟨fun _ => finish, 0, fun who pre lo hi ds es post _ =>
    decide (who = finish ∧ pre = Dg.zero ∧ lo = 0 ∧ hi = 1 ∧ ds = [deposit] ∧ es = [] ∧ post = finish)⟩

def book (v : SolanaSquared.PolytopeVault.Vault Nat) : TradingBook Nat :=
  ⟨fun d => if d = deposit then some plan else none,
    fun root _ _ => if root = finish then sale.effectiveFill.next start else start, fun _ _ => v⟩

theorem verified {v : SolanaSquared.PolytopeVault.Vault Nat}
    (opened : Opened plan.seen 4 ladder plan.coef 100 v) : (book v).Verified duty := by
  intro who pre lo hi ds es post proof h i low high d at_ p order
  simp only [duty, decide_eq_true_eq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  obtain rfl : i = 0 := by omega
  obtain rfl := Option.some.inj at_
  have eq : plan = p := Option.some.inj (by simpa [book] using order)
  subst p
  refine ⟨rfl, by decide, fun m _ => ⟨rfl, ?_, rfl⟩, by decide, opened, by kernel_decide⟩
  change checkFills (plan.potential 0) 1 0 1 start [sale] = true
  decide

/-- A single posted order sells one unit in each of four markets. Of the 104
deposited, 100 back the short positions and each dealer keeps one. The separate
three-unit processing fee is earned on the very step that takes this deposit. -/
theorem prepaid_sale (b : AccountableLiveness.Bonds n) :
    let order : Prepaid C E := ⟨0, 0, .clear deposit, Dg.zero, 104, 3⟩
    ∃ events st v, PrepaidRun S R says duty H Q N vault order events 0 st ∧
      OrderPaid S R says duty H Q N vault order events ∧ st.earned = [(finish, 3)] ∧
      (book v).Verified duty ∧ (book v).order deposit = some plan ∧
      (book v).Covered Dg.zero st.m.p.v.root order.i order.amount plan := by
  intro order
  let initial : Desk C E n Share :=
    ⟨⟨⟨⟨[], 0, [], Dg.zero, 0, 1, 1, false, [], [], [], [], 0, []⟩, [], 3, 0⟩, ⟨[], []⟩⟩, b, [], 0, [], 0, fun _ _ => none⟩
  let sent := initial.posted 0 (.clear deposit) Dg.zero 104 3
  let resolved := { sent with m := ⟨sent.m.p, { sent.m.q with outs := [deposit] }⟩ }
  have first : PrepaidRun S R says duty H Q N vault order _ 0 sent :=
    .post (.opened _ _ _ _ _ _ _) (Nat.le_refl _) rfl _ _ _ _
  have second : PrepaidRun S R says duty H Q N vault order _ 0 resolved :=
    .more first (Nat.le_refl _) rfl (.resolve sent _ (.pass _ 0 deposit rfl) rfl (by intros; contradiction))
  have last : PrepaidRun S R says duty H Q N vault order _ 0 (resolved.settled duty 0 finish 1 [] finish) :=
    .more second (Nat.le_refl _) rfl (.settle resolved finish 1 [] finish () rfl (Nat.zero_le _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.zero_le _) (by intros; contradiction) rfl (.inl rfl))
  obtain ⟨v, opened⟩ := SolanaSquared.PolytopeVault.opens plan.seen 4 ladder plan.coef 100
  have ok := verified opened
  have paidIn : AccountableLiveness.PaidIn (resolved.settled duty 0 finish 1 [] finish) := by
    intro i t x payer amount post dep
    change [(0, Post.clear deposit)][i]? = some (t, x) at post
    change [(Dg.zero, 104)][i]? = some (payer, amount) at dep
    cases i with
    | zero => cases post; cases dep; exact ⟨rfl, rfl⟩
    | succ => cases post
  have charged := no_free_option_and_prepaid_order_nongriefdom last
  obtain ⟨now, before, after, d, who, mem, _, _, _, hi, _, became, _, _, _, _, _, _, cover⟩ :=
    charged.funded paidIn (Nat.lt_succ_self 0) (book v) ok
  refine ⟨_, _, v, last, last.paid (Nat.lt_succ_self 0), ?_, ok, rfl, ?_⟩
  · simp [Desk.settled, Desk.purse, Desk.bounty, resolved, sent, initial, Desk.posted, waits, takeoverWindow]
  · have same : d = deposit := by cases became; rfl
    subst d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with settled | resolved_ | posted
    · cases settled; exact (cover plan rfl).2
    · cases resolved_; exact absurd hi (Nat.lt_irrefl 0)
    · cases posted; exact absurd hi (Nat.lt_irrefl 0)

/-- No seat replies. Expiry resolves this post to the void instruction and
audits it. The following settlement earns its processing fee without filling it. -/
theorem audited_expiry :
    let sealing : Mempool.Sealing Nat Nat Nat Nat := ⟨Nat.add, Nat.mul, fun _ _ => none, 0#400⟩
    let order : Prepaid Nat Nat := ⟨0, 0, .sealed 1#400 104 7 9, Dg.zero, 104, 3⟩
    let d := Mempool.sealedAs 1#400 104 sealing.void
    let duty' : AccountableLiveness.Duty Unit := { duty with verifies := fun _ _ lo hi ds _ _ _ => decide (lo = 0 ∧ hi = 1 ∧ ds = [d]) }
    ∃ events st before after,
      PrepaidRun sealing AccountableLiveness.four (fun _ _ => False) duty' H Q N vault order events 11 st ∧
      NoFreeOption sealing AccountableLiveness.four (fun _ _ => False) duty' H Q N vault order events 11 st ∧
      OrderPaid sealing AccountableLiveness.four (fun _ _ => False) duty' H Q N vault order events ∧
      (11, before, after) ∈ events ∧ (11, after, st) ∈ events ∧
      before.m.q.outs = [] ∧ after.m.q.outs = [d] ∧ st.earned = [(finish, 3)] ∧
      (∀ v, (book v).order d = none) ∧
      over after.b.stake + amt after.b.rebates < over before.b.stake + amt before.b.rebates := by
  intro sealing order d duty'
  let initial : Desk Nat Nat 4 Nat :=
    ⟨⟨⟨⟨[], 0, [], Dg.zero, 0, 1, 1, false, [], [], [], [], 0, []⟩, [], 12, 0⟩, ⟨[], []⟩⟩,
      ⟨fun _ => 1000, fun _ => 0, 0, [], 0⟩, [], 0, [], 0, fun _ _ => none⟩
  let sent := initial.posted 0 order.order Dg.zero 104 3
  have first : PrepaidRun sealing AccountableLiveness.four (fun _ _ => False) duty' H Q N vault order _ 0 sent :=
    .post (.opened _ _ _ _ _ _ _) (Nat.le_refl _) rfl _ _ _ _
  have second : PrepaidRun sealing AccountableLiveness.four (fun _ _ => False) duty' H Q N vault order _ 11 _ :=
    .more first (Nat.zero_le _) rfl (.lapse sent 0 1#400 104 7 9 Dg.zero 104 rfl (by decide) rfl)
  have last : PrepaidRun sealing AccountableLiveness.four (fun _ _ => False) duty' H Q N vault order _ 11 _ :=
    .more second (Nat.le_refl _) rfl (.settle _ finish 1 [] finish () rfl (Nat.zero_le _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.zero_le _) (by intros; contradiction) rfl (.inl rfl))
  have checked := no_free_option_and_prepaid_order_nongriefdom last
  have audited := checked.1.2 11 sent _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rfl (Nat.lt_succ_self 0) 1#400 104 7 9 rfl (by dsimp only [order]; decide) (by unfold Mempool.Vouched; decide)
  refine ⟨_, _, sent, _, last, checked, last.paid (Nat.lt_succ_self 0), List.mem_cons_of_mem _ List.mem_cons_self,
    List.mem_cons_self, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Desk.settled, Desk.purse, Desk.bounty, sent, initial, Desk.posted, waits, takeoverWindow, duty', duty]
  · intro v; rfl
  · exact (audited.2.2 (Nat.zero_le _) (by change 0 < 3; decide)).2.2 0 (by rfl)

#assert_std_axioms verified prepaid_sale audited_expiry

end FourSales

/-- Replacing the original prepaid fee by a different fee contradicts the run. -/
#tooth tooth_prepaid_fee_immutable : ∀ {o : Prepaid C E} {events clock st},
    PrepaidRun S R says D H Q N vault o events clock st →
    ∀ fee, fee ≠ o.fee → st.fees[o.i]? ≠ some fee := by
  intro o events clock st h fee changed overwrite
  exact changed (Option.some.inj (overwrite.symm.trans h.recorded.2.2.2))

/-- A real post with a positive fee can recover both sums from an idle
vault. Its window, lease and wind each last one slot. -/
#tooth tooth_prepaid_return : ∀ (x : Post C E) (payer : Dg) (b : AccountableLiveness.Bonds n),
    let o : Prepaid C E := ⟨0, 0, x, payer, 17, 3⟩
    ∃ events st, PrepaidRun S R says D H Q N vault o events 0 st ∧ st.b = b ∧ ReturnOrder S R says D H Q N vault o 4 st := by
  intro x payer b o
  have h : PrepaidRun S R says D H Q N vault o _ 0 _ :=
    .post (.opened Dg.zero 1 1 1 0 b 0) (Nat.le_refl _) rfl x payer 17 3
  exact ⟨_, _, h, rfl, h.return_order (Nat.le_refl 0) (Nat.zero_le _) (.inr (show 3 < 4 by decide))⟩

/-- General financial inequalities, independent of the projected prepaid order.
These apply to all dealer fills, certified short portfolios and successful audits. -/
def FinancialBounds {M : Type} (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (S : PanZk.Zkvm.SolanaSquared.Mempool.Sealing K X C E) (R : AccountableLiveness.Rule n ShareVk Nat Share)
    (says : Nat → PanZk.Zkvm.SolanaSquared.Mempool.Word_ K X → Prop) [∀ i w, Decidable (says i w)] (D : AccountableLiveness.Duty Proof) : Prop :=
    (∀ (P : Potential) (kappa kappa' bps : Nat) (deposit : Int) (K : Nat) (fs : List FillWithFee), Filled P kappa kappa' bps (founded deposit K) fs →
      ∀ i < (ScoringDealer.run (founded deposit K) (fs.map (·.effectiveFill))).inventory.length,
        deposit - (ScoringDealer.run (founded deposit K) (fs.map (·.effectiveFill))).wealth i ≤ P.subsidy K - (fees fs : Int)) ∧
    (∀ (kappa kappa' bps : Nat) (dq : List Int) (c : Int), dispersionFee kappa kappa' bps (dq.map (· + c)) = dispersionFee kappa kappa' bps dq) ∧
    (∀ {Ω : Type} {R : MarketRule.Seen} {N : Nat} {Ms : Nat → PartitionMarket.Market Ω} {prompt : Bool} {when_ : Nat → Prop} {env : ∀ m, SolanaSquared.PolytopeVault.Envelope (Ms m)} {coef : Nat → Nat → Int} {posted : Nat}
      {c : SolanaSquared.PolytopeVault.Cert} {v w : SolanaSquared.PolytopeVault.Vault Ω}, SolanaSquared.PolytopeVault.Opened R N Ms coef posted v → SolanaSquared.PolytopeVault.checkPolytopeMarginCert N Ms env coef prompt posted c = true →
      SolanaSquared.PolytopeVault.VRuns R N Ms when_ v w → 0 ≤ w.cash ∧ ∀ ω : Nat → PartitionMarket.Outcome Ω, (∀ m < N, PartitionMarket.ByState (Ms m) R.view (ω m)) → (∀ m < N, ∀ x, (w.markets m).outcome = some x → ω m = x) →
        (PanZk.Bushel.UnimodularClearing.sumGoods N fun m => SolanaSquared.PolytopeVault.paidFor (Ms m) (SolanaSquared.PolytopeVault.owedOn w.out m) (ω m)) ≤
          w.cash + PanZk.Bushel.UnimodularClearing.sumGoods N fun m => SolanaSquared.PolytopeVault.paidFor (Ms m) (w.longs m) (ω m)) ∧
    (∀ posted < 100, ∀ prompt c, SolanaSquared.PolytopeVault.checkPolytopeMarginCert 4 SolanaSquared.PolytopeVault.ladder SolanaSquared.PolytopeVault.ladderEnv SolanaSquared.PolytopeVault.soldLadder.coef prompt posted c = false) ∧
    (∀ {b b' : AccountableLiveness.Bonds n} {r : AccountableLiveness.Record n Nat Share}, auditMissingShares R b r = some b' →
      (∀ j, silent R b r j = true → over b'.stake + amt b'.rebates < over b.stake + amt b.rebates) ∧ ∀ j, AccountableLiveness.present R r j = true → b'.stake j = b.stake j) ∧
    (∀ {clock : Nat} {st : Desk C E n Share}, Since' S R says D H Q N vault clock st → ∀ {i t a now : Nat} {back : Dg}, st.m.p.sent[i]? = some t → st.m.p.v.deposits[i]? = some (back, a) →
      max (t + st.m.p.window) st.m.p.v.settledAt + st.m.p.v.lease + st.m.p.v.wind < now → i < st.m.p.v.inbox ∨ i ∈ st.m.p.v.reclaimed ∨
        ∃ st₁, (st.m.p.v.frozen = true ∧ st₁ = st ∨ AccountableLiveness.Step S R says D H Q N vault now st [] st₁) ∧ ∃ st₂, AccountableLiveness.Step S R says D H Q N vault now st₁ [(back, a)] st₂)

theorem financial_bounds : FinancialBounds H Q N vault S R says D := by
  refine ⟨orders_take_the_subsidy_less_the_fees, dispersionFee_wash_invariant, fun o c r => ?_, SolanaSquared.PolytopeVault.polytope_strictly_beats_separable_cover.2.2, fun h => ⟨fun j q => AccountableLiveness.silence_never_pays h q, fun j q => ?_⟩,
    fun h => AccountableLiveness.an_entry_is_taken_or_returned h⟩
  · obtain ⟨cash, all⟩ := SolanaSquared.PolytopeVault.polytope_vault_zero_liquidation o c r
    exact ⟨cash, fun ω a b => (all ω a b).1⟩
  · obtain ⟨rfl, -⟩ := AccountableLiveness.audit_is h
    show _ - AccountableLiveness.debit R _ _ j = _
    rw [AccountableLiveness.present_pays_nothing q]; rfl

/-! ## All of it -/

/-- **A ledger that meets what is asked of one**: a venue owes five of a right at two lamports each and has ten, and a pool has the five. It alone issues them, what is out is what it owes, and it has their worth. -/
theorem a_ledger_there_is :
    let home : Key := 1#400
    let cfg : Config :=
      { bridged := fun _ => false
        assetOf := fun _ => 0#64
        deposits := []
        empty := 0#400
        names := fun _ => none
        handoverTx := fun _ _ _ => 0#400
        home := fun _ _ _ _ => 0#400
        subAsset := fun _ κ => κ ||| (1#64 <<< 63)
        subAssetOwner := fun a => some (home, a &&& 0x7FFFFFFFFFFFFFFF#64) }
    let w : VkAccount := ⟨0#400, none, 0#400, [(native, 10), (cfg.subAsset home 7#64, -5)], 0⟩
    let l : Ledger := [(home, .vk w), (2#400, .vk ⟨0#400, none, 0#400, [(native, 0), (cfg.subAsset home 7#64, 5)], 0⟩)]
    let T : Terms := ⟨[7#64], fun _ => 2⟩
    isHomeSubAsset cfg home (cfg.subAsset home 7#64) = true ∧ (∀ e ∈ l, OwingAcc e.2) ∧ Sole l home (cfg.subAsset home 7#64) ∧ bearerCirculating home l (cfg.subAsset home 7#64) = 5 ∧ worthLeft cfg home w T [] = 10 ∧ lam (.vk w) = 10 := by
  refine ⟨by kernel_decide, fun e he => ?_, ⟨by kernel_decide, by kernel_decide⟩, by kernel_decide, by kernel_decide, by kernel_decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact .vk _ (.owes 10 _ 5 (by decide) (by decide) (by decide))
  · exact .vk _ (.good (.two 0 _ 5 (by decide) (by decide) (by decide)))

/-- **What somebody with a claim on a venue has, to the end.** The ledger `s` was reached by any actions, under any verifiers, from one in which nobody had the venue's rights; and it is under the root of a vault that is frozen now. The
venue's key proves of its rights what they are worth and nothing else (`keyed`), and the venue has that much (`covers`). Then, unless blocks that were hashed collide, after any instructions of the frozen vault in any order:

1. the vault has all that it still owes, together, and no account was paid more than it had;
2. of each right of the venue no more was redeemed than is out, and that is what the venue owes;
3. whoever holds a right that a pool still has, with the two checks, is paid what it is worth in full, and the venue has the worth of the others' after it;
4. the order posted in this history was taken by an identifiable settlement, or
   its deposit and fee can be recovered in the same slot from the frozen desk. -/
theorem financial_solvency_and_nongriefdom_capstone {P : Type} {be : Backend P} (nb : ¬ Broken H Q) (above : ∀ a, cfg.aside a = true → cfg.bridged a = true)
    (history : PrepaidRun S R says D H Q N vault o events clock st) {v : Vault} (same : st.m.p.v = v)
    (f : v.frozen = true) {s₀ s : L2State} {acts : List (Action P)}
    (ran : applyAll cfg be s₀ acts = some s) (nd : (s₀.accounts.map (·.1)).Nodup) (ports : EntriesPortSolvent cfg s₀.accounts) (u : Beneath H Q v s) {k : Key} {w : VkAccount} {T : Terms} (here : (k, .vk w) ∈ s.accounts)
    (kinds : T.kinds.Nodup)
    (rights : ∀ κ ∈ T.kinds, cfg.subAssetOwner (cfg.subAsset k κ) = some (k, κ) ∧ cfg.bridged (cfg.subAsset k κ) = false ∧ cfg.subAsset k κ ≠ native ∧ (∀ j, cfg.assetOf j ≠ cfg.subAsset k κ) ∧
      Unminted (cfg.subAsset k κ) s₀.accounts ∧ supply s₀ (cfg.subAsset k κ) = 0 ∧ net s₀.vault (cfg.subAsset k κ) = 0)
    (keyed : Keyless H Q N vault k w ∧ ∀ p to nf₀ nf₁ kind q n, q < 2 ^ 64 → n < 2 ^ 64 → N.proves (nar w.vk) (rightPays H vault p (nar k) to (nar w.commitment) nf₀ nf₁ kind q n) = true → kind ∈ T.kinds ∧ n = q * T.rate kind)
    (covers : Covers cfg k w T ⟨v, [], []⟩) {x : Frozen} (run : Unwinds H Q N cfg vault ⟨v, [], []⟩ x) :
    (still x.v.untaken x.v.inbox x.v.reclaimed + still x.v.exits 0 x.v.claimed + stays s.accounts x.v.escaped ≤ x.v.lamports ∧ ∀ e ∈ s.accounts, out x.v.escaped (slot e.1) ≤ lam e.2) ∧
    (∀ κ ∈ T.kinds, (redeemed (cfg.subAsset k κ) x.burnt : Int) ≤ bearerCirculating k s.accounts (cfg.subAsset k κ) ∧ bearerCirculating k s.accounts (cfg.subAsset k κ) = -net w.port (cfg.subAsset k κ)) ∧
    (∀ {kp : Key} {wp : VkAccount}, (kp, .vk wp) ∈ s.accounts → ∀ {now q n : Nat} {to nf₀ nf₁ : Dg} {kind : Word},
      RedemptionChecks H vault N (nar wp.vk) (nar w.vk) (nar kp) (nar k) to (stand x.v.went (slot kp) (nar wp.commitment))
        (nar w.commitment) nf₀ nf₁ kind q n → q < 2 ^ 64 ∧ n < 2 ^ 64 →
      (slot kp, nf₀) ∉ x.marks ++ x.v.shown ∧ (slot kp, nf₁) ∉ x.marks ++ x.v.shown → (slot k, nf₀) ∉ x.marks ++ x.v.shown ∧ (slot k, nf₁) ∉ x.marks ++ x.v.shown → nf₀ ≠ nf₁ → 0 < q ∧ 0 < n →
      (out (burntOf (cfg.subAsset k kind) x.burnt) (slot kp) + q : Int) ≤ net wp.port (cfg.subAsset k kind) →
      n = q * T.rate kind ∧ ∃ y, FrozenSubAssetUnwind H Q N cfg vault now x [(to, n)] y ∧ y.burnt = (cfg.subAsset k kind, slot kp, q) :: x.burnt ∧ y.marks = (slot kp, nf₁) :: (slot kp, nf₀) :: x.marks ∧
        out y.v.escaped (slot k) = out x.v.escaped (slot k) + n ∧ Covers cfg k w T y) ∧
    NoFreeOption S R says D H Q N vault o events clock st := by
  obtain ⟨⟨_, _, port⟩, _⟩ := AccountableLiveness.since_facts history.since
  have h : Reached H Q N vault v := same ▸ port_reached port
  have sole : ∀ κ ∈ T.kinds, Sole s.accounts k (cfg.subAsset k κ) := fun κ hk => by
    obtain ⟨own, br, na, no, un, sup, va⟩ := rights κ hk
    have is : isHomeSubAsset cfg k (cfg.subAsset k κ) = true := by simp [isHomeSubAsset, own, br, na]
    exact subAsset_sole_issuer_backed is no ran nd un ports sup va (counted_of (Bool.eq_false_iff.2 fun t => by rw [above _ t] at br; cases br))
  have V : Venue H Q N cfg vault s k w T := ⟨here, keyed.1, kinds, fun κ hk => (rights κ hk).1, fun κ hk => ⟨(rights κ hk).2.2.1, sole κ hk⟩, keyed.2⟩
  obtain ⟨a, b, c⟩ := frozen_subasset_unwind_preserves_vault_solvency nb h f u run
  refine ⟨⟨a, b⟩, fun κ hk => ⟨(c k _ (V.rights κ hk).1 (sole κ hk)).1, ?_⟩, fun pool _ _ _ _ _ _ _ checks word new there two some_ has =>
      every_right_is_paid nb h f u V covers run pool checks.accepted.1 checks.accepted.2 word new there two some_ has,
    no_free_option_and_prepaid_order_nongriefdom history⟩
  rw [(sole κ hk).2, get_of_mem_slots u.slots here]; rfl


/-! ### One execution through the capstone

The test uses a finite dictionary of compression calls. Each asked pair can be
decoded from its label. This makes the collision premise a checked property
of this execution. The key and duty below are executable test verifiers. -/
namespace Example

set_option exponentiation.threshold 512

/-- The two first key hashes are distinct from the keys and have low digits zero and one. -/
def tag (i : Nat) : Dg :=
  ⟨w64 (if i = 100 then 4294967296 else if i = 300 then 4294967297 else i), 0#64, 0#64, 0#64⟩

def label (x : Dg) : Nat :=
  if x.a = 4294967296#64 then 100 else if x.a = 4294967297#64 then 300 else x.a.toNat

def venue : VkAccount := ⟨0#400, none, 0#400, [(native, 10), (7#64, -5)], 1⟩
def pool : VkAccount := ⟨4#400, none, 0#400, [(native, 0), (7#64, 5)], 1⟩
def dep : Deposit := ⟨native, 10, 0#400, none, none, none⟩
def config : Config :=
  { bridged := fun a => a == native, assetOf := fun _ => native, deposits := [dep], empty := 0#400
    names := fun _ => some [0#400, 1#400], handoverTx := fun _ _ _ => 0#400, home := fun _ _ _ _ => 0#400
    subAsset := fun _ kind => kind, subAssetOwner := fun a => some (0#400, a) }

def initial : L2State :=
  let empty : VkAccount := ⟨0#400, none, 0#400, [(native, 0)], 0⟩
  ⟨[(0#400, .vk empty), (1#400, .vk { empty with vk := 4#400 })], [], [(native, 0)], 0, 0, [], 0, 0⟩

def issued : L2State := ⟨[(0#400, .vk venue), (1#400, .vk pool)], [], [(native, 10)], 0, 1, [1#400], 0, 0⟩

def verifier : Backend Nat :=
  { builtin := fun _ _ => false, bytecode := fun _ _ => false
    leg := fun _ st proof => st.tx == 1#400 && st.key.toNat == proof && st.nonce == 0 &&
      st.deltas == [⟨7#64, if proof == 0 then BitVec.ofInt 64 (-5) else 5#64⟩]
    handover := fun _ _ _ _ _ _ => false, floor := fun _ _ _ => false }

def actions : List (Action Nat) := [.deposit, .exec ⟨1#400, [], .builtin 0,
  [⟨0#400, 0#400, [⟨7#64, BitVec.ofInt 64 (-5)⟩], 0, 0⟩, ⟨1#400, 0#400, [⟨7#64, 5#64⟩], 1, 0⟩], [], 0⟩]

theorem issuance : applyAll config verifier initial actions = some issued := by kernel_decide

/-- The labels 100, 200 and 500 start the empty, accounts and done subtrees. -/
def compress (x y : Dg) : Dg :=
  if y.a = 18#64 ∨ y.a = 19#64 then y
  else if y.a = 1#64 ∨ y.a = 13#64 then tag 300
  else match label x, label y with
    | 0, 0 => tag 100
    | 100, 0 => tag 41
    | 41, 5 => tag 42
    | 42, 0 => tag 43
    | 43, 0 => tag 44
    | 44, 2 => tag 45
    | 300, 0 => tag 400
    | 0, 400 => tag 500
    | 300, 4 => tag 52
    | 52, 5 => tag 53
    | 53, 0 => tag 54
    | 54, 0 => tag 55
    | 55, 2 => tag 56
    | 45, 56 => tag 200
    | 0, 231 => tag 61
    | 61, 531 => tag 62
    | 62, 0 => tag 63
    | 0, 63 => tag 64
    | 64, 131 => tag 65
    | 65, 10 => tag 66
    | a, _ => tag (a + 1)

def decode (z : Dg) : Dg × Dg :=
  match label z with
  | 100 => (tag 0, tag 0)
  | 41 => (tag 100, tag 0)
  | 42 => (tag 41, ⟨tagPlain, 1#64, 0#64, 0#64⟩)
  | 43 => (tag 42, tag 0)
  | 44 => (tag 43, tag 0)
  | 45 => (tag 44, portW venue.port)
  | 300 => (tag 0, tag 1)
  | 400 => (tag 300, tag 0)
  | 500 => (tag 0, tag 400)
  | 52 => (tag 300, tag 4)
  | 53 => (tag 52, ⟨tagPlain, 1#64, 0#64, 0#64⟩)
  | 54 => (tag 53, tag 0)
  | 55 => (tag 54, tag 0)
  | 56 => (tag 55, portW pool.port)
  | 200 => (tag 45, tag 56)
  | 61 => (tag 0, tag 231)
  | 62 => (tag 61, tag 531)
  | 63 => (tag 62, ⟨0#64, 1#64, 0#64, 0#64⟩)
  | 64 => (tag 0, tag 63)
  | 65 => (tag 64, tag 131)
  | 66 => (tag 65, tag 10)
  | i => (tag (i - 1), tag (100 + (i - 1) % 100))

def asked (x y : Dg) : Prop := decode (compress x y) = (x, y) ∧ compress x y ≠ Dg.zero

theorem sound : ¬ Broken compress asked := by
  rintro (⟨a, b, c, d, ha, hc, ne, e⟩ | ⟨a, b, ha, e⟩)
  · exact ne (ha.1.symm.trans ((congrArg decode e).trans hc.1))
  · exact ha.2 e

def level (base i j : Nat) : Dg := if j = 0 then tag (base + i) else tag (100 + i)

set_option maxHeartbeats 1500000 in
theorem checkLevels : ∀ b ∈ [100, 200, 500], ∀ i ∈ List.range 31,
    compress (tag (b + i)) (tag (100 + i)) = tag (b + (i + 1)) ∧
    asked (tag (b + i)) (tag (100 + i)) := by
  unfold asked
  kernel_decide

theorem tower {b : Nat} (hb : b ∈ [100, 200, 500]) :
    ∀ n i, i + n ≤ 31 → TreeIn compress asked n (level b i) ∧ treeRoot compress n (level b i) = tag (b + (i + n))
  | 0, i, _ => ⟨trivial, rfl⟩
  | n + 1, i, lim => by
    have lt : i ∈ List.range 31 := List.mem_range.2 (by omega)
    have hi := checkLevels b hb i lt
    have lo := checkLevels 100 List.mem_cons_self i lt
    have eq : up compress (level b i) = level b (i + 1) := by
      funext j
      cases j with
      | zero => exact hi.1
      | succ j =>
        simp only [up, level, Nat.mul_succ, Nat.succ_ne_zero, ite_false]
        exact lo.1
    obtain ⟨tree, root⟩ := tower hb n (i + 1) (by omega)
    rw [TreeIn, treeRoot, eq, show i + (n + 1) = i + 1 + n by omega]
    refine ⟨⟨fun j _ => ?_, tree⟩, root⟩
    cases j with
    | zero => exact hi.2
    | succ j =>
      simp only [level, Nat.mul_succ, Nat.succ_ne_zero, ite_false]
      exact lo.2

/-- Both keys already separate at their first digit. This identifies the cells
of the example and discharges the recursive obligations below each cell. -/
theorem firstDigit (f : Nat → Dg) (small : ∀ i, f i ≠ Dg.zero → i = 0 ∨ i = 1) :
    (fun d => cell compress 7 1 (only compress 0 d f)) = f ∧
    ∀ d, CellIn compress asked 7 1 (only compress 0 d f) := by
  have addr (i) (hi : f i ≠ Dg.zero) : digit 0 (placeOf compress i) = i := by
    rcases small i hi with rfl | rfl <;> decide
  have uniq (d i) (hi : only compress 0 d f i ≠ Dg.zero) : i = d :=
    (addr i (only_ne hi).2).symm.trans (only_ne hi).1
  constructor
  · funext d
    by_cases h : f d = Dg.zero
    · rw [h]
      apply cell_none
      intro i
      apply Classical.byContradiction; intro hi
      exact (only_ne hi).2 ((uniq d i hi).symm ▸ h)
    · have e : only compress 0 d f d = f d := by rw [only, if_pos (addr d h)]
      exact (cell_sole (i := d) ⟨by rw [e]; exact h, uniq d⟩).trans e
  · intro d
    rw [CellIn]
    rintro ⟨i, j, ne, hi, hj⟩
    exact False.elim (ne ((uniq d i hi).trans (uniq d j hj).symm))

set_option maxHeartbeats 1500000 in
theorem sparse : WholeIn compress asked (accLeaf compress issued.accounts) ∧
    mapRoot compress (accLeaf compress issued.accounts) = tag 231 ∧
    mapRoot compress (setLeaf compress issued.done) = tag 531 ∧
    mapRoot compress (setLeaf compress issued.registry) = tag 131 := by
  have leaves : ∀ j, accLeaf compress issued.accounts j =
      if j = 0 then tag 45 else if j = 1 then tag 56 else Dg.zero := by
    intro j
    have zero : slot 0#400 = 0 := by decide
    have one : slot 1#400 = 1 := by decide
    simp only [issued, accLeaf, List.find?_cons, List.find?_nil, zero, one]
    by_cases a : j = 0
    · subst j; rfl
    by_cases b : j = 1
    · subst j; rfl
    simp [a, b, show (0 == j) = false by simp [Ne.symm a], show (1 == j) = false by simp [Ne.symm b]]
  have done : ∀ j, setLeaf compress issued.done j = if j = 1 then tag 400 else Dg.zero := by
    intro j
    have one : regNum 1#400 = 1 := by decide
    simp only [issued, setLeaf, List.find?_cons, List.find?_nil, one]
    by_cases b : j = 1
    · subst j; rfl
    simp [b, show (1 == j) = false by simp [Ne.symm b]]
  have pairs : ∀ j, asked (accLeaf compress issued.accounts (2*j)) (accLeaf compress issued.accounts (2*j+1)) ∧
      compress (accLeaf compress issued.accounts (2*j)) (accLeaf compress issued.accounts (2*j+1)) = level 200 0 j := by
    intro j
    rw [leaves, leaves, level]
    by_cases h : j = 0
    · subst j; unfold asked; decide
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]
    unfold asked; decide
  have eq : up compress (accLeaf compress issued.accounts) = level 200 0 := funext fun j => (pairs j).2
  have d : up compress (setLeaf compress issued.done) = level 500 0 := by
    funext j
    rw [up, done, done, level]
    by_cases h : j = 0
    · subst j; rfl
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]
    rfl
  have r : up compress (setLeaf compress issued.registry) = level 100 0 := by
    funext j
    unfold level; split <;> rfl
  obtain ⟨ac, cells⟩ := firstDigit (accLeaf compress issued.accounts) (by
    intro j hj
    rw [leaves] at hj
    by_cases e : j = 0
    · exact .inl e
    · exact .inr (by apply Classical.byContradiction; intro ne; simp [e, ne] at hj))
  have dc := (firstDigit (setLeaf compress issued.done) (by
    intro j hj
    rw [done] at hj
    exact .inr (by apply Classical.byContradiction; intro ne; simp [ne] at hj))).1
  have rc := (firstDigit (setLeaf compress issued.registry) (fun _ h => absurd rfl h)).1
  have step (f : Nat → Dg) : treeRoot compress 32 f = treeRoot compress 31 (up compress f) := rfl
  have a := tower (b := 200) (by decide) 31 0 (by decide)
  refine ⟨⟨?_, ?_, cells⟩, ?_⟩
  · intro j hj
    rw [leaves] at hj
    by_cases h : j = 0
    · subst j
      exact enc_val (k := 0#400) (a := .vk venue) (by simp only [enc, ChainIn, asked]; kernel_decide)
    have e : j = 1 := by apply Classical.byContradiction; intro ne; simp [h, ne] at hj
    subst j
    exact enc_val (k := 1#400) (a := .vk pool) (by simp only [enc, ChainIn, asked]; kernel_decide)
  · rw [ac]
    change TreeIn compress asked (31+1) _
    rw [TreeIn, eq]
    exact ⟨fun j _ => (pairs j).1, a.1⟩
  · unfold mapRoot PanZk.Zkvm.SolanaSquared.Book.level
    rw [ac, dc, rc, step, step, step, eq, d, r]
    exact ⟨a.2, (tower (b := 500) (by decide) 31 0 (by decide)).2,
      (tower (b := 100) (by decide) 31 0 (by decide)).2⟩

theorem root : rootOf compress issued = tag 66 := by
  unfold rootOf headerRoot
  simp only [header, commit, nar_wide, sparse.2.1, sparse.2.2.1, sparse.2.2.2]
  rfl

theorem ledger : LedgerIn compress asked issued.accounts := by
  refine ⟨sparse.1, ?_⟩
  intro e he
  simp only [issued, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp only [enc, ChainIn, asked] <;> kernel_decide

theorem root_asked : RootIn compress asked issued := by
  simp only [RootIn, header, commit, nar_wide, sparse.2.1, sparse.2.2.1, sparse.2.2.2, ChainIn, asked]
  kernel_decide

def reader : Native Nat :=
  { signs := fun _ _ => false, vk := fun _ => tag 88, made := fun _ => false
    runs := fun _ _ => none, satisfied := fun _ _ _ _ => false, admitted := fun _ _ => false
    cell := fun _ => Dg.zero, consentTo := fun _ => 0#400, carries := fun _ => none, ordered := fun _ => none
    stuck := fun _ _ _ _ _ _ => false
    proves := fun key d => ((key == tag 0 && d.a == 19#64) || (key == tag 4 && d.a == 18#64)) &&
      d.b == 7#64 && decide (d.d.toNat = d.c.toNat * 2) }

theorem path_ne_zero : ∀ {p : List Dg} {i : Nat} {v r : Dg}, p ≠ [] → Path compress asked p i v r → r ≠ Dg.zero
  | _ :: p, i, v, r, _, h => by
    rw [Path] at h
    split at h
    all_goals
      cases p with
      | nil => exact h.2.2 ▸ h.1.2
      | cons a l => exact path_ne_zero (List.cons_ne_nil _ _) h.2

theorem shut : Keyless compress asked reader (tag 90) 0#400 venue := by
  refine ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro paid proof to n take
    change Takes compress asked reader (tag 90) [tag 0, tag 0, ⟨tagPlain, 1#64, 0#64, 0#64⟩, tag 0, tag 0, portW venue.port] paid proof to n at take
    cases take with
    | itself =>
      have sol : tagPlain = 1#64 ∨ tagPlain = 2#64 ∨ tagPlain = 3#64 := by assumption
      exact absurd sol (by decide)
    | oneTime =>
      rename_i sig
      obtain ⟨i, _, _, len, _, _, _, _, pathOk⟩ := sig
      exact path_ne_zero (fun e => by rw [e] at len; cases len) pathOk rfl
  · rintro i record ⟨_, _, _, _, _, _, _, _, _, _, _, chainIn, eq⟩
    exact chain_ne_zero sound chainIn (by simp) eq.symm

def terms : Terms := ⟨[7#64], fun _ => 2⟩

theorem rated : ∀ p to nf₀ nf₁ kind q n, q < 2 ^ 64 → n < 2 ^ 64 →
    reader.proves (nar venue.vk) (rightPays compress (tag 90) p (nar 0#400) to (nar venue.commitment) nf₀ nf₁ kind q n) = true →
    kind ∈ terms.kinds ∧ n = q * terms.rate kind := by
  intro p to nf₀ nf₁ kind q n smallQ smallN h
  change ((kind == 7#64) && decide ((w64 n).toNat = (w64 q).toNat * 2)) = true at h
  rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, w64_toNat smallQ, w64_toNat smallN] at h
  exact ⟨by simp [terms, h.1], h.2⟩

def sealing : Mempool.Sealing Nat Nat Nat Nat := ⟨Nat.add, Nat.mul, fun _ _ => none, 0#400⟩
/-- Recorded opening votes from the first three of four seats. A vote
specifies the index, key and message. None of these seats signed a refusal. -/
def signed (seat : Nat) : Mempool.Word_ Nat Nat → Bool
  | .opens i key msg => [(0, 0, 7, 10), (1, 0, 7, 10), (2, 0, 7, 10)].contains (seat, i, key, msg)
  | .none_ _ => false

abbrev votes (seat : Nat) (w : Mempool.Word_ Nat Nat) : Prop := signed seat w = true

#tooth tooth_votes_bind_message :
    Mempool.Vouched 4 3 votes (.opens 0 7 10) ∧ ¬ Mempool.Vouched 4 3 votes (.opens 0 7 11) ∧
    ¬ Mempool.Vouched 4 3 votes (.none_ 0) ∧ ¬ votes 3 (.opens 0 7 10) := by
  unfold Mempool.Vouched
  decide

/-- This test verifier accepts the submitted deposit only at cursor zero,
with the exact kernel execution and the root computed above. -/
def duty : AccountableLiveness.Duty Nat :=
  ⟨fun _ => tag 80, 0, fun who pre lo hi ds es post proof =>
    who == tag 80 && pre == tag 70 && lo == 0 && hi == 1 && ds == [dep] && es == [] && post == tag 66 &&
    proof == 1 && decide (applyAll config verifier initial actions = some issued)⟩

abbrev Counter := Desk Nat Nat 4 Nat
def opened : Counter :=
  ⟨⟨⟨⟨[], 0, [], tag 70, 0, 1, 1, false, [], [], [], [], 0, []⟩, [], 3, 0⟩, ⟨[], []⟩⟩,
    ⟨fun _ => 1000, fun _ => 0, 0, [], 0⟩, [], 0, [], 0, fun _ _ => none⟩

def posted := opened.posted 0 (.clear dep) (tag 81) 10 3
def resolved : Counter := { posted with m := ⟨posted.m.p, { posted.m.q with outs := [dep] }⟩ }
def settled := resolved.settled duty 0 (tag 80) 1 [] (tag 66)
def frozen : Counter := { settled with m := ⟨⟨{ settled.m.p.v with frozen := true }, [0], 3, 0⟩, settled.m.q⟩ }
def purchase : Prepaid Nat Nat := ⟨0, 0, .clear dep, tag 81, 10, 3⟩
def trace := [(3, settled, frozen), (0, resolved, settled), (0, posted, resolved), (0, opened, posted)]

theorem history : PrepaidRun sealing AccountableLiveness.four votes duty compress asked reader (tag 90) purchase trace 3 frozen := by
  have h : Since' sealing AccountableLiveness.four votes duty compress asked reader (tag 90) 0 opened := .opened _ _ _ _ _ _ _
  have first : PrepaidRun sealing AccountableLiveness.four votes duty compress asked reader (tag 90) purchase _ 0 posted :=
    .post h (Nat.le_refl _) rfl (.clear dep) (tag 81) 10 3
  have second : PrepaidRun sealing AccountableLiveness.four votes duty compress asked reader (tag 90) purchase _ 0 resolved :=
    .more first (Nat.le_refl _) rfl (.resolve posted _ (.pass _ 0 dep rfl) rfl (by intros; contradiction))
  have third : PrepaidRun sealing AccountableLiveness.four votes duty compress asked reader (tag 90) purchase _ 0 settled :=
    .more second (Nat.le_refl _) rfl (.settle resolved (tag 80) 1 [] (tag 66) 1 rfl (by decide) (by decide)
      (by decide) (by decide) (by intros; contradiction) (by kernel_decide) (.inl rfl))
  exact .more third (by decide) rfl (.freeze settled rfl (by decide) (by intros; contradiction))

theorem beneath : Beneath compress asked frozen.m.p.v issued := by
  refine ⟨?_, ?_, ?_, ledger, root_asked, root.symm, ?_, ?_⟩
  · intro e he
    simp only [issued, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> unfold Narrow <;> decide
  · intro e he
    simp only [issued, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact .vk _ (.owes 10 7#64 5 (by decide) (by decide) (by decide))
    · exact .vk _ (.good (.two 0 7#64 5 (by decide) (by decide) (by decide)))
  · simp only [issued, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil]
    decide
  · unfold Backed; kernel_decide
  · kernel_decide

theorem ports : EntriesPortSolvent config initial.accounts := by
  intro e he v hv
  simp only [initial, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> cases hv <;> rfl

theorem rights : ∀ κ ∈ terms.kinds,
    config.subAssetOwner (config.subAsset 0#400 κ) = some (0#400, κ) ∧
    config.bridged (config.subAsset 0#400 κ) = false ∧ config.subAsset 0#400 κ ≠ native ∧
    (∀ j, config.assetOf j ≠ config.subAsset 0#400 κ) ∧
    Unminted (config.subAsset 0#400 κ) initial.accounts ∧ supply initial (config.subAsset 0#400 κ) = 0 ∧
    net initial.vault (config.subAsset 0#400 κ) = 0 := by
  intro κ h
  simp only [terms, List.mem_singleton] at h
  subst κ
  refine ⟨rfl, rfl, by decide, fun _ => show native ≠ 7#64 from by decide, ?_, by decide, by decide⟩
  intro e he n a m d mint
  simp only [initial, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> cases mint

set_option maxHeartbeats 1500000 in
/-- An actual prepaid post and settlement, followed by the freeze and a
ten-lamport redemption to the same address. The three-lamport fee is a
separate credit in the desk's earnings. Both checks and the payout are
obtained under the same native verifier as the live trace. -/
#tooth tooth_capstone_pays :
    PrepaidRun sealing AccountableLiveness.four votes duty compress asked reader (tag 90) purchase trace 3 frozen ∧
    frozen.m.p.v.frozen = true ∧ Beneath compress asked frozen.m.p.v issued ∧
    applyAll config verifier initial actions = some issued ∧
    NoFreeOption sealing AccountableLiveness.four votes duty compress asked reader (tag 90) purchase trace 3 frozen ∧
    OrderPaid sealing AccountableLiveness.four votes duty compress asked reader (tag 90) purchase trace ∧
    frozen.earned = [(tag 80, 3)] ∧ bearerCirculating 0#400 issued.accounts 7#64 = 5 ∧
    ∃ y, FrozenSubAssetUnwind compress asked reader config (tag 90) 4 ⟨frozen.m.p.v, [], []⟩ [(purchase.payer, 10)] y ∧
      y.burnt = [(7#64, slot 1#400, 5)] ∧ out y.v.escaped (slot 0#400) = 10 ∧ Covers config 0#400 venue terms y := by
  have covered : Covers config 0#400 venue terms ⟨frozen.m.p.v, [], []⟩ :=
    ⟨by kernel_decide, by intro e he; cases he⟩
  have cap := financial_solvency_and_nongriefdom_capstone (T := terms) (k := 0#400) (w := venue)
    sound (fun _ h => by cases h) history rfl rfl issuance (by decide) ports beneath List.mem_cons_self (by decide)
    rights ⟨shut, rated⟩ covered .here
  obtain ⟨_, debt, payout, checked⟩ := cap
  have circ := (debt 7#64 List.mem_cons_self).2
  have chk : RedemptionChecks compress (tag 90) reader (nar pool.vk) (nar venue.vk) (nar 1#400)
      (nar 0#400) purchase.payer (nar pool.commitment) (nar venue.commitment) (tag 91) (tag 92) 7#64 5 10 :=
    .native rfl rfl
  obtain ⟨_, y, paid, burnt, _, debit, left⟩ := payout (kp := 1#400) (wp := pool)
    (List.mem_cons_of_mem _ List.mem_cons_self) (now := 4) chk
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨history, rfl, beneath, issuance, checked, ?_, rfl, circ, y, paid, burnt, debit, left⟩
  exact checked.2.2.elim And.right (fun h => absurd h.1 (by decide))

#assert_std_axioms issuance sound checkLevels tower firstDigit sparse root ledger root_asked path_ne_zero shut rated tooth_votes_bind_message history beneath ports rights tooth_capstone_pays
end Example

end Live

#assert_std_axioms burntOf_same burntOf_other redeemed_same redeemed_other tooth_a_redemption_is_one takes_loosen moves_loosen reached_loosen unwind_moves charged_nil Charged.cons reached_charged under_beneath tag_vk
  owing_lamports rights_of_vk rights_le beneath_opens beneath_has charged_sum owing_stays beneath_solvent kept_at_freeze Kept.step Beneath.move Unwinds.kept counted_le_circulating circulating_nonneg get_of_mem_slots
  rights_within frozen_subasset_unwind_preserves_vault_solvency stand_unmoved keyless_is_quiet sum_drop Venue.home_ Venue.room Covers.step Unwinds.covers port_owing le_sum_map every_right_is_paid notes_at_freeze noteAsset_inj
  right_spent_of_act right_note_fits every_right_note_is_paid ladder_rates_covered market_rates_covered settled_ledgers_owe_no_rights tooth_without_a_sole_issuer tooth_without_the_venues_debit two_in_one_hole tooth_two_kinds_have_one_id
  ladder_check_sound LadderCheck.ordered RedemptionChecks.accepted tooth_ladder_empty_cost_refused ladder_book_checks ladder_key_pays dealer_check_sound dealer_book_checks dealer_key_accepts tooth_dealer_wrong_key tooth_dealer_tampered_fee band_key_accepts a_venue_key_there_is a_ledger_there_is filled_of_checks tooth_checked_order_needs_fee filled_life orders_take_the_subsidy_less_the_fees tooth_small_orders_pay_no_fee live_fees_stay
  PrepaidRun.audits TradingBook.Checked.covered resolved_principal PrepaidRun.since Prepaid.recorded_step PrepaidRun.recorded fee_in_purse settled_slice PrepaidRun.paid PrepaidRun.fresh PrepaidRun.return_order tooth_prepaid_fee_immutable tooth_prepaid_return
  financial_bounds no_free_option_and_prepaid_order_nongriefdom financial_solvency_and_nongriefdom_capstone

end PanZk.Zkvm.FinancialNonGriefdom
