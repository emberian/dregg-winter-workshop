-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredClosingBound
import PanZk.Zkvm.SolanaSquaredBook.Reserve
import PanZk.Zkvm.SolanaSquaredBook.WindOut
import PanZk.Zkvm.SolanaSquaredBook.Pays

/-!
# Universal frozen-vault escape for programs, venues, and LP-tracked pools

Every program or venue settled under `Closing.boundKey` (`head = [23, asset, 0, 0]`,
closing lane 18, theorem `bound_leg`) proves legs that bind `(before, after, terms, d0, d1, tx,
nonce, slot, account, inst)`. When a seven-instruction vault freezes at `vault.state_root`,
`escape_item.so` tracks a single linear chain of verified bound legs per frozen program account
in an on-chain `ProgramState` PDA (`SSQEPRG0`):

* `boundLegTag_disjoint_from_settle`: word 20 of `BoundLegStatement` is fixed to
  `word "SSQBLG01"`, which is provably rejected by `SolanaLift.Vault.Clean.settle` checks
  312–313 (`exits_count ≤ 2048` and zero high 32 bits). A bound-leg receipt can never settle
  a live batch, and a settlement receipt can never forge a frozen program leg.
* `txOf_direct_inj`, `direct_sol_recipient_bound`, `direct_tok_recipient_bound`,
  `direct_recipient_bound`: Mode 0 (`DirectExit`) commits to `(salt, exits, [k])`, binding
  recipient, SOL payout, token payout, mint, and decimals (`< 256`) without collision.
* `BoundTx` inside `ProgramStep`: every accepted leg carries a transaction binding — Mode 0
  (`direct`), Mode 1 bare Solana key (`ledgerSolana`), Mode 1 Ed25519 key (`ledgerSigner`), or
  Mode 1/2 web-wallet one-time key (`ledgerOneTime` via `consentFor`). A Mode 0 leg can never
  be redirected to a different recipient (`tooth_wrong_recipient_refused`).
* `ProgramChain` and `ProgTrack`: linear chain of positive-drain (`0 < paySol + payTok`) bound
  legs starting from the frozen record `(cm₀, nonce₀)` of `k`, bounded by `(lam₀, tok₀)`,
  tracked inside `MultiVault7.prog`. `programLeg_no_fork` proves that once nonce `n` executes
  on `k`, no second leg at nonce `n` (for any commitment or recipient) can ever execute.
* `MultiMoves7`, `frozen_vault_covers_every_item_asset`, `multi_whoever_was_not_paid_can_be`:
  per-asset conservation and reserve coverage across `native` and bridged L1 assets
  (`fromL1 a = true`). Note: `MultiMoves7.escape` models generic room- and id-checked payouts
  for conservation alone, while `MultiMoves7.programLeg` requires a `ProgramStep` verified
  under the fixed pinned verifier `Says` and `BoundTx`.
* `PreservesOthers` and `residual_holder_can_still_leave`: after ANY sequence of prior frozen
  exits `us` reflected in `v.prog k = some tr` and `v.paid` (including nonzero prior payouts;
  see non-vacuity witness `worked_residual_after_nonzero_prior_exit`), every still-unpaid holder
  `u ∉ us` can execute `MultiMoves7.programLeg` from `(tr.cm, tr.nonce)` to an explicit next
  vault `v'` that records the exact SOL and/or bridged token payout(s) to `leg.to`.
* Generic entitlement models (`MapProgram` for key-value programs of that shape; `CpmmLp` for
  constant-product pools with recorded LP shares and floor-division pro-rata burns):
  `cpmm_floor_monotone`, `cpmm_last_lp_takes_all`, `map_preserves_others`,
  `cpmm_preserves_others`, and worked examples with zero `sorry`.
-/

namespace PanZk.Zkvm.FrozenProgram

open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Closing

set_option autoImplicit false

/-! ## Cross-protocol domain separation for `BoundLegStatement` -/

/-- Fixed word 20 (`aData + 296`) of `BoundLegStatement`: ASCII `"SSQBLG01"` little-endian. -/
def boundLegTag : Word := 0x3130474c42515353#64

/-- Maximum `exits_count` accepted by `SolanaLift.Vault.Clean.settle` (check 313). -/
def settleMaxExits : Nat := 2048

/-- `boundLegTag` violates both check 312 (high 32 bits zero) and check 313 (`low32 ≤ 2048`)
of `SolanaLift.Vault.Clean.settle`. -/
theorem boundLegTag_disjoint_from_settle :
    boundLegTag >>> 32 ≠ 0#64 ∧ settleMaxExits < (boundLegTag &&& 0xffffffff#64).toNat := by
  decide

#tooth tooth_bound_leg_tag_rejected_by_settle :
    ∀ w : Word, w = boundLegTag → ¬ (w >>> 32 = 0#64 ∧ (w &&& 0xffffffff#64).toNat ≤ settleMaxExits) := by
  intro w hw ⟨hhi, _⟩
  subst hw
  exact boundLegTag_disjoint_from_settle.1 hhi

/-! ## Bound payout transactions -/

/-- The transaction digest for salt `salt`, L1 exits `exits`, and participating accounts `keys`
(`step::tx_of`). -/
def txOf (H : Comp) (salt : Dg) (exits : List Crossing) (keys : List Dg) : Dg :=
  chainFrom H (H Dg.zero (H salt (owed H exits))) keys

/-- A native lamport exit crossing (`kValue = 0`). -/
def solCrossing (to : Dg) (n : Nat) : Crossing :=
  ⟨to, w64 n, kValue, Dg.zero⟩

/-- A bridged SPL token exit crossing (`kToken = 5`, decimals in byte 1, `data = mint`). -/
def tokCrossing (to mint : Dg) (decimals : Word) (n : Nat) : Crossing :=
  ⟨to, w64 n, kToken ||| (decimals <<< 8), mint⟩

/-- Canonical list of L1 exit crossings for a frozen program leg paying `paySol` lamports
and `payTok` bridged tokens of `(mint, decimals)` to `to`. -/
def exitList (to mint : Dg) (decimals : Word) (paySol payTok : Nat) : List Crossing :=
  (if 0 < paySol then [solCrossing to paySol] else []) ++
  (if 0 < payTok then [tokCrossing to mint decimals payTok] else [])

/-- All hash queries required to compute `txOf H salt exits keys`. -/
def TxOfIn (H : Comp) (Q : Asked) (salt : Dg) (exits : List Crossing) (keys : List Dg) : Prop :=
  OwedIn H Q exits ∧ Q salt (owed H exits) ∧ Q Dg.zero (H salt (owed H exits)) ∧
    ChainIn H Q (H Dg.zero (H salt (owed H exits))) keys

/-- Producer for `TxOfIn` on an empty exit list (Mode 1/2 `LedgerHolder` / `LedgerOneTime`). -/
theorem txOfIn_nil {H : Comp} {Q : Asked} {salt k : Dg}
    (hs : Q salt Dg.zero) (hz : Q Dg.zero (H salt Dg.zero))
    (hk : Q (H Dg.zero (H salt Dg.zero)) k) :
    TxOfIn H Q salt [] [k] :=
  ⟨trivial, hs, hz, hk, trivial⟩

/-- Two single-account `DirectExit` transactions with the same `txOf` digest must have the
exact same salt, exits, and account address, unless `H` collides on `Q`. -/
theorem txOf_direct_inj {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {salt salt' k k' : Dg} {exits exits' : List Crossing}
    (h1 : TxOfIn H Q salt exits [k]) (h2 : TxOfIn H Q salt' exits' [k'])
    (eq : txOf H salt exits [k] = txOf H salt' exits' [k']) :
    salt = salt' ∧ exits = exits' ∧ k = k' := by
  obtain ⟨ho1, hs1, hz1, hc1⟩ := h1
  obtain ⟨ho2, hs2, hz2, hc2⟩ := h2
  obtain ⟨hmid, hk⟩ := Book.chainFrom_inj nb (by rfl) hc1 hc2 eq
  simp only [List.cons.injEq, and_true] at hk
  obtain ⟨_, hsd⟩ := block_inj nb hz1 hz2 hmid
  obtain ⟨hsalt, howed⟩ := block_inj nb hs1 hs2 hsd
  exact ⟨hsalt, owed_inj nb ho1 ho2 howed, hk⟩

/-- Two single-account `DirectExit` transactions paying lamports cannot redirect recipient
or amount, unless `H` collides on `Q`. -/
theorem direct_sol_recipient_bound {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {salt salt' k k' to to' mint mint' : Dg} {dec dec' : Word} {s s' : Nat}
    (hs : 0 < s) (hs' : 0 < s') (hl : s < lim) (hl' : s' < lim)
    (h1 : TxOfIn H Q salt (exitList to mint dec s 0) [k])
    (h2 : TxOfIn H Q salt' (exitList to' mint' dec' s' 0) [k'])
    (eq : txOf H salt (exitList to mint dec s 0) [k] = txOf H salt' (exitList to' mint' dec' s' 0) [k']) :
    to = to' ∧ s = s' ∧ k = k' := by
  obtain ⟨_, hex, hk⟩ := txOf_direct_inj nb h1 h2 eq
  simp only [exitList, hs, hs', ↓reduceIte, Nat.lt_irrefl, List.append_nil, List.cons.injEq, and_true] at hex
  simp only [solCrossing, Crossing.mk.injEq] at hex
  have hnat : (w64 s).toNat = (w64 s').toNat := congrArg BitVec.toNat hex.2.1
  rw [lim_word hl, lim_word hl'] at hnat
  exact ⟨hex.1, hnat, hk⟩

private theorem five_hi_bit : ∀ i : Nat, (h : i < 8) → (5#64 : Word)[i + 8]'(by omega) = false := by
  decide

private theorem shift8_or5_inj {x y : Word} (hx : x.toNat < 256) (hy : y.toNat < 256)
    (h : (5#64 : Word) ||| (x <<< 8) = (5#64 : Word) ||| (y <<< 8)) : x = y := by
  have hbit : ∀ i : Nat, (hi : i < 64) → x[i] = y[i] := by
    intro i hi
    by_cases h8 : i < 8
    · have hi' : i + 8 < 64 := by omega
      have heq := congrArg (fun w : Word => w[i + 8]'hi') h
      simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft] at heq
      have h5 : (5#64 : Word)[i + 8]'hi' = false := five_hi_bit i h8
      have hge : ¬ (i + 8 < 8) := by omega
      simp only [h5, Bool.false_or, hge, decide_false, Nat.add_sub_cancel] at heq
      exact heq
    · have hget (z : Word) (hz : z.toNat < 256) : z[i]'hi = false := by
        rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 256 ≤ 2 ^ i := by
          have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [Nat.div_eq_of_lt (by omega)]
        rfl
      rw [hget x hx, hget y hy]
  exact BitVec.eq_of_getElem_eq hbit

/-- Two single-account `DirectExit` transactions paying a bridged token cannot redirect
recipient, mint, decimals (`< 256`), or amount, unless `H` collides on `Q`. -/
theorem direct_tok_recipient_bound {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {salt salt' k k' to to' mint mint' : Dg} {dec dec' : Word} {t t' : Nat}
    (ht : 0 < t) (ht' : 0 < t') (hl : t < lim) (hl' : t' < lim)
    (hdec : dec.toNat < 256) (hdec' : dec'.toNat < 256)
    (h1 : TxOfIn H Q salt (exitList to mint dec 0 t) [k])
    (h2 : TxOfIn H Q salt' (exitList to' mint' dec' 0 t') [k'])
    (eq : txOf H salt (exitList to mint dec 0 t) [k] = txOf H salt' (exitList to' mint' dec' 0 t') [k']) :
    to = to' ∧ mint = mint' ∧ dec = dec' ∧ t = t' ∧ k = k' := by
  obtain ⟨_, hex, hk⟩ := txOf_direct_inj nb h1 h2 eq
  simp only [exitList, ht, ht', ↓reduceIte, Nat.lt_irrefl, List.nil_append, List.cons.injEq, and_true] at hex
  simp only [tokCrossing, Crossing.mk.injEq] at hex
  have hnat : (w64 t).toNat = (w64 t').toNat := congrArg BitVec.toNat hex.2.1
  rw [lim_word hl, lim_word hl'] at hnat
  have hdeq : dec = dec' := shift8_or5_inj hdec hdec' hex.2.2.1
  exact ⟨hex.1, hex.2.2.2, hdeq, hnat, hk⟩

private theorem exitList_head_to {to mint : Dg} {dec : Word} {s t : Nat} (hpos : 0 < s + t) :
    ∃ x xs, exitList to mint dec s t = x :: xs ∧ x.to = to := by
  by_cases hs : 0 < s
  · refine ⟨solCrossing to s, if 0 < t then [tokCrossing to mint dec t] else [], ?_, rfl⟩
    simp [exitList, hs]
  · have ht : 0 < t := by omega
    refine ⟨tokCrossing to mint dec t, [], ?_, rfl⟩
    simp [exitList, hs, ht]

/-- **General Mode 0 recipient binding**: for ANY positive-drain `DirectExit` transaction
(SOL-only, token-only, or both), the `txOf` digest uniquely determines the recipient `to`
and account `k`, unless `H` collides on `Q`. -/
theorem direct_recipient_bound {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {salt salt' k k' to to' mint mint' : Dg} {dec dec' : Word} {s t s' t' : Nat}
    (hpos : 0 < s + t) (hpos' : 0 < s' + t')
    (h1 : TxOfIn H Q salt (exitList to mint dec s t) [k])
    (h2 : TxOfIn H Q salt' (exitList to' mint' dec' s' t') [k'])
    (eq : txOf H salt (exitList to mint dec s t) [k] =
          txOf H salt' (exitList to' mint' dec' s' t') [k']) :
    to = to' ∧ k = k' := by
  obtain ⟨_, hex, hk⟩ := txOf_direct_inj nb h1 h2 eq
  obtain ⟨x, xs, hx, hto⟩ := exitList_head_to (to := to) (mint := mint) (dec := dec) hpos
  obtain ⟨x', xs', hx', hto'⟩ := exitList_head_to (to := to') (mint := mint') (dec := dec') hpos'
  rw [hx, hx'] at hex
  have hxEq : x = x' := (List.cons.inj hex).1
  exact ⟨hto.symm.trans ((congrArg Crossing.to hxEq).trans hto'), hk⟩

/-- The payout transaction bindings accepted by `OP_PROGRAM_LEG`:
* `direct` (Mode 0): binds an L1 exit list directly to Solana `to` (SOL, bridged SPL, or both).
* `ledgerSolana` (Mode 1): binds an L2 transfer to a frozen bare Solana account `h` that signs.
* `ledgerSigner` (Mode 1): binds an L2 transfer to a frozen Ed25519 ledger account `h` whose key signs.
* `ledgerOneTime` (Mode 2): binds an L2 transfer to a frozen web-wallet one-time-key account `h`
  that consents to `(vault, h, to)` via `consentFor` (`WindOut`). -/
inductive BoundTx {M : Type} (H : Comp) (Q : Asked) (N : Native M) (vault : Dg)
    (signed : Dg → Prop) (root k : Dg) (mint : Dg) (decimals : Word)
    (to : Dg) (paySol payTok : Nat) : Dg → Prop where
  | direct (salt : Dg) :
      BoundTx H Q N vault signed root k mint decimals to paySol payTok
        (txOf H salt (exitList to mint decimals paySol payTok) [k])
  | ledgerSolana (salt h x : Dg) (l : Word)
      (opens : Opens H Q root (slotOf h) [h, x, ⟨1#64, l, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero])
      (sig : signed h) :
      BoundTx H Q N vault signed root k mint decimals to paySol payTok (txOf H salt [] [k, h])
  | ledgerSigner (salt h pk m fl cm pt : Dg)
      (opens : Opens H Q root (slotOf h) [h, N.vk (.signer (wide pk)), m, fl, cm, pt])
      (keyed : Keyed m) (sig : signed pk) :
      BoundTx H Q N vault signed root k mint decimals to paySol payTok (txOf H salt [] [k, h])
  | ledgerOneTime (salt h hvk m fl cm pt : Dg) (j : Nat) (s : Sig) (path : List Dg)
      (opens : Opens H Q root (slotOf h) [h, hvk, m, fl, cm, pt])
      (keyed : Keyed m)
      (consent : SigOk H Q hvk j (consentFor H vault h to) s path) :
      BoundTx H Q N vault signed root k mint decimals to paySol payTok (txOf H salt [] [k, h])

/-! ## Verified frozen program leg chains -/

/-- One executed leg out of a frozen `boundKey` program account. -/
structure ProgramLeg where
  before : Dg
  after : Dg
  tx : Dg
  to : Dg
  nonce : Word
  slot : Word
  paySol : Nat
  payTok : Nat
  deriving DecidableEq

/-- A single verified `boundKey` program step: positive drain (`0 < paySol + payTok`), bounded
amounts, zero token payout when `asset = 0`, explicit `BoundTx` binding `step.to`, `step.paySol`,
`step.payTok`, `mint`, `dec` to `step.tx`, and a verified statement under the fixed pinned
verifier `Says` matching `Gains` and `Where` from `SolanaSquaredClosingBound`. -/
structure ProgramStep {M : Type} (H : Comp) (Q : Asked) (N : Native M)
    (Says : Dg → (Nat → Word) → Prop) (signed : Dg → Prop)
    (vault root k terms mint : Dg) (dec : Word) (l : List Dg) (asset : Word)
    (step : ProgramLeg) : Prop where
  progress : 0 < step.paySol + step.payTok
  solLt : step.paySol < lim
  tokLt : step.payTok < lim
  noTokIfNative : asset = 0#64 → step.payTok = 0
  boundTx : BoundTx H Q N vault signed root k mint dec step.to step.paySol step.payTok step.tx
  proved : ∃ name ∈ l, ∃ (S : Nat → Word) (d1' : Word), Says name S ∧
    Gains S step.before step.after terms (0#64 - w64 step.paySol) d1' ∧
    (asset ≠ 0#64 → d1' = 0#64 - w64 step.payTok) ∧
    Where S step.tx k vault step.nonce step.slot

/-- **Connection to `Closing.bound_leg`**: any leg accepted by `provenBackend` under `boundKey`
with non-positive gains `(-paySol, -payTok)`, positive drain, and a valid `BoundTx` yields a
`ProgramStep` (or hits one of the negligible hash targets). -/
theorem programStep_of_bound_leg {M : Type} {H : Comp} {Q : Asked} {N : Native M}
    (nb : ¬ Book.Broken H Q)
    {Says : Dg → (Nat → Word) → Prop} {signed : Dg → Prop}
    {vault root k terms mint : Dg} {dec : Word} {l : List Dg} {asset : Word}
    {step : ProgramLeg}
    (hl : ChainIn H Q Dg.zero l)
    (hk : ChainIn H Q (boundHead asset) (provenBlocks (chain H l) terms))
    (prog : 0 < step.paySol + step.payTok)
    (solLt : step.paySol < lim) (tokLt : step.payTok < lim)
    (noTok : asset = 0#64 → step.payTok = 0)
    (btx : BoundTx H Q N vault signed root k mint dec step.to step.paySol step.payTok step.tx)
    (hleg : (provenBackend H Q Says vault).leg
      (wide (boundKey H (chain H l) terms asset))
      (legSt step.tx k step.after (0#64 - w64 step.paySol) asset (0#64 - w64 step.payTok)
        step.before step.nonce step.slot) () = true) :
    (∃ x y, Q x y ∧ (H x y = provenTail ∨ H x y = boundHead asset ∨ (∃ j, H x y = genOf j) ∨ H x y = rightsKeyOf ∨ ∃ home kind, H x y = rightVk rightsPerm home kind)) ∨
      ProgramStep H Q N Says signed vault root k terms mint dec l asset step := by
  rcases bound_leg nb hl hk hleg with hit | ⟨name, hmem, S, d1', hSays, hGains, hDeltas, hWhere⟩
  · exact .inl hit
  · refine .inr ⟨prog, solLt, tokLt, noTok, btx, name, hmem, S, d1', hSays, hGains, ?_, hWhere⟩
    intro ha
    simp only [deltasOf, ite_eq_right ha, List.cons.injEq, and_true] at hDeltas
    cases hDeltas.2; rfl

/-- Negative regression: a Mode 0 `DirectExit` proof for recipient `to₁` can never be redirected
to a different recipient `to₂ ≠ to₁` under the same `tx`, unless `H` collides on `Q`. -/
#tooth tooth_wrong_recipient_refused :
    ∀ {H : Comp} {Q : Asked} (_ : ¬ Book.Broken H Q)
      {salt salt' k mint : Dg} {dec : Word} {step step' : ProgramLeg},
      0 < step.paySol + step.payTok →
      0 < step'.paySol + step'.payTok →
      step.tx = txOf H salt (exitList step.to mint dec step.paySol step.payTok) [k] →
      step'.tx = txOf H salt' (exitList step'.to mint dec step'.paySol step'.payTok) [k] →
      TxOfIn H Q salt (exitList step.to mint dec step.paySol step.payTok) [k] →
      TxOfIn H Q salt' (exitList step'.to mint dec step'.paySol step'.payTok) [k] →
      step.to ≠ step'.to →
      step.tx ≠ step'.tx := by
  intro H Q nb salt salt' k mint dec step step' hp1 hp2 htx1 htx2 hin1 hin2 hne heq
  rw [htx1, htx2] at heq
  exact hne (direct_recipient_bound nb hp1 hp2 hin1 hin2 heq).1

/-- Linear chain of verified frozen program legs starting from `(cm₀, nonce₀)` of account `k`,
bounded by its frozen `(lam₀, tok₀)` port balances. Stored newest-first (`step :: legs`). -/
inductive ProgramChain {M : Type} (H : Comp) (Q : Asked) (N : Native M)
    (Says : Dg → (Nat → Word) → Prop) (signed : Dg → Prop)
    (vault root k terms mint : Dg) (dec : Word) (l : List Dg) (asset : Word)
    (cm₀ : Dg) (nonce₀ : Word) (lam₀ tok₀ : Nat) :
    Dg → Word → Nat → Nat → List ProgramLeg → Prop where
  | nil : ProgramChain H Q N Says signed vault root k terms mint dec l asset cm₀ nonce₀ lam₀ tok₀
      cm₀ nonce₀ 0 0 []
  | cons {cm : Dg} {nonce : Word} {ps pt : Nat} {legs : List ProgramLeg}
      (prev : ProgramChain H Q N Says signed vault root k terms mint dec l asset cm₀ nonce₀ lam₀ tok₀
        cm nonce ps pt legs)
      (step : ProgramLeg)
      (from_ : step.before = cm)
      (atNonce : step.nonce = nonce)
      (ok : ProgramStep H Q N Says signed vault root k terms mint dec l asset step)
      (fitSol : ps + step.paySol ≤ lam₀)
      (fitTok : pt + step.payTok ≤ tok₀) :
      ProgramChain H Q N Says signed vault root k terms mint dec l asset cm₀ nonce₀ lam₀ tok₀
        step.after (nonce + 1#64) (ps + step.paySol) (pt + step.payTok) (step :: legs)

section ChainProperties
variable {M : Type} {H : Comp} {Q : Asked} {N : Native M}
  {Says : Dg → (Nat → Word) → Prop} {signed : Dg → Prop}
  {vault root k terms mint cm₀ cm : Dg} {dec : Word}
  {l : List Dg} {asset nonce₀ nonce : Word} {lam₀ tok₀ ps pt : Nat} {legs : List ProgramLeg}

theorem ProgramChain.bounded
    (h : ProgramChain H Q N Says signed vault root k terms mint dec l asset cm₀ nonce₀ lam₀ tok₀ cm nonce ps pt legs) :
    ps ≤ lam₀ ∧ pt ≤ tok₀ := by
  cases h with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons _ _ _ _ _ fs ft => exact ⟨fs, ft⟩

theorem ProgramChain.sums
    (h : ProgramChain H Q N Says signed vault root k terms mint dec l asset cm₀ nonce₀ lam₀ tok₀ cm nonce ps pt legs) :
    (legs.map (·.paySol)).sum = ps ∧ (legs.map (·.payTok)).sum = pt := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ _ _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

theorem ProgramChain.nonce_eq
    (h : ProgramChain H Q N Says signed vault root k terms mint dec l asset cm₀ nonce₀ lam₀ tok₀ cm nonce ps pt legs) :
    nonce = nonce₀ + w64 legs.length := by
  induction h with
  | nil => simp [w64]
  | cons _ _ _ _ _ _ _ ih =>
    simp only [List.length_cons, ih, w64]
    bv_omega

theorem ProgramChain.leg_nonces_lt
    (h : ProgramChain H Q N Says signed vault root k terms mint dec l asset cm₀ nonce₀ lam₀ tok₀ cm nonce ps pt legs) :
    ∀ g ∈ legs, ∃ i < legs.length, g.nonce = nonce₀ + w64 i := by
  induction h with
  | nil => intro g hg; cases hg
  | cons prev step _ atN _ _ _ ih =>
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · refine ⟨_, Nat.lt_succ_self _, atN.trans prev.nonce_eq⟩
    · obtain ⟨i, hi, heq⟩ := ih g hg
      exact ⟨i, Nat.lt_succ_of_lt hi, heq⟩

private theorem w64_add_inj {base : Word} {i j : Nat}
    (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (eq : base + w64 i = base + w64 j) : i = j := by
  have h1 : w64 i = w64 j := by bv_omega
  have h2 := congrArg BitVec.toNat h1
  simp only [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  exact h2

/-- The next nonce is fresh as long as the chain has fewer than `2^64` legs. -/
theorem ProgramChain.nonce_fresh
    (h : ProgramChain H Q N Says signed vault root k terms mint dec l asset cm₀ nonce₀ lam₀ tok₀ cm nonce ps pt legs)
    (hlen : legs.length < 2 ^ 64) :
    nonce ∉ legs.map (·.nonce) := by
  intro hmem
  obtain ⟨g, hg, hgn⟩ := List.mem_map.1 hmem
  obtain ⟨i, hi, heq⟩ := h.leg_nonces_lt g hg
  have eq' : nonce₀ + w64 i = nonce₀ + w64 legs.length := heq.symm.trans (hgn.trans h.nonce_eq)
  have := w64_add_inj (Nat.lt_trans hi hlen) hlen eq'
  omega

/-- All leg nonces in a `ProgramChain` of `< 2^64` steps are pairwise distinct (no fork, no replay). -/
theorem ProgramChain.nonces_nodup
    (h : ProgramChain H Q N Says signed vault root k terms mint dec l asset cm₀ nonce₀ lam₀ tok₀ cm nonce ps pt legs)
    (hlen : legs.length < 2 ^ 64) :
    (legs.map (·.nonce)).Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons prev step _ atN _ _ _ ih =>
    simp only [List.length_cons] at hlen
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (by omega)⟩
    rw [atN]
    exact prev.nonce_fresh (by omega)

end ChainProperties

/-- Negative regression: a leg reusing any earlier nonce can never extend a `ProgramChain`. -/
#tooth tooth_program_chain_refuses_repeat_nonce :
    ∀ {M : Type} {H : Comp} {Q : Asked} {N : Native M}
      {Says : Dg → (Nat → Word) → Prop} {signed : Dg → Prop}
      {vault root k terms mint cm₀ cm : Dg} {dec : Word} {l : List Dg}
      {asset nonce₀ nonce : Word} {lam₀ tok₀ ps pt : Nat} {legs : List ProgramLeg} {step : ProgramLeg},
      ProgramChain H Q N Says signed vault root k terms mint dec l asset cm₀ nonce₀ lam₀ tok₀ cm nonce ps pt legs →
      legs.length < 2 ^ 64 →
      step.nonce ∈ legs.map (·.nonce) →
      step.nonce ≠ nonce :=
  fun h hlen hmem heq => h.nonce_fresh hlen (heq ▸ hmem)

/-- Negative regression: a zero-payout no-op leg can never satisfy `ProgramStep` (anti-griefing). -/
#tooth tooth_program_chain_refuses_zero_noop :
    ∀ {M : Type} {H : Comp} {Q : Asked} {N : Native M}
      {Says : Dg → (Nat → Word) → Prop} {signed : Dg → Prop}
      {vault root k terms mint : Dg} {dec : Word} {l : List Dg} {asset : Word} {step : ProgramLeg},
      step.paySol = 0 → step.payTok = 0 →
      ¬ ProgramStep H Q N Says signed vault root k terms mint dec l asset step :=
  fun hs ht hok => by have := hok.progress; omega

/-- Negative regression: a leg whose payout exceeds remaining SOL or token balance cannot extend `ProgramChain`. -/
#tooth tooth_program_chain_refuses_overdraw :
    ∀ {M : Type} {H : Comp} {Q : Asked} {N : Native M}
      {Says : Dg → (Nat → Word) → Prop} {signed : Dg → Prop}
      {vault root k terms mint cm₀ : Dg} {dec : Word} {l : List Dg}
      {asset nonce₀ nonce : Word} {lam₀ tok₀ ps pt : Nat} {legs : List ProgramLeg} {step : ProgramLeg},
      lam₀ < ps + step.paySol ∨ tok₀ < pt + step.payTok →
      ¬ ProgramChain H Q N Says signed vault root k terms mint dec l asset cm₀ nonce₀ lam₀ tok₀
          step.after (nonce + 1#64) (ps + step.paySol) (pt + step.payTok) (step :: legs) :=
  fun hover hchain => by have ⟨hs, ht⟩ := hchain.bounded; omega

/-! ## Multi-asset frozen vault conservation, single-chain `SSQEPRG0` tracking, and liveness -/

/-- Amount of asset `a` held by account `acc` as a natural number. -/
def heldAsset (a : Asset) (acc : Account) : Nat := (net acc.holds a).toNat

theorem heldAsset_native (acc : Account) : heldAsset native acc = lam acc := rfl

/-- For `native` or any bridged L1 asset (`fromL1 a = true`), every account in a well-formed
ledger holds a non-negative balance of `a`, matching `Account.holds`. -/
theorem heldAsset_int {H : Comp} {Q : Asked} {s : L2State}
    (g : Good s) (w : StateIn H Q s) {a : Asset} (ha : a = native ∨ fromL1 a = true)
    {e : Key × Account} (he : e ∈ s.accounts) :
    (heldAsset a e.2 : Int) = net e.2.holds a := by
  rcases ha with rfl | hl1
  · exact lam_int (g.ledger.accounts e he)
  · apply Int.toNat_of_nonneg
    have ne : native ≠ a := (ne_native_of_fromL1 hl1).symm
    have good := g.ledger.accounts e he
    have mint := w.mints e he
    generalize e.2 = v at good mint
    cases good with
    | svm l x => simp [Account.holds, net, ne]
    | token l b n x => simp only [Account.holds, net, ite_eq_right ne]; split <;> omega
    | mint l b n x =>
      have own : b ≠ a := fun q => by
        have := (mint l b n x rfl).1.2
        rw [q, hl1] at this; cases this
      simp [Account.holds, net, ne, own]
    | vk v h => exact net_nonneg_of_solvent (solvent_of_good h.port)

/-- One multi-asset payout from a frozen seven-instruction vault (`EscapeStatementV3`). -/
structure MultiPaid (ItemId : Type) where
  id : ItemId
  place : Nat
  asset : Asset
  to : Dg
  n : Nat

def placesOfAsset {ItemId : Type} (a : Asset) (l : List (MultiPaid ItemId)) : List (Nat × Nat) :=
  (l.filter fun p => p.asset == a).map fun p => (p.place, p.n)

def outAsset {ItemId : Type} (a : Asset) (l : List (MultiPaid ItemId)) (place : Nat) : Nat :=
  out (placesOfAsset a l) place

def paidOutAsset {ItemId : Type} (a : Asset) (l : List (MultiPaid ItemId)) : Nat :=
  ((l.filter fun p => p.asset == a).map (·.n)).sum

def outOfAsset {ItemId : Type} (a : Asset) : Ledger → List (MultiPaid ItemId) → Nat
  | [], _ => 0
  | e :: l, ps => outAsset a ps (slot e.1) + outOfAsset a l ps

def staysAsset {ItemId : Type} (a : Asset) : Ledger → List (MultiPaid ItemId) → Nat
  | [], _ => 0
  | e :: l, ps => (heldAsset a e.2 - outAsset a ps (slot e.1)) + staysAsset a l ps

theorem outAsset_nil {ItemId : Type} (a : Asset) (place : Nat) :
    outAsset (ItemId := ItemId) a [] place = 0 := rfl

theorem outAsset_cons_same {ItemId : Type} {a : Asset} {p : MultiPaid ItemId} {l : List (MultiPaid ItemId)}
    (ha : p.asset = a) (place : Nat) :
    outAsset a (p :: l) place = (if p.place = place then p.n else 0) + outAsset a l place := by
  simp only [outAsset, placesOfAsset, List.filter_cons, ha, beq_self_eq_true, ↓reduceIte,
    List.map_cons, out]

theorem outAsset_cons_other {ItemId : Type} {a : Asset} {p : MultiPaid ItemId} {l : List (MultiPaid ItemId)}
    (ha : p.asset ≠ a) (place : Nat) :
    outAsset a (p :: l) place = outAsset a l place := by
  have hb : (p.asset == a) = false := beq_eq_false_iff_ne.2 ha
  simp only [outAsset, placesOfAsset, List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte]

theorem paidOutAsset_cons_same {ItemId : Type} {a : Asset} {p : MultiPaid ItemId} {l : List (MultiPaid ItemId)}
    (ha : p.asset = a) :
    paidOutAsset a (p :: l) = p.n + paidOutAsset a l := by
  simp only [paidOutAsset, List.filter_cons, ha, beq_self_eq_true, ↓reduceIte,
    List.map_cons, List.sum_cons]

theorem paidOutAsset_cons_other {ItemId : Type} {a : Asset} {p : MultiPaid ItemId} {l : List (MultiPaid ItemId)}
    (ha : p.asset ≠ a) :
    paidOutAsset a (p :: l) = paidOutAsset a l := by
  have hb : (p.asset == a) = false := beq_eq_false_iff_ne.2 ha
  simp only [paidOutAsset, List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte]

theorem outOfAsset_stays {ItemId : Type} {H : Comp} {Q : Asked} {s : L2State}
    (g : Good s) (w : StateIn H Q s) {a : Asset} (ha : a = native ∨ fromL1 a = true)
    {ps : List (MultiPaid ItemId)} :
    ∀ {l : Ledger}, (∀ e ∈ l, e ∈ s.accounts) →
      (∀ e ∈ l, outAsset a ps (slot e.1) ≤ heldAsset a e.2) →
      ((outOfAsset a l ps + staysAsset a l ps : Nat) : Int) = net (SolanaSquared.held l) a
  | [], _, _ => rfl
  | e :: l, sub, low => by
    have ih := outOfAsset_stays g w ha (fun x hx => sub x (List.mem_cons_of_mem _ hx))
      (fun x hx => low x (List.mem_cons_of_mem _ hx))
    have hl := heldAsset_int g w ha (sub e List.mem_cons_self)
    have he := low e List.mem_cons_self
    show _ = net (e.2.holds ++ SolanaSquared.held l) a
    rw [net_append, ← ih, ← hl]
    simp only [outOfAsset, staysAsset]
    omega

theorem outOfAsset_nil {ItemId : Type} (a : Asset) : ∀ l : Ledger, outOfAsset (ItemId := ItemId) a l [] = 0
  | [] => rfl
  | _ :: l => by simp [outOfAsset, outAsset, placesOfAsset, out, outOfAsset_nil a l]

theorem outOfAsset_cons_other_place {ItemId : Type} {a : Asset} {p : MultiPaid ItemId}
    {ps : List (MultiPaid ItemId)} (ha : p.asset = a) :
    ∀ {l : Ledger}, (∀ e ∈ l, slot e.1 ≠ p.place) → outOfAsset a l (p :: ps) = outOfAsset a l ps
  | [], _ => rfl
  | e :: l, hne => by
    have h1 := (hne e List.mem_cons_self).symm
    simp only [outOfAsset, outAsset_cons_same ha, h1, ite_false, Nat.zero_add,
      outOfAsset_cons_other_place ha fun x hx => hne x (List.mem_cons_of_mem _ hx)]

theorem outOfAsset_cons_same_asset {ItemId : Type} {a : Asset} {e : Key × Account}
    {p : MultiPaid ItemId} {ps : List (MultiPaid ItemId)} (ha : p.asset = a) (hpl : slot e.1 = p.place) :
    ∀ {l : Ledger}, l.Pairwise (fun x y => slot x.1 ≠ slot y.1) → e ∈ l →
      outOfAsset a l (p :: ps) = outOfAsset a l ps + p.n
  | x :: l, hp, hm => by
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 hm with rfl | hm
    · simp only [outOfAsset, outAsset_cons_same ha, hpl, ite_true,
        outOfAsset_cons_other_place ha fun y hy => hpl ▸ (p1 y hy).symm]
      omega
    · have hne : p.place ≠ slot x.1 := hpl ▸ (p1 e hm).symm
      simp only [outOfAsset, outAsset_cons_same ha, hne, ite_false, Nat.zero_add,
        outOfAsset_cons_same_asset ha hpl p2 hm]
      omega

theorem outOfAsset_cons_other_asset {ItemId : Type} {a : Asset}
    {p : MultiPaid ItemId} {ps : List (MultiPaid ItemId)} (ha : p.asset ≠ a) :
    ∀ l : Ledger, outOfAsset a l (p :: ps) = outOfAsset a l ps
  | [] => rfl
  | _ :: l => by simp only [outOfAsset, outAsset_cons_other ha, outOfAsset_cons_other_asset ha l]

theorem paidOutAsset_eq_outOfAsset {ItemId : Type} {s : L2State}
    (slots : s.accounts.Pairwise fun a b => slot a.1 ≠ slot b.1) (a : Asset) :
    ∀ {ps : List (MultiPaid ItemId)},
      (∀ p ∈ ps, ∃ e ∈ s.accounts, slot e.1 = p.place) →
      paidOutAsset a ps = outOfAsset a s.accounts ps
  | [], _ => (outOfAsset_nil a s.accounts).symm
  | p :: ps, hthere => by
    have ih := paidOutAsset_eq_outOfAsset slots a fun q hq => hthere q (List.mem_cons_of_mem _ hq)
    by_cases ha : p.asset = a
    · obtain ⟨e, he, hpl⟩ := hthere p List.mem_cons_self
      rw [paidOutAsset_cons_same ha, outOfAsset_cons_same_asset ha hpl slots he, ih]
      omega
    · rw [paidOutAsset_cons_other ha, outOfAsset_cons_other_asset ha, ih]

/-- On-chain `SSQEPRG0` state tracked per frozen `boundKey` program account: pins the program's
`boundKey` parameters `(terms, shapes, asset)` and bridged token `(mint, dec)` at `programInit`
from `v.root`, and guarantees a single unforkable linear chain `(cm, nonce)` with exact paid
and remaining SOL and bridged token sums. -/
structure ProgTrack where
  terms : Dg
  shapes : List Dg
  mint : Dg
  dec : Word
  cm : Dg
  nonce : Word
  paidSol : Nat
  paidTok : Nat
  remSol : Nat
  remTok : Nat
  asset : Asset
  deriving DecidableEq

/-- Multi-asset seven-instruction vault state (SOL reserve, every bridged SPL reserve, and the
per-program `SSQEPRG0` single-chain tracking map `prog`). -/
structure MultiVault7 (ItemId : Type) where
  deposits : Asset → List (Dg × Nat)
  inbox : Asset → Nat
  exits : Asset → List (Dg × Nat)
  root : Dg
  reserve : Asset → Nat
  frozen : Bool
  reclaimed : Asset → List Nat
  paid : List (MultiPaid ItemId)
  prog : Dg → Option ProgTrack

/-- Room guard enforced by `escape_item.so` (`SSQECNT0` per `(account, asset)`): adding `p.n`
does not exceed what account `e` holds of `p.asset` in the frozen state `s`. -/
def MultiRoom {ItemId : Type} (s : L2State) (l : List (MultiPaid ItemId)) (p : MultiPaid ItemId) : Prop :=
  ∃ e ∈ s.accounts, slot e.1 = p.place ∧ outAsset p.asset l p.place + p.n ≤ heldAsset p.asset e.2

/-- Producer for `MultiRoom` on an unpaid vault (`v.paid = []`). -/
theorem multiRoom_initial {ItemId : Type} {s : L2State} {p : MultiPaid ItemId} {e : Key × Account}
    (he : e ∈ s.accounts) (hpl : slot e.1 = p.place) (hle : p.n ≤ heldAsset p.asset e.2) :
    MultiRoom s [] p :=
  ⟨e, he, hpl, by rw [outAsset_nil, Nat.zero_add]; exact hle⟩

/-- Vault backing at the freeze across every asset `a` (`native` or bridged `fromL1 a = true`).
Taken as a premise here (the lamport half follows from `Under` and the token half from
`Reserve.Batches.moves` / `tokens_covered`). -/
def MultiBacked {ItemId : Type} (v : MultiVault7 ItemId) (s : L2State) : Prop :=
  ∀ a, (a = native ∨ fromL1 a = true) →
    net (SolanaSquared.held s.accounts) a + amt (v.exits a) ≤ amt ((v.deposits a).take (v.inbox a))

/-- Producer for `MultiBacked` on a freshly opened empty vault and empty ledger. -/
theorem multiBacked_empty {ItemId : Type} (root : Dg) {s : L2State} (he : s.accounts = []) :
    MultiBacked (ItemId := ItemId)
      ⟨fun _ => [], fun _ => 0, fun _ => [], root, fun _ => 0, true, fun _ => [], [], fun _ => none⟩ s := by
  intro a _
  rw [he]
  simp [SolanaSquared.held, net, amt]

/-- Payout item(s) emitted by one `OP_PROGRAM_LEG` step (SOL item when `paySol > 0`, bridged SPL
item when `payTok > 0`). -/
def legPaidItems {ItemId : Type} (idSol idTok : ItemId) (k : Dg) (asset : Asset) (step : ProgramLeg) :
    List (MultiPaid ItemId) :=
  (if 0 < step.paySol then [⟨idSol, slotOf k, native, step.to, step.paySol⟩] else []) ++
  (if 0 < step.payTok then [⟨idTok, slotOf k, asset, step.to, step.payTok⟩] else [])

/-- Debit `paySol` from `native` and `payTok` from `asset` (when `asset = native`, `payTok = 0`). -/
def debitSolTok (res : Asset → Nat) (asset : Asset) (paySol payTok : Nat) (b : Asset) : Nat :=
  res b - (if b = native then paySol else 0) - (if b = asset then payTok else 0)

private theorem paidOutAsset_cons_ite {ItemId : Type} (p : MultiPaid ItemId) (l : List (MultiPaid ItemId)) (b : Asset) :
    paidOutAsset b (p :: l) = (if p.asset = b then p.n else 0) + paidOutAsset b l := by
  by_cases h : p.asset = b
  · rw [paidOutAsset_cons_same h, ite_eq_left h]
  · rw [paidOutAsset_cons_other h, ite_eq_right h, Nat.zero_add]

private theorem outAsset_cons_ite {ItemId : Type} (p : MultiPaid ItemId) (l : List (MultiPaid ItemId)) (b : Asset) (place : Nat) :
    outAsset b (p :: l) place = (if p.asset = b then (if p.place = place then p.n else 0) else 0) + outAsset b l place := by
  by_cases h : p.asset = b
  · rw [outAsset_cons_same h, ite_eq_left h]
  · rw [outAsset_cons_other h, ite_eq_right h, Nat.zero_add]

theorem paidOutAsset_legPaidItems {ItemId : Type} {idSol idTok : ItemId} {k : Dg} {asset : Asset}
    {step : ProgramLeg} (hno : asset = native → step.payTok = 0)
    (l : List (MultiPaid ItemId)) (b : Asset) :
    paidOutAsset b (legPaidItems idSol idTok k asset step ++ l) =
      (if b = native then step.paySol else 0) + (if b = asset then step.payTok else 0) + paidOutAsset b l := by
  unfold legPaidItems
  by_cases hs : 0 < step.paySol <;> by_cases ht : 0 < step.payTok
  · simp only [hs, ht, ↓reduceIte, List.cons_append, List.nil_append, paidOutAsset_cons_ite]
    by_cases hbn : b = native <;> by_cases hba : b = asset
    · have htz : step.payTok = 0 := hno (hba.symm.trans hbn)
      subst hbn; subst hba; omega
    · subst hbn; simp [hba, Ne.symm hba]
    · subst hba; simp [hbn, Ne.symm hbn]
    · simp [hbn, hba, Ne.symm hbn, Ne.symm hba]
  · have htz : step.payTok = 0 := by omega
    simp only [hs, ht, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append, paidOutAsset_cons_ite]
    by_cases hbn : b = native <;> simp [hbn, Ne.symm, htz]
  · have hsz : step.paySol = 0 := by omega
    simp only [hs, ht, ↓reduceIte, List.nil_append, List.cons_append, paidOutAsset_cons_ite]
    by_cases hba : b = asset <;> simp [hba, Ne.symm, hsz]
  · have hsz : step.paySol = 0 := by omega
    have htz : step.payTok = 0 := by omega
    simp [hsz, htz]

theorem outAsset_legPaidItems {ItemId : Type} {idSol idTok : ItemId} {k : Dg} {asset : Asset}
    {step : ProgramLeg} (hno : asset = native → step.payTok = 0)
    (l : List (MultiPaid ItemId)) (b : Asset) (place : Nat) :
    outAsset b (legPaidItems idSol idTok k asset step ++ l) place =
      (if slotOf k = place then
        (if b = native then step.paySol else 0) + (if b = asset then step.payTok else 0)
       else 0) + outAsset b l place := by
  unfold legPaidItems
  by_cases hs : 0 < step.paySol <;> by_cases ht : 0 < step.payTok
  · simp only [hs, ht, ↓reduceIte, List.cons_append, List.nil_append, outAsset_cons_ite]
    by_cases hp : slotOf k = place <;> by_cases hbn : b = native <;> by_cases hba : b = asset
    · have htz : step.payTok = 0 := hno (hba.symm.trans hbn)
      subst hp; subst hbn; subst hba; simp [htz]
    · subst hp; subst hbn; simp [hba, Ne.symm hba]
    · subst hp; subst hba; simp [hbn, Ne.symm hbn]
    · subst hp; simp [hbn, hba, Ne.symm hbn, Ne.symm hba]
    · simp [hp]
    · simp [hp]
    · simp [hp]
    · simp [hp]
  · have htz : step.payTok = 0 := by omega
    simp only [hs, ht, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append, outAsset_cons_ite]
    by_cases hp : slotOf k = place <;> by_cases hbn : b = native <;> simp [hp, hbn, Ne.symm, htz]
  · have hsz : step.paySol = 0 := by omega
    simp only [hs, ht, ↓reduceIte, List.nil_append, List.cons_append, outAsset_cons_ite]
    by_cases hp : slotOf k = place <;> by_cases hba : b = asset <;> simp [hp, hba, Ne.symm, hsz]
  · have hsz : step.paySol = 0 := by omega
    have htz : step.payTok = 0 := by omega
    simp [hsz, htz]

/-- Frozen-phase moves on a multi-asset seven-instruction vault:
* `reclaim`: refund an untaken deposit in any asset.
* `escape`: generic conservation-checked payout (requires room and fresh id; does not itself
  model receipt verification, making the conservation theorem stronger). For `boundKey` accounts,
  `boundKey_unread` prevents non-program exits.
* `programInit`: open `k`'s `boundKey` record directly under `v.root` (`Opens`), pinning
  `(terms, shapes, asset, mint, dec, cm₀, m.b, lam₀, tok₀)` once in `v.prog k` (`SSQEPRG0`).
* `programLeg`: execute one verified `ProgramStep` using the pinned `(tr.terms, tr.shapes,
  tr.mint, tr.dec, tr.asset)` from `v.prog k` (under the fixed verifier `Says` and `BoundTx`),
  advancing `(cm, nonce)` atomically (no forks) and recording exact payouts to `step.to`. -/
inductive MultiMoves7 {M ItemId : Type} (H : Comp) (Q : Asked) (N : Native M)
    (Says : Dg → (Nat → Word) → Prop) (signed : Dg → Prop) (vault : Dg) (s : L2State) :
    MultiVault7 ItemId → MultiVault7 ItemId → Prop where
  | reclaim (v : MultiVault7 ItemId) (a : Asset) (i : Nat) (to : Dg) (n : Nat)
      (frozen : v.frozen = true) (untaken : v.inbox a ≤ i)
      (is : (v.deposits a)[i]? = some (to, n)) (fresh : i ∉ v.reclaimed a)
      (rich : n ≤ v.reserve a) :
      MultiMoves7 H Q N Says signed vault s v { v with
        reclaimed := fun b => if b = a then i :: v.reclaimed a else v.reclaimed b,
        reserve := fun b => if b = a then v.reserve a - n else v.reserve b }
  | escape (v : MultiVault7 ItemId) (p : MultiPaid ItemId)
      (frozen : v.frozen = true)
      (fresh : p.id ∉ v.paid.map (·.id))
      (room : MultiRoom s v.paid p)
      (rich : p.n ≤ v.reserve p.asset) :
      MultiMoves7 H Q N Says signed vault s v { v with
        paid := p :: v.paid,
        reserve := fun b => if b = p.asset then v.reserve p.asset - p.n else v.reserve b }
  | programInit (v : MultiVault7 ItemId) (k terms mint m fl cm₀ pt : Dg) (dec : Word)
      (shapes : List Dg) (lam₀ tok₀ : Nat) (asset : Asset) (e : Key × Account)
      (frozen : v.frozen = true)
      (uninit : v.prog k = none)
      (opens : Opens H Q v.root (slotOf k) [k, Closing.boundKey H (chain H shapes) terms asset, m, fl, cm₀, pt])
      (keyed : Keyed m)
      (lamEq : lam₀ = lamportsOf [k, Closing.boundKey H (chain H shapes) terms asset, m, fl, cm₀, pt])
      (noTok : asset = native → tok₀ = 0)
      (here : e ∈ s.accounts) (hplace : slot e.1 = slotOf k)
      (fitSol : lam₀ ≤ heldAsset native e.2)
      (fitTok : tok₀ ≤ heldAsset asset e.2) :
      MultiMoves7 H Q N Says signed vault s v { v with
        prog := fun k' =>
          if k' = k then some ⟨terms, shapes, mint, dec, cm₀, m.b, 0, 0, lam₀, tok₀, asset⟩
          else v.prog k' }
  | programLeg (v : MultiVault7 ItemId) (k : Dg)
      (tr : ProgTrack) (step : ProgramLeg) (idSol idTok : ItemId)
      (frozen : v.frozen = true)
      (tracked : v.prog k = some tr)
      (fromCm : step.before = tr.cm)
      (atNonce : step.nonce = tr.nonce)
      (ok : ProgramStep H Q N Says signed vault v.root k tr.terms tr.mint tr.dec tr.shapes tr.asset step)
      (fitSol : step.paySol ≤ tr.remSol)
      (fitTok : step.payTok ≤ tr.remTok)
      (roomSol : 0 < step.paySol → MultiRoom s v.paid ⟨idSol, slotOf k, native, step.to, step.paySol⟩)
      (roomTok : 0 < step.payTok → MultiRoom s v.paid ⟨idTok, slotOf k, tr.asset, step.to, step.payTok⟩)
      (freshSol : 0 < step.paySol → idSol ∉ v.paid.map (·.id))
      (freshTok : 0 < step.payTok → idTok ∉ v.paid.map (·.id))
      (idsNe : 0 < step.paySol → 0 < step.payTok → idSol ≠ idTok)
      (richSol : step.paySol ≤ v.reserve native)
      (richTok : step.payTok ≤ v.reserve tr.asset) :
      MultiMoves7 H Q N Says signed vault s v { v with
        paid := legPaidItems idSol idTok k tr.asset step ++ v.paid,
        reserve := debitSolTok v.reserve tr.asset step.paySol step.payTok,
        prog := fun k' =>
          if k' = k then
            some { tr with
              cm := step.after,
              nonce := tr.nonce + 1#64,
              paidSol := tr.paidSol + step.paySol,
              paidTok := tr.paidTok + step.payTok,
              remSol := tr.remSol - step.paySol,
              remTok := tr.remTok - step.payTok }
          else v.prog k' }

/-- **Single-chain `no_fork` theorem over `MultiMoves7`**:
if `MultiMoves7.programLeg` advances `k` from `tr` at nonce `tr.nonce` to `v'`, then NO second
`MultiMoves7.programLeg` on `v'` can execute for `k` at `tr.nonce` (for any commitment,
recipient, or payout). -/
theorem programLeg_no_fork {M ItemId : Type} {H : Comp} {Q : Asked} {N : Native M}
    {Says : Dg → (Nat → Word) → Prop} {signed : Dg → Prop} {vault : Dg} {s : L2State}
    {v : MultiVault7 ItemId} {k : Dg} {tr : ProgTrack} {step step' : ProgramLeg}
    {idSol idTok : ItemId}
    (frozen : v.frozen = true) (tracked : v.prog k = some tr)
    (fromCm : step.before = tr.cm) (atNonce : step.nonce = tr.nonce)
    (ok : ProgramStep H Q N Says signed vault v.root k tr.terms tr.mint tr.dec tr.shapes tr.asset step)
    (fitSol : step.paySol ≤ tr.remSol) (fitTok : step.payTok ≤ tr.remTok)
    (roomSol : 0 < step.paySol → MultiRoom s v.paid ⟨idSol, slotOf k, native, step.to, step.paySol⟩)
    (roomTok : 0 < step.payTok → MultiRoom s v.paid ⟨idTok, slotOf k, tr.asset, step.to, step.payTok⟩)
    (freshSol : 0 < step.paySol → idSol ∉ v.paid.map (·.id))
    (freshTok : 0 < step.payTok → idTok ∉ v.paid.map (·.id))
    (idsNe : 0 < step.paySol → 0 < step.payTok → idSol ≠ idTok)
    (richSol : step.paySol ≤ v.reserve native) (richTok : step.payTok ≤ v.reserve tr.asset)
    (hfork : step'.nonce = tr.nonce) :
    let v' : MultiVault7 ItemId := { v with
      paid := legPaidItems idSol idTok k tr.asset step ++ v.paid,
      reserve := debitSolTok v.reserve tr.asset step.paySol step.payTok,
      prog := fun k' =>
        if k' = k then
          some { tr with
            cm := step.after, nonce := tr.nonce + 1#64,
            paidSol := tr.paidSol + step.paySol, paidTok := tr.paidTok + step.payTok,
            remSol := tr.remSol - step.paySol, remTok := tr.remTok - step.payTok }
        else v.prog k' }
    MultiMoves7 H Q N Says signed vault s v v' ∧
    ∀ {tr' : ProgTrack}, v'.prog k = some tr' → step'.nonce ≠ tr'.nonce := by
  refine ⟨.programLeg v k tr step idSol idTok frozen tracked fromCm atNonce ok fitSol fitTok
    roomSol roomTok freshSol freshTok idsNe richSol richTok, ?_⟩
  intro tr' htr' hEq
  simp only [ite_true, Option.some.injEq] at htr'
  subst htr'
  have : tr.nonce = tr.nonce + 1#64 := hfork.symm.trans hEq
  bv_omega

/-- Per-asset conservation invariant maintained across every frozen move. -/
structure MultiKept {ItemId : Type} (s : L2State) (v : MultiVault7 ItemId) : Prop where
  frozen : v.frozen = true
  sum : ∀ a, v.reserve a + amt (v.exits a) +
      Book.gone ((v.deposits a).drop (v.inbox a)) (v.inbox a) (v.reclaimed a) +
      paidOutAsset a v.paid = amt (v.deposits a)
  inbox : ∀ a, v.inbox a ≤ (v.deposits a).length
  low : ∀ a, ∀ e ∈ s.accounts, outAsset a v.paid (slot e.1) ≤ heldAsset a e.2
  there : ∀ p ∈ v.paid, ∃ e ∈ s.accounts, slot e.1 = p.place
  nodup : (v.paid.map (·.id)).Nodup

theorem multiKept_step {M ItemId : Type} {H : Comp} {Q : Asked} {N : Native M}
    {Says : Dg → (Nat → Word) → Prop} {signed : Dg → Prop} {vault : Dg} {s : L2State}
    (slots : s.accounts.Pairwise fun a b => slot a.1 ≠ slot b.1)
    {v v' : MultiVault7 ItemId} (k : MultiKept s v) (m : MultiMoves7 H Q N Says signed vault s v v') :
    MultiKept s v' := by
  cases m with
  | reclaim a i to n frozen untaken is fresh rich =>
    refine ⟨frozen, fun b => ?_, k.inbox, k.low, k.there, k.nodup⟩
    by_cases hba : b = a
    · subst hba
      have hs := k.sum b
      have hg := gone_cons fresh ((v.deposits b).drop (v.inbox b)) (v.inbox b) untaken
        (by rw [List.getElem?_drop, Nat.add_sub_cancel' untaken]; exact is)
      simp only [ite_true] at hs ⊢
      omega
    · simp only [hba, ite_false]
      exact k.sum b
  | escape p frozen fresh room rich =>
    obtain ⟨e, he, hpl, hfit⟩ := room
    refine ⟨frozen, fun b => ?_, k.inbox, fun b f hf => ?_, fun q hq => ?_,
      List.nodup_cons.2 ⟨fresh, k.nodup⟩⟩
    · by_cases hbp : b = p.asset
      · subst hbp
        have hs := k.sum p.asset
        simp only [ite_true, paidOutAsset_cons_same rfl] at hs ⊢
        omega
      · simp only [hbp, ite_false, paidOutAsset_cons_other (Ne.symm hbp)]
        exact k.sum b
    · by_cases hbp : p.asset = b
      · rw [outAsset_cons_same hbp]
        by_cases hsame : p.place = slot f.1
        · obtain rfl := one_at_place slots he hf (hpl.trans hsame)
          rw [ite_eq_left hsame, ← hbp, hpl]
          omega
        · rw [ite_eq_right hsame, Nat.zero_add]
          exact k.low b f hf
      · rw [outAsset_cons_other hbp]
        exact k.low b f hf
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨e, he, hpl⟩
      · exact k.there q hq
  | programInit pk terms mint m fl cm₀ pt dec shapes lam₀ tok₀ asset e frozen uninit opens keyed lamEq noTok here hpl fitSol fitTok =>
    exact ⟨frozen, k.sum, k.inbox, k.low, k.there, k.nodup⟩
  | programLeg pk tr step idSol idTok frozen tracked fromCm atNonce ok
      fitSol fitTok roomSol roomTok freshSol freshTok idsNe richSol richTok =>
    have hno : tr.asset = native → step.payTok = 0 := ok.noTokIfNative
    refine ⟨frozen, fun b => ?_, k.inbox, fun b f hf => ?_, fun q hq => ?_, ?_⟩
    · have hs := k.sum b
      rw [paidOutAsset_legPaidItems hno]
      unfold debitSolTok
      by_cases hbn : b = native <;> by_cases hba : b = tr.asset
      · have htz : step.payTok = 0 := hno (hba.symm.trans hbn)
        subst hbn; simp only [ite_true, htz, ite_self] at hs ⊢; omega
      · subst hbn; simp only [ite_true, hba, ite_false] at hs ⊢; omega
      · subst hba; simp only [ite_true, hbn, ite_false] at hs ⊢; omega
      · simp only [hbn, hba, ite_false] at hs ⊢; omega
    · rw [outAsset_legPaidItems hno]
      by_cases hsame : slotOf pk = slot f.1
      · simp only [hsame, ↓reduceIte]
        by_cases hbn : b = native
        · subst hbn
          by_cases hs : 0 < step.paySol
          · obtain ⟨e, he, hpl, hfit⟩ := roomSol hs
            obtain rfl := one_at_place slots he hf (hpl.trans hsame)
            have htz : (if native = tr.asset then step.payTok else 0) = 0 := by
              split
              · exact hno (Eq.symm ‹_›)
              · rfl
            dsimp only at hpl hfit
            rw [← hpl] at hfit
            rw [htz]
            simp only [ite_true, Nat.add_zero]
            omega
          · have hsz : step.paySol = 0 := by omega
            have htz : (if native = tr.asset then step.payTok else 0) = 0 := by
              split
              · exact hno (Eq.symm ‹_›)
              · rfl
            simp only [hsz, htz, ite_true, Nat.add_zero, Nat.zero_add]
            exact k.low native f hf
        · by_cases hba : b = tr.asset
          · subst hba
            by_cases ht : 0 < step.payTok
            · obtain ⟨e, he, hpl, hfit⟩ := roomTok ht
              obtain rfl := one_at_place slots he hf (hpl.trans hsame)
              dsimp only at hpl hfit
              rw [← hpl] at hfit
              simp only [hbn, ite_false, ite_true, Nat.zero_add]
              omega
            · have htz : step.payTok = 0 := by omega
              simp only [hbn, ite_false, ite_true, htz, Nat.add_zero, Nat.zero_add]
              exact k.low tr.asset f hf
          · simp only [hbn, hba, ite_false, Nat.add_zero, Nat.zero_add]
            exact k.low b f hf
      · simp only [hsame, ite_false, Nat.zero_add]
        exact k.low b f hf
    · rcases List.mem_append.1 hq with hnew | hold
      · unfold legPaidItems at hnew
        rcases List.mem_append.1 hnew with h1 | h2
        · by_cases hs : 0 < step.paySol
          · simp only [hs, ↓reduceIte, List.mem_singleton] at h1
            subst h1
            obtain ⟨e, he, hpl, _⟩ := roomSol hs
            exact ⟨e, he, hpl⟩
          · simp [hs] at h1
        · by_cases ht : 0 < step.payTok
          · simp only [ht, ↓reduceIte, List.mem_singleton] at h2
            subst h2
            obtain ⟨e, he, hpl, _⟩ := roomTok ht
            exact ⟨e, he, hpl⟩
          · simp [ht] at h2
      · exact k.there q hold
    · unfold legPaidItems
      by_cases hs : 0 < step.paySol <;> by_cases ht : 0 < step.payTok
      · simp only [hs, ht, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.nodup_cons]
        refine ⟨?_, freshTok ht, k.nodup⟩
        simp only [List.mem_cons, not_or]
        exact ⟨idsNe hs ht, freshSol hs⟩
      · simp only [hs, ht, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append, List.map_cons, List.nodup_cons]
        exact ⟨freshSol hs, k.nodup⟩
      · simp only [hs, ht, ↓reduceIte, List.nil_append, List.cons_append, List.map_cons, List.nodup_cons]
        exact ⟨freshTok ht, k.nodup⟩
      · simp only [hs, ht, ↓reduceIte, List.nil_append]
        exact k.nodup

/-- **Multi-asset `frozen_vault_covers_every_item`**: for EVERY asset `a` (`native` or bridged
`fromL1 a = true`), no account is ever paid more of `a` than it holds, and the vault's reserve
for `a` covers all untaken/unreclaimed deposits plus everything all accounts still hold of `a`. -/
theorem frozen_vault_covers_every_item_asset {ItemId : Type} {H : Comp} {Q : Asked}
    {s : L2State} (g : Good s) (w : StateIn H Q s)
    {v : MultiVault7 ItemId} (k : MultiKept s v) (backed : MultiBacked v s)
    (a : Asset) (ha : a = native ∨ fromL1 a = true) :
    (∀ e ∈ s.accounts, outAsset a v.paid (slot e.1) ≤ heldAsset a e.2) ∧
      still ((v.deposits a).drop (v.inbox a)) (v.inbox a) (v.reclaimed a) +
        staysAsset a s.accounts v.paid ≤ v.reserve a := by
  refine ⟨k.low a, ?_⟩
  have h1 := outOfAsset_stays g w ha (fun _ hx => hx) (k.low a)
  have h2 := paidOutAsset_eq_outOfAsset g.ledger.slots a k.there
  have h3 := backed a ha
  have h4 := gone_still ((v.deposits a).drop (v.inbox a)) (v.inbox a) (v.reclaimed a)
  have h5 := amt_take_drop (v.deposits a) (v.inbox a)
  have h6 := k.sum a
  omega

private theorem staysAsset_ge_elem {ItemId : Type} {a : Asset} {e : Key × Account}
    {ps : List (MultiPaid ItemId)} :
    ∀ {l : Ledger}, e ∈ l →
      heldAsset a e.2 - outAsset a ps (slot e.1) ≤ staysAsset a l ps
  | [], hm => nomatch hm
  | x :: xs, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · simp only [staysAsset]; omega
    · have := staysAsset_ge_elem (a := a) (ps := ps) hm; simp only [staysAsset]; omega

/-- **Multi-asset `whoever_was_not_paid_can_be`**: any unpaid item `p` (in lamports OR any
bridged SPL token!) with a fresh id and `MultiRoom` has sufficient reserve in `v.reserve p.asset`
and can execute `MultiMoves7.escape` immediately to an explicit next vault `v'`. -/
theorem multi_whoever_was_not_paid_can_be {M ItemId : Type} {H : Comp} {Q : Asked} {N : Native M}
    {Says : Dg → (Nat → Word) → Prop} {signed : Dg → Prop} {vault : Dg}
    {s : L2State} (g : Good s) (w : StateIn H Q s)
    {v : MultiVault7 ItemId} (k : MultiKept s v) (backed : MultiBacked v s)
    (p : MultiPaid ItemId) (ha : p.asset = native ∨ fromL1 p.asset = true)
    (fresh : p.id ∉ v.paid.map (·.id)) (room : MultiRoom s v.paid p) :
    let v' : MultiVault7 ItemId := { v with
      paid := p :: v.paid,
      reserve := fun b => if b = p.asset then v.reserve p.asset - p.n else v.reserve b }
    MultiMoves7 H Q N Says signed vault s v v' ∧ MultiKept s v' ∧ MultiBacked v' s ∧ p.id ∈ v'.paid.map (·.id) := by
  have ⟨_, hcov⟩ := frozen_vault_covers_every_item_asset g w k backed p.asset ha
  obtain ⟨e, he, hpl, hfit⟩ := room
  have hstays := staysAsset_ge_elem (a := p.asset) (ps := v.paid) he
  have hrich : p.n ≤ v.reserve p.asset := by rw [hpl] at hstays; omega
  have m : MultiMoves7 H Q N Says signed vault s v _ := .escape v p k.frozen fresh ⟨e, he, hpl, hfit⟩ hrich
  exact ⟨m, multiKept_step g.ledger.slots k m, backed, List.mem_cons_self⟩

/-! ## Residual entitlement and order-invariant liveness for stateful programs -/

/-- Abstract entitlement model for a frozen `boundKey` program account `k`: tracks the program
state `St`, its commitment, each holder's current SOL and token entitlement, the state update
when holder `u` exits, and the corresponding `ProgramLeg`. -/
structure EntitlementSystem (Holder St : Type) where
  commit : St → Dg
  remSol : St → Nat
  remTok : St → Nat
  entSol : St → Holder → Nat
  entTok : St → Holder → Nat
  next : St → Holder → St
  makeLeg : St → Holder → Word → ProgramLeg

/-- A program satisfies `PreservesOthers` when every holder `u` with positive entitlement can
produce a valid `ProgramStep` (under the fixed verifier `Says` and `BoundTx`) taking
`(entSol st u, entTok st u)`, after which `u` has zero remaining entitlement, every other
holder `w ≠ u` keeps at least their prior entitlement, and remaining balances stay solvent. -/
structure PreservesOthers {M Holder St : Type}
    (H : Comp) (Q : Asked) (N : Native M)
    (E : EntitlementSystem Holder St) (Says : Dg → (Nat → Word) → Prop) (signed : Dg → Prop)
    (vault root k terms mint : Dg) (dec : Word) (l : List Dg) (asset : Word) (Inv : St → Prop) : Prop where
  step_valid : ∀ st u nonce, Inv st → 0 < E.entSol st u + E.entTok st u →
    let g := E.makeLeg st u nonce
    g.before = E.commit st ∧ g.after = E.commit (E.next st u) ∧ g.nonce = nonce ∧
    g.paySol = E.entSol st u ∧ g.payTok = E.entTok st u ∧
    ProgramStep H Q N Says signed vault root k terms mint dec l asset g
  fits_rem : ∀ st u, Inv st → E.entSol st u ≤ E.remSol st ∧ E.entTok st u ≤ E.remTok st
  rem_update : ∀ st u, Inv st → 0 < E.entSol st u + E.entTok st u →
    E.remSol (E.next st u) = E.remSol st - E.entSol st u ∧
    E.remTok (E.next st u) = E.remTok st - E.entTok st u
  inv_preserved : ∀ st u, Inv st → 0 < E.entSol st u + E.entTok st u → Inv (E.next st u)
  self_zero : ∀ st u, Inv st → 0 < E.entSol st u + E.entTok st u →
    E.entSol (E.next st u) u = 0 ∧ E.entTok (E.next st u) u = 0
  others_ge : ∀ st u w, Inv st → 0 < E.entSol st u + E.entTok st u → w ≠ u →
    E.entSol st w ≤ E.entSol (E.next st u) w ∧ E.entTok st w ≤ E.entTok (E.next st u) w

/-- Execute a list of holder exits `us` (oldest first) deterministically from `(st, nonce, ps, pt)`. -/
def runExits {Holder St : Type} (E : EntitlementSystem Holder St) :
    St → Word → Nat → Nat → List Holder → St × Word × Nat × Nat × List ProgramLeg
  | st, nonce, ps, pt, [] => (st, nonce, ps, pt, [])
  | st, nonce, ps, pt, u :: us =>
    let g := E.makeLeg st u nonce
    let (st', nonce', ps', pt', legs) :=
      runExits E (E.next st u) (nonce + 1#64) (ps + g.paySol) (pt + g.payTok) us
    (st', nonce', ps', pt', legs ++ [g])

/-- Every holder in `us` has positive entitlement when their turn arrives. -/
def ActiveSeq {Holder St : Type} (E : EntitlementSystem Holder St) : St → List Holder → Prop
  | _, [] => True
  | st, u :: us => 0 < E.entSol st u + E.entTok st u ∧ ActiveSeq E (E.next st u) us

/-- **Inductive preservation over any sequence of prior exits**: after any sequence `us` of
holders leave `k`, the program reaches `(st', nonce', ps', pt', legs')` via a valid
`ProgramChain` with exact remaining balances, and every still-unpaid holder `w ∉ us` retains at
least their initial SOL and token entitlements. -/
theorem PreservesOthers.after_exits {M Holder St : Type} {H : Comp} {Q : Asked} {N : Native M}
    {E : EntitlementSystem Holder St} {Says : Dg → (Nat → Word) → Prop} {signed : Dg → Prop}
    {vault root k terms mint : Dg} {dec : Word} {l : List Dg} {asset : Word} {Inv : St → Prop}
    (P : PreservesOthers H Q N E Says signed vault root k terms mint dec l asset Inv) :
    ∀ (us : List Holder) {st₀ st : St} {nonce₀ nonce : Word} {lam₀ tok₀ ps pt : Nat} {legs : List ProgramLeg},
      Inv st →
      ps + E.remSol st = lam₀ →
      pt + E.remTok st = tok₀ →
      ProgramChain H Q N Says signed vault root k terms mint dec l asset (E.commit st₀) nonce₀ lam₀ tok₀
        (E.commit st) nonce ps pt legs →
      ActiveSeq E st us →
      ∃ st' nonce' ps' pt' legs',
        Inv st' ∧
        ps' + E.remSol st' = lam₀ ∧
        pt' + E.remTok st' = tok₀ ∧
        ProgramChain H Q N Says signed vault root k terms mint dec l asset (E.commit st₀) nonce₀ lam₀ tok₀
          (E.commit st') nonce' ps' pt' legs' ∧
        ∀ w, w ∉ us → E.entSol st w ≤ E.entSol st' w ∧ E.entTok st w ≤ E.entTok st' w
  | [], _, st, _, nonce, _, _, ps, pt, legs, hinv, hsol, htok, hch, _ =>
    ⟨st, nonce, ps, pt, legs, hinv, hsol, htok, hch, fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  | u :: us, st₀, st, nonce₀, nonce, lam₀, tok₀, ps, pt, legs, hinv, hsol, htok, hch, ⟨hpos, hrest⟩ => by
    have ⟨hb, ha, hn, hps, hpt, hstep⟩ := P.step_valid st u nonce hinv hpos
    have ⟨hfsol, hftok⟩ := P.fits_rem st u hinv
    have ⟨hrsol, hrtok⟩ := P.rem_update st u hinv hpos
    have hinv' := P.inv_preserved st u hinv hpos
    let g := E.makeLeg st u nonce
    have hch' : ProgramChain H Q N Says signed vault root k terms mint dec l asset (E.commit st₀) nonce₀ lam₀ tok₀
        (E.commit (E.next st u)) (nonce + 1#64) (ps + g.paySol) (pt + g.payTok) (g :: legs) := by
      rw [← ha]
      exact .cons hch g hb hn hstep (by rw [hps]; omega) (by rw [hpt]; omega)
    have hsol' : ps + g.paySol + E.remSol (E.next st u) = lam₀ := by rw [hps, hrsol]; omega
    have htok' : pt + g.payTok + E.remTok (E.next st u) = tok₀ := by rw [hpt, hrtok]; omega
    obtain ⟨st', nonce', ps', pt', legs', hinv'', hsol'', htok'', hch'', hge⟩ :=
      P.after_exits us hinv' hsol' htok' hch' hrest
    refine ⟨st', nonce', ps', pt', legs', hinv'', hsol'', htok'', hch'', fun w hw => ?_⟩
    have hne : w ≠ u := fun eq => hw (eq ▸ List.mem_cons_self)
    have hnot : w ∉ us := fun hm => hw (List.mem_cons_of_mem _ hm)
    have ⟨g1, g2⟩ := P.others_ge st u w hinv hpos hne
    have ⟨g3, g4⟩ := hge w hnot
    exact ⟨Nat.le_trans g1 g3, Nat.le_trans g2 g4⟩

/-- **Residual holder liveness on a multi-asset frozen vault (single-chain `SSQEPRG0` state)**:
given ANY concrete prior exit sequence `us` that advanced `k` from `(st₀, nonce₀)` to `(st', nonce')`
with cumulative payouts `(ps', pt')` (which may be arbitrarily positive — see
`worked_residual_after_nonzero_prior_exit`!), and a frozen vault `v` whose `SSQEPRG0` state
`v.prog k = some tr` matches `(st', nonce', ps', pt')` and whose `v.paid` records `outAsset ≤ ps'`
and `outAsset ≤ pt'` for that one state, ANY still-unpaid holder `u ∉ us` with positive initial
entitlement executes `MultiMoves7.programLeg` directly to the explicit next vault `v'` that:
1. advances `v'.prog k` to `(leg.after, nonce' + 1, ps' + leg.paySol, pt' + leg.payTok, ...)`,
2. pays `leg.paySol` (when `> 0`) and `leg.payTok` (when `> 0`) to `leg.to` under `(idSol, idTok)`,
3. pays at least `(E.entSol st₀ u, E.entTok st₀ u)`, and
4. preserves `MultiKept s v'` and `MultiBacked v' s`! -/
theorem residual_holder_can_still_leave {M Holder St ItemId : Type} {H : Comp} {Q : Asked} {N : Native M}
    {E : EntitlementSystem Holder St} {Says : Dg → (Nat → Word) → Prop} {signed : Dg → Prop}
    {vault k terms mint : Dg} {dec : Word} {l : List Dg} {asset : Word} {Inv : St → Prop}
    {s : L2State} (g : Good s) (wState : StateIn H Q s)
    {v : MultiVault7 ItemId} (kv : MultiKept s v) (backed : MultiBacked v s)
    (P : PreservesOthers H Q N E Says signed vault v.root k terms mint dec l asset Inv)
    {e : Key × Account} (he : e ∈ s.accounts) (hplace : slot e.1 = slotOf k)
    (ha_l1 : asset = native ∨ fromL1 asset = true)
    {st₀ st' : St} {nonce₀ nonce' : Word} {ps' pt' : Nat} {legs' : List ProgramLeg}
    (hinv' : Inv st')
    (hcovSol : E.remSol st₀ ≤ heldAsset native e.2)
    (hcovTok : E.remTok st₀ ≤ heldAsset asset e.2)
    (hsol' : ps' + E.remSol st' = E.remSol st₀)
    (htok' : pt' + E.remTok st' = E.remTok st₀)
    (hch' : ProgramChain H Q N Says signed vault v.root k terms mint dec l asset
      (E.commit st₀) nonce₀ (E.remSol st₀) (E.remTok st₀) (E.commit st') nonce' ps' pt' legs')
    (htracked : v.prog k = some ⟨terms, l, mint, dec, E.commit st', nonce', ps', pt', E.remSol st', E.remTok st', asset⟩)
    (hsyncSol : outAsset native v.paid (slotOf k) ≤ ps')
    (hsyncTok : outAsset asset v.paid (slotOf k) ≤ pt')
    {u : Holder}
    (hgeSol : E.entSol st₀ u ≤ E.entSol st' u)
    (hgeTok : E.entTok st₀ u ≤ E.entTok st' u)
    (hpos₀ : 0 < E.entSol st₀ u + E.entTok st₀ u)
    (idSol idTok : ItemId)
    (hfreshSol : idSol ∉ v.paid.map (·.id)) (hfreshTok : idTok ∉ v.paid.map (·.id))
    (hidNe : idSol ≠ idTok) :
    let leg := E.makeLeg st' u nonce'
    let v' : MultiVault7 ItemId := { v with
      paid := legPaidItems idSol idTok k asset leg ++ v.paid,
      reserve := debitSolTok v.reserve asset leg.paySol leg.payTok,
      prog := fun k' =>
        if k' = k then
          some ⟨terms, l, mint, dec, leg.after, nonce' + 1#64, ps' + leg.paySol, pt' + leg.payTok,
                E.remSol st' - leg.paySol, E.remTok st' - leg.payTok, asset⟩
        else v.prog k' }
    ProgramChain H Q N Says signed vault v.root k terms mint dec l asset
      (E.commit st₀) nonce₀ (E.remSol st₀) (E.remTok st₀)
      leg.after (nonce' + 1#64) (ps' + leg.paySol) (pt' + leg.payTok) (leg :: legs') ∧
    E.entSol st₀ u ≤ leg.paySol ∧
    E.entTok st₀ u ≤ leg.payTok ∧
    MultiMoves7 H Q N Says signed vault s v v' ∧
    MultiKept s v' ∧
    MultiBacked v' s ∧
    (0 < leg.paySol → ⟨idSol, slotOf k, native, leg.to, leg.paySol⟩ ∈ v'.paid) ∧
    (0 < leg.payTok → ⟨idTok, slotOf k, asset, leg.to, leg.payTok⟩ ∈ v'.paid) := by
  have hpos' : 0 < E.entSol st' u + E.entTok st' u := by omega
  have ⟨hb, ha, hn, hps, hpt, hstep⟩ := P.step_valid st' u nonce' hinv' hpos'
  have ⟨hfsol, hftok⟩ := P.fits_rem st' u hinv'
  let leg := E.makeLeg st' u nonce'
  have hchNext : ProgramChain H Q N Says signed vault v.root k terms mint dec l asset
      (E.commit st₀) nonce₀ (E.remSol st₀) (E.remTok st₀)
      leg.after (nonce' + 1#64) (ps' + leg.paySol) (pt' + leg.payTok) (leg :: legs') :=
    .cons hch' leg hb hn hstep (by rw [hps]; omega) (by rw [hpt]; omega)
  have hroomSol : 0 < leg.paySol → MultiRoom s v.paid ⟨idSol, slotOf k, native, leg.to, leg.paySol⟩ :=
    fun _ => ⟨e, he, hplace, by show outAsset native v.paid (slotOf k) + leg.paySol ≤ heldAsset native e.2; rw [hps]; omega⟩
  have hroomTok : 0 < leg.payTok → MultiRoom s v.paid ⟨idTok, slotOf k, asset, leg.to, leg.payTok⟩ :=
    fun _ => ⟨e, he, hplace, by show outAsset asset v.paid (slotOf k) + leg.payTok ≤ heldAsset asset e.2; rw [hpt]; omega⟩
  have ⟨_, hcovResSol⟩ := frozen_vault_covers_every_item_asset g wState kv backed native (.inl rfl)
  have ⟨_, hcovResTok⟩ := frozen_vault_covers_every_item_asset g wState kv backed asset ha_l1
  have hstSol := staysAsset_ge_elem (a := native) (ps := v.paid) he
  have hstTok := staysAsset_ge_elem (a := asset) (ps := v.paid) he
  have hrichSol : leg.paySol ≤ v.reserve native := by rw [hplace] at hstSol; rw [hps]; omega
  have hrichTok : leg.payTok ≤ v.reserve asset := by rw [hplace] at hstTok; rw [hpt]; omega
  let tr : ProgTrack := ⟨terms, l, mint, dec, E.commit st', nonce', ps', pt', E.remSol st', E.remTok st', asset⟩
  have hm : MultiMoves7 H Q N Says signed vault s v _ :=
    .programLeg v k tr leg idSol idTok kv.frozen htracked hb hn hstep
      (by rw [hps]; exact hfsol) (by rw [hpt]; exact hftok)
      hroomSol hroomTok (fun _ => hfreshSol) (fun _ => hfreshTok) (fun _ _ => hidNe)
      hrichSol hrichTok
  refine ⟨hchNext, by rw [hps]; exact hgeSol, by rw [hpt]; exact hgeTok, hm,
    multiKept_step g.ledger.slots kv hm, backed, ?_, ?_⟩
  · intro hs
    apply List.mem_append_left
    unfold legPaidItems
    apply List.mem_append_left
    simp [hs]
  · intro ht
    apply List.mem_append_left
    unfold legPaidItems
    apply List.mem_append_right
    simp [ht]

/-! ## Generic entitlement model 1: Finite Entitlement Map (`MapProgram`)

Generic model of any key-value entitlement program of this shape (such as an order book,
market hall, contract, or agent whose transition removes one holder's `(sol, tok)` balance
while preserving all other entries). Per-program circuit existence is taken as `hproved`. -/

section MapProgram

variable {Holder : Type} [DecidableEq Holder]

/-- State of a finite-entitlement program: explicit list of `(holder, sol, tok)` entries with
no duplicate holders, plus remaining SOL and bridged token balances. -/
structure MapState (Holder : Type) where
  entries : List (Holder × Nat × Nat)
  remSol : Nat
  remTok : Nat

def mapLookup (u : Holder) : List (Holder × Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | (h, s, t) :: rest => if h = u then (s, t) else mapLookup u rest

def mapRemove (u : Holder) : List (Holder × Nat × Nat) → List (Holder × Nat × Nat)
  | [] => []
  | (h, s, t) :: rest => if h = u then mapRemove u rest else (h, s, t) :: mapRemove u rest

def mapSumSol (es : List (Holder × Nat × Nat)) : Nat := (es.map fun e => e.2.1).sum
def mapSumTok (es : List (Holder × Nat × Nat)) : Nat := (es.map fun e => e.2.2).sum

theorem mapLookup_remove_self (u : Holder) :
    ∀ es : List (Holder × Nat × Nat), mapLookup u (mapRemove u es) = (0, 0)
  | [] => rfl
  | (h, s, t) :: rest => by
    unfold mapRemove
    by_cases hhu : h = u
    · simp only [hhu, ↓reduceIte]; exact mapLookup_remove_self u rest
    · simp only [hhu, ↓reduceIte, mapLookup]; exact mapLookup_remove_self u rest

theorem mapLookup_remove_other {u w : Holder} (hne : w ≠ u) :
    ∀ es : List (Holder × Nat × Nat), mapLookup w (mapRemove u es) = mapLookup w es
  | [] => rfl
  | (h, s, t) :: rest => by
    unfold mapRemove
    by_cases hhu : h = u
    · subst hhu
      simp only [↓reduceIte, mapLookup, show h ≠ w from hne.symm]
      exact mapLookup_remove_other hne rest
    · simp only [hhu, ↓reduceIte, mapLookup]
      split
      · rfl
      · exact mapLookup_remove_other hne rest

theorem mapRemove_nodup (u : Holder) :
    ∀ {es : List (Holder × Nat × Nat)}, (es.map Prod.fst).Nodup →
      ((mapRemove u es).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | (h, s, t) :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold mapRemove
    by_cases hhu : h = u
    · simp only [hhu, ↓reduceIte]; exact mapRemove_nodup u hnd.2
    · simp only [hhu, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => hnd.1 ?_, mapRemove_nodup u hnd.2⟩
      have sub : ∀ {l : List (Holder × Nat × Nat)} {x : Holder},
          x ∈ (mapRemove u l).map Prod.fst → x ∈ l.map Prod.fst := by
        intro l x hx
        induction l with
        | nil => cases hx
        | cons y ys ih =>
          rcases y with ⟨hy, _, _⟩
          unfold mapRemove at hx
          by_cases hyu : hy = u
          · simp only [hyu, ↓reduceIte] at hx; exact List.mem_cons_of_mem _ (ih hx)
          · simp only [hyu, ↓reduceIte, List.map_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih hx)
      exact sub hm

theorem mapRemove_not_mem (u : Holder) :
    ∀ {es : List (Holder × Nat × Nat)}, u ∉ es.map Prod.fst → mapRemove u es = es
  | [], _ => rfl
  | (h, s, t) :: rest, hnm => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnm
    have hhu : h ≠ u := fun e => hnm.1 e.symm
    simp only [mapRemove, hhu, ↓reduceIte, mapRemove_not_mem u hnm.2]

theorem mapSum_remove (u : Holder) :
    ∀ {es : List (Holder × Nat × Nat)}, (es.map Prod.fst).Nodup →
      mapSumSol (mapRemove u es) + (mapLookup u es).1 = mapSumSol es ∧
      mapSumTok (mapRemove u es) + (mapLookup u es).2 = mapSumTok es
  | [], _ => ⟨rfl, rfl⟩
  | (h, s, t) :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases hhu : h = u
    · subst hhu
      simp only [mapRemove, ↓reduceIte, mapLookup, mapSumSol, mapSumTok,
        List.map_cons, List.sum_cons, mapRemove_not_mem h hnd.1]
      omega
    · have ih := mapSum_remove u hnd.2
      simp only [mapRemove, hhu, ↓reduceIte, mapLookup, mapSumSol, mapSumTok,
        List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- Invariant for `MapState`: unique holder keys, total entitlements fit in `(remSol, remTok)`,
and both balances stay below `lim`. -/
structure MapInv (asset : Word) (st : MapState Holder) : Prop where
  nodup : (st.entries.map Prod.fst).Nodup
  covSol : mapSumSol st.entries ≤ st.remSol
  covTok : mapSumTok st.entries ≤ st.remTok
  solLt : st.remSol < lim
  tokLt : st.remTok < lim
  noTok : asset = 0#64 → st.remTok = 0

/-- Next state of a `MapProgram` when holder `u` withdraws `(s, t)`. -/
def mapNext (st : MapState Holder) (u : Holder) : MapState Holder :=
  let (s, t) := mapLookup u st.entries
  ⟨mapRemove u st.entries, st.remSol - s, st.remTok - t⟩

/-- Entitlement system for a program of `MapState` shape. -/
def mapEntitlement (commit : MapState Holder → Dg) (toOf : Holder → Dg)
    (txOfLeg : MapState Holder → Holder → Word → Dg) (slotOf : Word → Word) :
    EntitlementSystem Holder (MapState Holder) where
  commit := commit
  remSol := MapState.remSol
  remTok := MapState.remTok
  entSol := fun st u => (mapLookup u st.entries).1
  entTok := fun st u => (mapLookup u st.entries).2
  next := mapNext
  makeLeg := fun st u nonce =>
    let (s, t) := mapLookup u st.entries
    ⟨commit st, commit (mapNext st u), txOfLeg st u nonce, toOf u, nonce, slotOf nonce, s, t⟩

/-- Any program of `MapProgram` shape whose verifier predicate `Says` and transaction binding
`BoundTx` admit each valid withdrawal leg satisfies `PreservesOthers` in both lamports and
bridged tokens. -/
theorem map_preserves_others {M : Type} {H : Comp} {Q : Asked} {N : Native M}
    {commit : MapState Holder → Dg} {toOf : Holder → Dg}
    {txOfLeg : MapState Holder → Holder → Word → Dg} {slotOf : Word → Word}
    {Says : Dg → (Nat → Word) → Prop} {signed : Dg → Prop}
    {vault root k terms mint : Dg} {dec : Word} {l : List Dg} {asset : Word}
    (hbound : ∀ st u nonce, MapInv asset st →
      0 < (mapLookup u st.entries).1 + (mapLookup u st.entries).2 →
      BoundTx H Q N vault signed root k mint dec (toOf u)
        (mapLookup u st.entries).1 (mapLookup u st.entries).2 (txOfLeg st u nonce))
    (hproved : ∀ st u nonce, MapInv asset st →
      0 < (mapLookup u st.entries).1 + (mapLookup u st.entries).2 →
      ∃ name ∈ l, ∃ (S : Nat → Word) (d1' : Word), Says name S ∧
        Gains S (commit st) (commit (mapNext st u)) terms
          (0#64 - w64 (mapLookup u st.entries).1) d1' ∧
        (asset ≠ 0#64 → d1' = 0#64 - w64 (mapLookup u st.entries).2) ∧
        Where S (txOfLeg st u nonce) k vault nonce (slotOf nonce)) :
    PreservesOthers H Q N (mapEntitlement commit toOf txOfLeg slotOf) Says signed
      vault root k terms mint dec l asset (MapInv asset) where
  step_valid := fun st u nonce hinv hpos => by
    have ⟨hs, ht⟩ := mapSum_remove u hinv.nodup
    have hleSol : (mapLookup u st.entries).1 ≤ st.remSol := by
      have := hinv.covSol; omega
    have hleTok : (mapLookup u st.entries).2 ≤ st.remTok := by
      have := hinv.covTok; omega
    refine ⟨rfl, rfl, rfl, rfl, rfl, hpos, Nat.lt_of_le_of_lt hleSol hinv.solLt,
      Nat.lt_of_le_of_lt hleTok hinv.tokLt, fun ha => by
        show (mapLookup u st.entries).2 = 0
        have := hinv.noTok ha; omega,
      hbound st u nonce hinv hpos,
      hproved st u nonce hinv hpos⟩
  fits_rem := fun st u hinv => by
    have ⟨hs, ht⟩ := mapSum_remove u hinv.nodup
    have := hinv.covSol; have := hinv.covTok
    change (mapLookup u st.entries).1 ≤ st.remSol ∧ (mapLookup u st.entries).2 ≤ st.remTok
    exact ⟨by omega, by omega⟩
  rem_update := fun _ _ _ _ => ⟨rfl, rfl⟩
  inv_preserved := fun st u hinv _ => by
    have ⟨hs, ht⟩ := mapSum_remove u hinv.nodup
    refine ⟨mapRemove_nodup u hinv.nodup, ?_, ?_, ?_, ?_, ?_⟩
    · have := hinv.covSol; change mapSumSol (mapRemove u st.entries) ≤ st.remSol - (mapLookup u st.entries).1; omega
    · have := hinv.covTok; change mapSumTok (mapRemove u st.entries) ≤ st.remTok - (mapLookup u st.entries).2; omega
    · have := hinv.solLt; change st.remSol - (mapLookup u st.entries).1 < lim; omega
    · have := hinv.tokLt; change st.remTok - (mapLookup u st.entries).2 < lim; omega
    · intro ha; have := hinv.noTok ha; change st.remTok - (mapLookup u st.entries).2 = 0; omega
  self_zero := fun st u _ _ => by
    change (mapLookup u (mapRemove u st.entries)).1 = 0 ∧ (mapLookup u (mapRemove u st.entries)).2 = 0
    rw [mapLookup_remove_self]
    exact ⟨rfl, rfl⟩
  others_ge := fun st u w _ _ hne => by
    change (mapLookup w st.entries).1 ≤ (mapLookup w (mapRemove u st.entries)).1 ∧
      (mapLookup w st.entries).2 ≤ (mapLookup w (mapRemove u st.entries)).2
    rw [mapLookup_remove_other hne]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- Negative regression: once holder `u` exits a `MapProgram`, a second withdrawal by `u`
has zero entitlement and is refused. -/
#tooth tooth_map_second_exit_refused :
    ∀ {Holder : Type} [DecidableEq Holder] (st : MapState Holder) (u : Holder),
      (mapLookup u (mapNext st u).entries).1 + (mapLookup u (mapNext st u).entries).2 = 0 := by
  intro Holder _ st u
  simp [mapNext, mapLookup_remove_self]

end MapProgram

/-! ## Generic entitlement model 2: Constant-Product Pool with LP Shares (`CpmmLp`)

Generic model of a constant-product pool with recorded LP shares `sh_u`. Burning `sh_u` shares
at remaining reserves `(remSol, remTok)` and remaining total shares `T` pays
`(⌊remSol * sh_u / T⌋, ⌊remTok * sh_u / T⌋)`. Because floor rounding leaves any fractional dust
inside the pool, every remaining LP's pro-rata payout is monotonically non-decreasing in any
exit order, and the last LP takes 100% of remaining lamports and tokens with zero stranded dust. -/

section CpmmLp

variable {Holder : Type} [DecidableEq Holder]

/-- State of an LP-tracked constant-product pool: remaining SOL and bridged token reserves
plus unique-key `(holder, shares)` ledger. -/
structure CpmmState (Holder : Type) where
  remSol : Nat
  remTok : Nat
  shares : List (Holder × Nat)

def shareLookup (u : Holder) : List (Holder × Nat) → Nat
  | [] => 0
  | (h, s) :: rest => if h = u then s else shareLookup u rest

def shareRemove (u : Holder) : List (Holder × Nat) → List (Holder × Nat)
  | [] => []
  | (h, s) :: rest => if h = u then shareRemove u rest else (h, s) :: shareRemove u rest

def totalShares (sh : List (Holder × Nat)) : Nat := (sh.map Prod.snd).sum

def proRata (reserve s total : Nat) : Nat :=
  if total = 0 then 0 else (reserve * s) / total

theorem shareLookup_remove_self (u : Holder) :
    ∀ sh : List (Holder × Nat), shareLookup u (shareRemove u sh) = 0
  | [] => rfl
  | (h, s) :: rest => by
    unfold shareRemove
    by_cases hhu : h = u
    · simp only [hhu, ↓reduceIte]; exact shareLookup_remove_self u rest
    · simp only [hhu, ↓reduceIte, shareLookup]; exact shareLookup_remove_self u rest

theorem shareLookup_remove_other {u w : Holder} (hne : w ≠ u) :
    ∀ sh : List (Holder × Nat), shareLookup w (shareRemove u sh) = shareLookup w sh
  | [] => rfl
  | (h, s) :: rest => by
    unfold shareRemove
    by_cases hhu : h = u
    · subst hhu
      simp only [↓reduceIte, shareLookup, show h ≠ w from hne.symm]
      exact shareLookup_remove_other hne rest
    · simp only [hhu, ↓reduceIte, shareLookup]
      split
      · rfl
      · exact shareLookup_remove_other hne rest

theorem shareRemove_not_mem (u : Holder) :
    ∀ {sh : List (Holder × Nat)}, u ∉ sh.map Prod.fst → shareRemove u sh = sh
  | [], _ => rfl
  | (h, s) :: rest, hnm => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnm
    have hhu : h ≠ u := fun e => hnm.1 e.symm
    simp only [shareRemove, hhu, ↓reduceIte, shareRemove_not_mem u hnm.2]

theorem shareRemove_nodup (u : Holder) :
    ∀ {sh : List (Holder × Nat)}, (sh.map Prod.fst).Nodup →
      ((shareRemove u sh).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | (h, s) :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold shareRemove
    by_cases hhu : h = u
    · simp only [hhu, ↓reduceIte]; exact shareRemove_nodup u hnd.2
    · simp only [hhu, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => hnd.1 ?_, shareRemove_nodup u hnd.2⟩
      have sub : ∀ {l : List (Holder × Nat)} {x : Holder},
          x ∈ (shareRemove u l).map Prod.fst → x ∈ l.map Prod.fst := by
        intro l x hx
        induction l with
        | nil => cases hx
        | cons y ys ih =>
          rcases y with ⟨hy, _⟩
          unfold shareRemove at hx
          by_cases hyu : hy = u
          · simp only [hyu, ↓reduceIte] at hx; exact List.mem_cons_of_mem _ (ih hx)
          · simp only [hyu, ↓reduceIte, List.map_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih hx)
      exact sub hm

theorem totalShares_remove (u : Holder) :
    ∀ {sh : List (Holder × Nat)}, (sh.map Prod.fst).Nodup →
      totalShares (shareRemove u sh) + shareLookup u sh = totalShares sh
  | [], _ => rfl
  | (h, s) :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases hhu : h = u
    · subst hhu
      simp only [shareRemove, ↓reduceIte, shareLookup, totalShares,
        List.map_cons, List.sum_cons, shareRemove_not_mem h hnd.1]
      omega
    · have ih := totalShares_remove u hnd.2
      simp only [shareRemove, hhu, ↓reduceIte, shareLookup, totalShares,
        List.map_cons, List.sum_cons] at ih ⊢
      omega

theorem proRata_le_reserve (R s T : Nat) (hs : s ≤ T) : proRata R s T ≤ R := by
  unfold proRata
  by_cases hT : T = 0
  · simp [hT]
  · simp only [hT, ↓reduceIte]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right R hs |> fun h => by rw [Nat.mul_comm R s]; exact h)

/-- **Core CPMM floor-division monotonicity lemma**:
when LP `u` burns `s < T` shares receiving `p = ⌊R * s / T⌋`, the remaining reserve ratio
`(R - p) / (T - s)` is at least `R / T`, so EVERY remaining LP `w` with `sw` shares receives
at least as much after `u` leaves as before (`⌊(R - p) * sw / (T - s)⌋ ≥ ⌊R * sw / T⌋`)! -/
theorem cpmm_floor_monotone {R s T sw : Nat} (hlt : s < T) :
    proRata R sw T ≤ proRata (R - proRata R s T) sw (T - s) := by
  have hTpos : 0 < T := by omega
  have hTne : T ≠ 0 := by omega
  have hT'pos : 0 < T - s := by omega
  have hT'ne : T - s ≠ 0 := by omega
  simp only [proRata, hTne, hT'ne, ↓reduceIte]
  let p := (R * s) / T
  change R * sw / T ≤ (R - p) * sw / (T - s)
  have hpT : p * T ≤ R * s := Nat.div_mul_le_self (R * s) T
  have hratio : R * (T - s) ≤ (R - p) * T := by
    have hsub1 : R * (T - s) = R * T - R * s := Nat.mul_sub_left_distrib R T s
    have hsub2 : (R - p) * T = R * T - p * T := Nat.mul_sub_right_distrib R p T
    rw [hsub1, hsub2]
    exact Nat.sub_le_sub_left hpT (R * T)
  have hmul : (R * sw) * (T - s) ≤ ((R - p) * sw) * T := by
    calc (R * sw) * (T - s)
        = (R * (T - s)) * sw := by rw [Nat.mul_right_comm]
      _ ≤ ((R - p) * T) * sw := Nat.mul_le_mul_right sw hratio
      _ = ((R - p) * sw) * T := by rw [Nat.mul_right_comm]
  have hdiv : ((R * sw) / T) * (T - s) ≤ (R - p) * sw := by
    have hstep1 : ((R * sw) / T) * T ≤ R * sw := Nat.div_mul_le_self (R * sw) T
    have hstep2 : (((R * sw) / T) * (T - s)) * T ≤ ((R - p) * sw) * T := by
      calc (((R * sw) / T) * (T - s)) * T
          = (((R * sw) / T) * T) * (T - s) := by rw [Nat.mul_right_comm]
        _ ≤ (R * sw) * (T - s) := Nat.mul_le_mul_right (T - s) hstep1
        _ ≤ ((R - p) * sw) * T := hmul
    exact Nat.le_of_mul_le_mul_right hstep2 hTpos
  exact (Nat.le_div_iff_mul_le hT'pos).2 hdiv

/-- **Zero stranded dust on last LP exit**: when the final LP burns all remaining shares
(`s = T > 0`), `proRata R T T = R` exactly — leaving 0 lamports and 0 tokens stranded! -/
theorem cpmm_last_lp_takes_all {R T : Nat} (hpos : 0 < T) :
    proRata R T T = R := by
  have hne : T ≠ 0 := by omega
  simp only [proRata, hne, ↓reduceIte]
  exact Nat.mul_div_cancel R hpos

def cpmmEntSol (st : CpmmState Holder) (u : Holder) : Nat :=
  proRata st.remSol (shareLookup u st.shares) (totalShares st.shares)

def cpmmEntTok (st : CpmmState Holder) (u : Holder) : Nat :=
  proRata st.remTok (shareLookup u st.shares) (totalShares st.shares)

def cpmmNext (st : CpmmState Holder) (u : Holder) : CpmmState Holder :=
  ⟨st.remSol - cpmmEntSol st u, st.remTok - cpmmEntTok st u, shareRemove u st.shares⟩

structure CpmmInv (asset : Word) (st : CpmmState Holder) : Prop where
  nodup : (st.shares.map Prod.fst).Nodup
  solLt : st.remSol < lim
  tokLt : st.remTok < lim
  noTok : asset = 0#64 → st.remTok = 0

def cpmmEntitlement (commit : CpmmState Holder → Dg) (toOf : Holder → Dg)
    (txOfLeg : CpmmState Holder → Holder → Word → Dg) (slotOf : Word → Word) :
    EntitlementSystem Holder (CpmmState Holder) where
  commit := commit
  remSol := CpmmState.remSol
  remTok := CpmmState.remTok
  entSol := cpmmEntSol
  entTok := cpmmEntTok
  next := cpmmNext
  makeLeg := fun st u nonce =>
    ⟨commit st, commit (cpmmNext st u), txOfLeg st u nonce, toOf u, nonce, slotOf nonce,
      cpmmEntSol st u, cpmmEntTok st u⟩

/-- Any pool of `CpmmLp` shape whose verifier predicate `Says` and transaction binding `BoundTx`
admit each pro-rata LP burn satisfies `PreservesOthers`: remaining LPs' payouts never decrease,
no LP can burn twice, and the last LP drains 100% of reserves. -/
theorem cpmm_preserves_others {M : Type} {H : Comp} {Q : Asked} {N : Native M}
    {commit : CpmmState Holder → Dg} {toOf : Holder → Dg}
    {txOfLeg : CpmmState Holder → Holder → Word → Dg} {slotOf : Word → Word}
    {Says : Dg → (Nat → Word) → Prop} {signed : Dg → Prop}
    {vault root k terms mint : Dg} {dec : Word} {l : List Dg} {asset : Word}
    (hbound : ∀ st u nonce, CpmmInv asset st →
      0 < cpmmEntSol st u + cpmmEntTok st u →
      BoundTx H Q N vault signed root k mint dec (toOf u)
        (cpmmEntSol st u) (cpmmEntTok st u) (txOfLeg st u nonce))
    (hproved : ∀ st u nonce, CpmmInv asset st →
      0 < cpmmEntSol st u + cpmmEntTok st u →
      ∃ name ∈ l, ∃ (S : Nat → Word) (d1' : Word), Says name S ∧
        Gains S (commit st) (commit (cpmmNext st u)) terms
          (0#64 - w64 (cpmmEntSol st u)) d1' ∧
        (asset ≠ 0#64 → d1' = 0#64 - w64 (cpmmEntTok st u)) ∧
        Where S (txOfLeg st u nonce) k vault nonce (slotOf nonce)) :
    PreservesOthers H Q N (cpmmEntitlement commit toOf txOfLeg slotOf) Says signed
      vault root k terms mint dec l asset (CpmmInv asset) where
  step_valid := fun st u nonce hinv hpos => by
    have hle : shareLookup u st.shares ≤ totalShares st.shares := by
      have := totalShares_remove u hinv.nodup; omega
    have hsolLe := proRata_le_reserve st.remSol (shareLookup u st.shares) (totalShares st.shares) hle
    have htokLe := proRata_le_reserve st.remTok (shareLookup u st.shares) (totalShares st.shares) hle
    refine ⟨rfl, rfl, rfl, rfl, rfl, hpos, Nat.lt_of_le_of_lt hsolLe hinv.solLt,
      Nat.lt_of_le_of_lt htokLe hinv.tokLt,
      fun ha => by
        show proRata st.remTok (shareLookup u st.shares) (totalShares st.shares) = 0
        have hz := hinv.noTok ha
        simp [proRata, hz],
      hbound st u nonce hinv hpos,
      hproved st u nonce hinv hpos⟩
  fits_rem := fun st u hinv => by
    have hle : shareLookup u st.shares ≤ totalShares st.shares := by
      have := totalShares_remove u hinv.nodup; omega
    exact ⟨proRata_le_reserve _ _ _ hle, proRata_le_reserve _ _ _ hle⟩
  rem_update := fun _ _ _ _ => ⟨rfl, rfl⟩
  inv_preserved := fun st u hinv _ =>
    ⟨shareRemove_nodup u hinv.nodup,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) hinv.solLt,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) hinv.tokLt,
      fun ha => by
        have hz := hinv.noTok ha
        show st.remTok - cpmmEntTok st u = 0
        rw [hz]; exact Nat.zero_sub _⟩
  self_zero := fun st u _ _ => by
    simp [cpmmEntitlement, cpmmNext, cpmmEntSol, cpmmEntTok, shareLookup_remove_self, proRata]
  others_ge := fun st u w hinv _ hne => by
    have htot := totalShares_remove u hinv.nodup
    have hle_w : shareLookup w (shareRemove u st.shares) ≤ totalShares (shareRemove u st.shares) := by
      have := totalShares_remove w (shareRemove_nodup u hinv.nodup); omega
    have hsw : shareLookup w (shareRemove u st.shares) = shareLookup w st.shares :=
      shareLookup_remove_other hne st.shares
    rw [hsw] at hle_w
    by_cases hremZero : totalShares (shareRemove u st.shares) = 0
    · have hwZero : shareLookup w st.shares = 0 := by omega
      simp [cpmmEntitlement, cpmmNext, cpmmEntSol, cpmmEntTok, hwZero, hsw, proRata]
    · have hlt : shareLookup u st.shares < totalShares st.shares := by omega
      have htot' : totalShares (shareRemove u st.shares) = totalShares st.shares - shareLookup u st.shares := by omega
      simp only [cpmmEntitlement, cpmmNext, cpmmEntSol, cpmmEntTok, hsw, htot']
      exact ⟨cpmm_floor_monotone hlt, cpmm_floor_monotone hlt⟩

/-- Negative regression: once LP `u` burns all their shares, a second burn pays 0 and is refused. -/
#tooth tooth_cpmm_second_burn_refused :
    ∀ {Holder : Type} [DecidableEq Holder] (st : CpmmState Holder) (u : Holder),
      cpmmEntSol (cpmmNext st u) u + cpmmEntTok (cpmmNext st u) u = 0 := by
  intro Holder _ st u
  simp [cpmmNext, cpmmEntSol, cpmmEntTok, shareLookup_remove_self, proRata]

/-! ## Concrete worked examples & non-vacuity witnesses -/

/-- Worked two-LP CPMM frozen pool with indivisible reserves `(1_000_001 lamports, 500_003 tokens)`
and shares `(Alice ↦ 1, Bob ↦ 2)`:
* Alice exits first: `(333_333, 166_667)`
* Bob exits second: `(666_668, 333_336)` — strictly ≥ Bob's initial quote `(666_667, 333_335)`!
* Sum equals `(1_000_001, 500_003)` (zero stranded dust in both SOL and bridged token)
* Second exit by either Alice or Bob pays `(0, 0)`. -/
theorem worked_cpmm_two_lps_zero_dust :
    let s0 : CpmmState Nat := ⟨1000001, 500003, [(1, 1), (2, 2)]⟩
    let aSol := cpmmEntSol s0 1
    let aTok := cpmmEntTok s0 1
    let s1 := cpmmNext s0 1
    let bSol := cpmmEntSol s1 2
    let bTok := cpmmEntTok s1 2
    let s2 := cpmmNext s1 2
    aSol = 333333 ∧ aTok = 166667 ∧
    bSol = 666668 ∧ bTok = 333336 ∧
    cpmmEntSol s0 2 ≤ bSol ∧ cpmmEntTok s0 2 ≤ bTok ∧
    aSol + bSol = 1000001 ∧ aTok + bTok = 500003 ∧
    s2.remSol = 0 ∧ s2.remTok = 0 ∧
    cpmmEntSol s2 1 + cpmmEntTok s2 1 = 0 ∧
    cpmmEntSol s2 2 + cpmmEntTok s2 2 = 0 := by
  decide

/-- Worked four-entry `MapProgram` exit in both SOL and bridged token, draining to exact zero
remainder and refusing a second attempt by any of the four entries. -/
theorem worked_four_programs_leave :
    let m0 : MapState Nat := ⟨[(1, 1000, 50), (2, 2000, 120), (3, 3500, 300), (4, 500, 30)], 7000, 500⟩
    let m1 := mapNext m0 1
    let m2 := mapNext m1 2
    let m3 := mapNext m2 3
    let m4 := mapNext m3 4
    mapLookup 1 m0.entries = (1000, 50) ∧
    mapLookup 2 m1.entries = (2000, 120) ∧
    mapLookup 3 m2.entries = (3500, 300) ∧
    mapLookup 4 m3.entries = (500, 30) ∧
    m4.remSol = 0 ∧ m4.remTok = 0 ∧
    mapLookup 1 m4.entries = (0, 0) ∧
    mapLookup 2 m4.entries = (0, 0) ∧
    mapLookup 3 m4.entries = (0, 0) ∧
    mapLookup 4 m4.entries = (0, 0) := by
  decide

/-- **Non-vacuity witness for `residual_holder_can_still_leave` after NONZERO prior payouts**:
after Alice (`u = 1`) has ALREADY exited the CPMM pool and been paid `(333_333 SOL, 166_667 tok)`
into `v.paid` (so `outAsset native v.paid (slotOf k) = 333_333 > 0` and
`outAsset asset v.paid (slotOf k) = 166_667 > 0`), Bob (`u = 2`) still executes
`MultiMoves7.programLeg` via `residual_holder_can_still_leave` and receives
`(666_668 SOL, 333_336 tok)` to `bobTo`, advancing `v'.prog k` to nonce `2` with zero dust left! -/
theorem worked_residual_after_nonzero_prior_exit
    {M : Type} {H : Comp} {Q : Asked} {N : Native M}
    {Says : Dg → (Nat → Word) → Prop} {signed : Dg → Prop}
    {vault k terms mint aliceTo bobTo : Dg} {dec : Word} {l : List Dg}
    {asset : Asset} (ha : fromL1 asset = true)
    {s : L2State} (g : Good s) (wState : StateIn H Q s)
    {e : Key × Account} (he : e ∈ s.accounts) (hplace : slot e.1 = slotOf k)
    (hsol : 1000001 ≤ heldAsset native e.2) (htok : 500003 ≤ heldAsset asset e.2)
    {commit : CpmmState Nat → Dg} {txOfLeg : CpmmState Nat → Nat → Word → Dg} {legSlot : Word → Word}
    {v : MultiVault7 Nat} (kv : MultiKept s v) (backed : MultiBacked v s)
    (P : PreservesOthers H Q N (cpmmEntitlement commit (fun u => if u = 1 then aliceTo else bobTo) txOfLeg legSlot)
      Says signed vault v.root k terms mint dec l asset (CpmmInv asset))
    (htracked : v.prog k = some ⟨terms, l, mint, dec, commit (cpmmNext ⟨1000001, 500003, [(1, 1), (2, 2)]⟩ 1),
      1#64, 333333, 166667, 666668, 333336, asset⟩)
    (hpaidSol : outAsset native v.paid (slotOf k) = 333333)
    (hpaidTok : outAsset asset v.paid (slotOf k) = 166667)
    (hfresh3 : 3 ∉ v.paid.map (·.id)) (hfresh4 : 4 ∉ v.paid.map (·.id)) :
    let s0 : CpmmState Nat := ⟨1000001, 500003, [(1, 1), (2, 2)]⟩
    let s1 := cpmmNext s0 1
    let leg := (cpmmEntitlement commit (fun u => if u = 1 then aliceTo else bobTo) txOfLeg legSlot).makeLeg s1 2 1#64
    let v' : MultiVault7 Nat := { v with
      paid := legPaidItems 3 4 k asset leg ++ v.paid,
      reserve := debitSolTok v.reserve asset leg.paySol leg.payTok,
      prog := fun k' =>
        if k' = k then
          some ⟨terms, l, mint, dec, leg.after, 2#64, 1000001, 500003, 0, 0, asset⟩
        else v.prog k' }
    0 < outAsset native v.paid (slotOf k) ∧
    0 < outAsset asset v.paid (slotOf k) ∧
    MultiMoves7 H Q N Says signed vault s v v' ∧
    ⟨3, slotOf k, native, bobTo, 666668⟩ ∈ v'.paid ∧
    ⟨4, slotOf k, asset, bobTo, 333336⟩ ∈ v'.paid := by
  let s0 : CpmmState Nat := ⟨1000001, 500003, [(1, 1), (2, 2)]⟩
  let toOf : Nat → Dg := fun u => if u = 1 then aliceTo else bobTo
  let E := cpmmEntitlement commit toOf txOfLeg legSlot
  have hne : asset ≠ 0#64 := ne_native_of_fromL1 ha
  have hinv0 : CpmmInv asset s0 :=
    ⟨by decide, by dsimp [s0]; rw [lim_eq]; omega, by dsimp [s0]; rw [lim_eq]; omega, fun h => absurd h hne⟩
  have hpos1 : 0 < E.entSol s0 1 + E.entTok s0 1 := by dsimp [E, cpmmEntitlement]; decide
  have ⟨hb1, ha1, hn1, hps1, hpt1, hstep1⟩ := P.step_valid s0 1 0#64 hinv0 hpos1
  have hinv1 : CpmmInv asset (cpmmNext s0 1) := P.inv_preserved s0 1 hinv0 hpos1
  let g1 := E.makeLeg s0 1 0#64
  have hg1Sol : g1.paySol = 333333 := by dsimp [g1, E, cpmmEntitlement]; decide
  have hg1Tok : g1.payTok = 166667 := by dsimp [g1, E, cpmmEntitlement]; decide
  have hch1 : ProgramChain H Q N Says signed vault v.root k terms mint dec l asset
      (E.commit s0) 0#64 (E.remSol s0) (E.remTok s0)
      (E.commit (cpmmNext s0 1)) 1#64 333333 166667 [g1] := by
    have h := ProgramChain.cons (ProgramChain.nil (H := H) (Q := Q) (N := N) (Says := Says)
      (signed := signed) (vault := vault) (root := v.root) (k := k) (terms := terms)
      (mint := mint) (dec := dec) (l := l) (asset := asset) (cm₀ := E.commit s0) (nonce₀ := 0#64)
      (lam₀ := E.remSol s0) (tok₀ := E.remTok s0)) g1 hb1 hn1 hstep1
      (by show 0 + g1.paySol ≤ 1000001; omega)
      (by show 0 + g1.payTok ≤ 500003; omega)
    rw [ha1, hg1Sol, hg1Tok, Nat.zero_add, Nat.zero_add] at h
    exact h
  have hrem1Sol : E.remSol (cpmmNext s0 1) = 666668 := by dsimp [E, cpmmEntitlement, s0]; decide
  have hrem1Tok : E.remTok (cpmmNext s0 1) = 333336 := by dsimp [E, cpmmEntitlement, s0]; decide
  have htr : v.prog k = some ⟨terms, l, mint, dec, E.commit (cpmmNext s0 1), 1#64, 333333, 166667,
      E.remSol (cpmmNext s0 1), E.remTok (cpmmNext s0 1), asset⟩ := by
    rw [hrem1Sol, hrem1Tok]
    exact htracked
  have hres := residual_holder_can_still_leave g wState kv backed P he hplace (.inr ha)
    (st₀ := s0) hinv1 hsol htok
    (by dsimp [E, cpmmEntitlement, s0]; decide)
    (by dsimp [E, cpmmEntitlement, s0]; decide)
    hch1 htr (Nat.le_of_eq hpaidSol)
    (Nat.le_of_eq hpaidTok) (u := 2)
    (by dsimp [E, cpmmEntitlement, s0]; decide)
    (by dsimp [E, cpmmEntitlement, s0]; decide)
    (by dsimp [E, cpmmEntitlement, s0]; decide)
    3 4 hfresh3 hfresh4 (by decide)
  have hlegSol : (E.makeLeg (cpmmNext s0 1) 2 1#64).paySol = 666668 := by
    dsimp [E, cpmmEntitlement, s0]; decide
  have hlegTok : (E.makeLeg (cpmmNext s0 1) 2 1#64).payTok = 333336 := by
    dsimp [E, cpmmEntitlement, s0]; decide
  have hlegTo : (E.makeLeg (cpmmNext s0 1) 2 1#64).to = bobTo := rfl
  have hm := hres.2.2.2.1
  have hp1 := hres.2.2.2.2.2.2.1 (by dsimp [cpmmEntitlement]; decide)
  have hp2 := hres.2.2.2.2.2.2.2 (by dsimp [cpmmEntitlement]; decide)
  change MultiMoves7 H Q N Says signed vault s v
      { v with
        paid := legPaidItems 3 4 k asset (E.makeLeg (cpmmNext s0 1) 2 1#64) ++ v.paid,
        reserve := debitSolTok v.reserve asset (E.makeLeg (cpmmNext s0 1) 2 1#64).paySol
          (E.makeLeg (cpmmNext s0 1) 2 1#64).payTok,
        prog := fun k' =>
          if k' = k then
            some ⟨terms, l, mint, dec, (E.makeLeg (cpmmNext s0 1) 2 1#64).after, 1#64 + 1#64,
                  333333 + (E.makeLeg (cpmmNext s0 1) 2 1#64).paySol,
                  166667 + (E.makeLeg (cpmmNext s0 1) 2 1#64).payTok,
                  E.remSol (cpmmNext s0 1) - (E.makeLeg (cpmmNext s0 1) 2 1#64).paySol,
                  E.remTok (cpmmNext s0 1) - (E.makeLeg (cpmmNext s0 1) 2 1#64).payTok, asset⟩
          else v.prog k' } at hm
  rw [hrem1Sol, hrem1Tok, hlegSol, hlegTok] at hm
  have h1p1 : (1#64 : Word) + 1#64 = 2#64 := by decide
  rw [h1p1] at hm
  refine ⟨by omega, by omega, hm, ?_, ?_⟩
  · change (MultiPaid.mk 3 (slotOf k) native (E.makeLeg (cpmmNext s0 1) 2 1#64).to
      (E.makeLeg (cpmmNext s0 1) 2 1#64).paySol) ∈ _ at hp1
    rw [hlegTo, hlegSol] at hp1
    exact hp1
  · change (MultiPaid.mk 4 (slotOf k) asset (E.makeLeg (cpmmNext s0 1) 2 1#64).to
      (E.makeLeg (cpmmNext s0 1) 2 1#64).payTok) ∈ _ at hp2
    rw [hlegTo, hlegTok] at hp2
    exact hp2

/-- Concrete producer for `ActiveSeq` on the two-LP CPMM pool `[1, 2]`. -/
theorem activeSeq_worked_cpmm (commit : CpmmState Nat → Dg) (toOf : Nat → Dg)
    (txOfLeg : CpmmState Nat → Nat → Word → Dg) (legSlot : Word → Word) :
    ActiveSeq (cpmmEntitlement commit toOf txOfLeg legSlot) ⟨1000001, 500003, [(1, 1), (2, 2)]⟩ [1, 2] := by
  refine ⟨by dsimp [cpmmEntitlement]; decide, by dsimp [cpmmEntitlement]; decide, trivial⟩

end CpmmLp

#assert_std_axioms
  boundLegTag_disjoint_from_settle
  tooth_bound_leg_tag_rejected_by_settle
  txOfIn_nil
  txOf_direct_inj
  direct_sol_recipient_bound
  direct_tok_recipient_bound
  direct_recipient_bound
  tooth_wrong_recipient_refused
  programStep_of_bound_leg
  ProgramChain.bounded
  ProgramChain.sums
  ProgramChain.nonce_eq
  ProgramChain.leg_nonces_lt
  ProgramChain.nonce_fresh
  ProgramChain.nonces_nodup
  tooth_program_chain_refuses_repeat_nonce
  tooth_program_chain_refuses_zero_noop
  tooth_program_chain_refuses_overdraw
  heldAsset_native
  heldAsset_int
  outOfAsset_stays
  paidOutAsset_eq_outOfAsset
  multiRoom_initial
  multiBacked_empty
  programLeg_no_fork
  multiKept_step
  frozen_vault_covers_every_item_asset
  multi_whoever_was_not_paid_can_be
  activeSeq_worked_cpmm
  PreservesOthers.after_exits
  residual_holder_can_still_leave
  map_preserves_others
  tooth_map_second_exit_refused
  proRata_le_reserve
  cpmm_floor_monotone
  cpmm_last_lp_takes_all
  cpmm_preserves_others
  tooth_cpmm_second_burn_refused
  worked_cpmm_two_lps_zero_dust
  worked_four_programs_leave
  worked_residual_after_nonzero_prior_exit

end PanZk.Zkvm.FrozenProgram
