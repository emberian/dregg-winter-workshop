-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FrozenVaultItems
import PanZk.Zkvm.SolanaSquaredBook.Reserve

/-!
# Bridged tokens leave a frozen vault with per-asset conservation

`Reserve.tokens_covered` proves for live batches that no more tokens of a registered L1 mint
(`fromL1 a = true`) ever leave the ledger than entered it. Here we extend frozen-vault
conservation and liveness (`FrozenVaultItems`, `WindOut`, `ShieldedFrozenExit`) to every bridged
asset `a`:

* **Plain / bare SVM accounts** holding a bridged token leave whole on the address's signature;
* **Accounts under Ed25519 or one-time keys** leave whole on `KeySigns` over the exact same
  `consentFor H vault k to` message as SOL, so a one-time key never signs two distinct messages
  to withdraw both SOL and its bridged token to `to`;
* **Private notes** of a bridged asset leave whole under their nullifiers (`FrozenEscape.noteCircuit`
  with public `asset = noteAsset a`), with per-asset note-pot conservation (`StandsAsset`,
  `a_token_note_leaves_whole`);
* **Unique mint resolution**: opening `l1Key a` in the frozen state's registry uniquely binds
  `a` to one Solana mint and one decimals byte (`one_mint_per_bridged_asset`, from
  `Commit.one_entry_an_asset`);
* **Per-asset reserve conservation** (`frozen_token_vault_covers_every_item`): for every bridged
  asset `a`, after any sequence of proved live batches (`Reserve.Batches`) and any sequence of
  frozen escapes (`TokenLeft`), no account pays more of `a` than it holds, paid frozen escapes
  plus remaining account holdings equal `supply s a`, and together with settled exits never
  exceed total deposits `paidIn`;
* **Liveness & replay refusal** (`whoever_was_not_paid_tokens_can_be`,
  `no_token_item_is_paid_twice`, `tooth_second_token_escape_refused`): every unpaid holder can
  leave in any order, and a second try for the same item identifier is refused.
-/

namespace PanZk.Zkvm.FrozenTokenItems

open PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Book
open PanZk.Pool.NoteLedger (Notes Input Good Break consume_ok)
open PanZk.Pool.PoolSpend (TraceCollision)
open PanZk.Pool.FlowKeeperSettle (Market)
open PanZk.Pool.FrozenEscape (legCircuit legPublics legNote leg_is_the_fill keeper_has_no_key)
open PanZk.Zkvm.ShieldedPublicLiquidity (noteAsset)
open PanZk.Zkvm.ShieldedFlowFrozenExit (Waits)
open PanZk.Zkvm.FrozenVaultItems (Unread)
open PanZk.Zkvm.PrivateL3 (paidIn)

set_option autoImplicit false

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg}

/-! ## Per-asset balances and registry openings -/

/-- The balance of bridged asset `a` in an account's `holds`. -/
def tok (a : Asset) (acc : Account) : Nat := (net acc.holds a).toNat

/-- The balance of asset `a` read directly from an encoded six-block record (`enc`). -/
def tokOf (a : Asset) : List Dg → Nat
  | [_, _, m, _, _, pt] =>
    if m.a = 2#64 then (if m.c = a then m.d.toNat else 0)
    else if m.a = tagPlain ∨ m.a = tagFloor then (if pt.a = 2#64 ∧ pt.c = a then pt.d.toNat else 0)
    else 0
  | _ => 0

theorem lim_word_int {n : Nat} (h : n < lim) : (BitVec.ofInt 64 (n : Int)).toNat = n := by
  have hlt : n < 2 ^ 64 := by unfold lim at h; omega
  rw [BitVec.toNat_ofInt]
  have hmod : (n : Int) % (2 ^ 64 : Nat) = (n : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg n) (by omega)
  rw [hmod, Int.toNat_natCast]

theorem tok_nonneg {acc : Account} (g : GoodAcc acc) {a : Asset} (l1 : fromL1 a = true)
    (mint : ∀ n b m d, acc = .mint n b m d → fromL1 b = false) : 0 ≤ net acc.holds a := by
  have ne : native ≠ a := (ne_native_of_fromL1 l1).symm
  cases g with
  | svm l x => simp [Account.holds, net, ne]
  | token l b n x => simp only [Account.holds, net, ite_eq_right ne]; split <;> omega
  | mint l b n x =>
    have hb : b ≠ a := fun q => by
      have hf := mint l b n x rfl
      rw [q, l1] at hf; cases hf
    simp [Account.holds, net, ne, hb]
  | vk v h => exact net_nonneg_of_solvent (solvent_of_good h.port)

theorem tok_int {acc : Account} (g : GoodAcc acc) {a : Asset} (l1 : fromL1 a = true)
    (mint : ∀ n b m d, acc = .mint n b m d → fromL1 b = false) :
    (tok a acc : Int) = net acc.holds a :=
  Int.toNat_of_nonneg (tok_nonneg g l1 mint)

/-- For every valid account and bridged asset `a`, `tokOf a (enc k acc)` equals `tok a acc`. -/
theorem tokOf_enc {k : Key} {acc : Account} (g : GoodAcc acc) {a : Asset} (l1 : fromL1 a = true)
    (mint : ∀ n b m d, acc = .mint n b m d → fromL1 b = false) :
    tokOf a (enc k acc) = tok a acc := by
  have ne : native ≠ a := (ne_native_of_fromL1 l1).symm
  cases g with
  | svm l x _ =>
    have h1 : ¬ ((1#64 : Word) = tagPlain ∨ (1#64 : Word) = tagFloor) := by decide
    simp [tokOf, enc, h1, tok, Account.holds, net, ne]
  | token l b n x _ _ hn =>
    simp only [tokOf, enc, ite_true, tok, Account.holds, net, ite_eq_right ne]
    by_cases h : b = a
    · subst h; simp [lim_word hn]
    · simp [h]
  | mint l b n x =>
    have hb : b ≠ a := fun q => by
      have hf := mint l b n x rfl
      rw [q, l1] at hf; cases hf
    have htag : ¬ ((3#64 : Word) = 2#64) ∧ ¬ ((3#64 : Word) = tagPlain ∨ (3#64 : Word) = tagFloor) := by decide
    simp [tokOf, enc, htag.1, htag.2, tok, Account.holds, net, ne, hb]
  | vk v gv =>
    have htag : ∀ b : Bool, ¬ ((if b then tagFloor else tagPlain) = 2#64) ∧
        ((if b then tagFloor else tagPlain) = tagPlain ∨ (if b then tagFloor else tagPlain) = tagFloor) := by decide
    simp only [tokOf, enc, ite_eq_right (htag v.floor.isSome).1, ite_eq_left (htag v.floor.isSome).2, tok, Account.holds]
    have hp := gv.port
    generalize v.port = p at hp
    cases hp with
    | none => simp [portW, net, Dg.zero]
    | one n _ => simp [portW, net, ne]
    | two n b m _ _ hm =>
      simp only [portW, true_and, net, ite_eq_right ne]
      by_cases h : b = a
      · subst h; simp only [ite_true, Int.zero_add, Int.add_zero, Int.toNat_natCast]; exact lim_word_int hm
      · simp [h]

/-- Opening of a bridged mint `(mint, kind)` for asset `a` in the state's registry under `root`. -/
def RegOpens (H : Comp) (Q : Asked) (root : Dg) (a : Asset) (mint : Dg) (kind : Word) : Prop :=
  ∃ (accTop reg y : Dg), fromL1 a = true ∧ a = mintAsset H kind mint ∧
    ChainIn H Q Dg.zero (bridgeOfL mint kind) ∧
    ChainIn H Q Dg.zero (bridgeL (bridgeOf H mint kind)) ∧
    FoundIn H Q (slotOf (l1Key a)) (chain H (bridgeL (bridgeOf H mint kind))) reg ∧
    ChainIn H Q Dg.zero [accTop, reg, y] ∧
    root = chain H [accTop, reg, y]

/-- **One mint per bridged asset under a frozen root.** Two registry openings for the same bridged
asset `a` under one root name the same Solana mint and decimals kind, or a hash collision occurred. -/
theorem one_mint_per_bridged_asset (nb : ¬ Broken H Q) {root : Dg} {a : Asset} {m₁ m₂ : Dg} {k₁ k₂ : Word}
    (h₁ : RegOpens H Q root a m₁ k₁) (h₂ : RegOpens H Q root a m₂ k₂) : m₁ = m₂ ∧ k₁ = k₂ := by
  obtain ⟨_, reg₁, _, _, ea₁, qb₁, ql₁, f₁, t₁, r₁⟩ := h₁
  obtain ⟨_, reg₂, _, _, ea₂, qb₂, ql₂, f₂, t₂, r₂⟩ := h₂
  have top := chain_eq nb t₁ t₂ (r₁.symm.trans r₂)
  simp only [List.cons.injEq] at top
  obtain ⟨_, rfl, _⟩ := top
  have v₁ : Val H Q (slotOf (l1Key a)) (chain H (bridgeL (bridgeOf H m₁ k₁))) := by
    rw [ea₁]; exact val_of rfl (by simp [bridgeL]) ql₁
  have v₂ : Val H Q (slotOf (l1Key a)) (chain H (bridgeL (bridgeOf H m₂ k₂))) := by
    rw [ea₂]; exact val_of rfl (by simp [bridgeL]) ql₂
  have leafEq := found_unique nb v₁ v₂ f₁ f₂
  have listEq := chain_eq nb ql₁ ql₂ leafEq
  simp only [bridgeL, List.cons.injEq, and_true] at listEq
  have bodyEq := chain_eq nb qb₁ qb₂ listEq.2
  simp only [bridgeOfL, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at bodyEq
  exact bodyEq

/-- A registered bridged mint opens under `rootOf H s`. -/
theorem reg_opens_state (nb : ¬ Broken H Q) {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    {mint : Dg} {kind : Word} (mem : bridgeReg (bridgeOf H mint kind) ∈ s.registry)
    (qb : ChainIn H Q Dg.zero (bridgeOfL mint kind)) :
    RegOpens H Q (rootOf H s) (mintAsset H kind mint) mint kind := by
  have ql : ChainIn H Q Dg.zero (bridgeL (bridgeOf H mint kind)) := by
    have h := w.registry.records _ mem
    rwa [regL_bridge] at h
  have hf : FoundIn H Q (slotOf (l1Key (mintAsset H kind mint)))
      (chain H (bridgeL (bridgeOf H mint kind))) (mapRoot H (setLeaf H s.registry)) := by
    have hleaf := setLeaf_of_mem (H := H) g.registry.slots mem
    rw [regNum_bridge, regL_bridge] at hleaf
    change setLeaf H s.registry (slotOf (l1Key (mintAsset H kind mint))) = chain H (bridgeL (bridgeOf H mint kind)) at hleaf
    have hval := val_of (H := H) (Q := Q) (k := l1Key (mintAsset H kind mint)) rfl (by simp [bridgeL]) ql
    have hfound := whole_found nb w.registry.tree (i := slotOf (l1Key (mintAsset H kind mint)))
      (by rw [hleaf]; exact hval.ne_zero nb)
    rwa [hleaf] at hfound
  refine ⟨nar (header (commit H) s).accountTreeRoot, mapRoot H (setLeaf H s.registry),
    ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩, mintAsset_fromL1 H kind mint, rfl, qb, ql, hf, ri.2, ?_⟩
  simp [rootOf, headerRoot, header, commit, nar_wide]

/-! ## Per-asset note & cleared-order goods-leg pot conservation -/

/-- An item leaving a bridged-token shielded pot: an unspent note by its nullifier, or the goods
leg (`goods = true`) of a cleared Flow order waiting in `Pending` (`SSQEPNDG`). -/
inductive TokenPotWithin where
  | note (nf : List Word)
  | leg (escrow : List Word)
  deriving DecidableEq

/-- A shielded pot's state for bridged asset `a`: items (notes + goods legs) that left and tokens paid. -/
structure TokenPotGone where
  items : List TokenPotWithin
  paid : Nat

/-- The goods payout (in the bridged asset) owed to a waiting cleared Flow order. -/
def waitsGoods (x : Waits) : Nat := (x.order.mint x.clear).2

/-- The goods of waiting Flow orders that have not yet left. -/
def owedGoods (m : Market) (G : TokenPotGone) : List Waits → Nat
  | [] => 0
  | x :: l => (if TokenPotWithin.leg (x.order.note m) ∈ G.items then 0 else waitsGoods x) + owedGoods m G l

theorem owedGoods_nothing_gone (m : Market) : ∀ W : List Waits, owedGoods m ⟨[], 0⟩ W = (W.map waitsGoods).sum
  | [] => rfl
  | x :: l => by simp [owedGoods, owedGoods_nothing_gone m l]

theorem owedGoods_note (m : Market) (G : TokenPotGone) (nf : List Word) (p : Nat) :
    ∀ W : List Waits, owedGoods m ⟨.note nf :: G.items, p⟩ W = owedGoods m G W
  | [] => rfl
  | x :: l => by simp [owedGoods, owedGoods_note m G nf p l]

theorem owedGoods_leg_other (m : Market) (G : TokenPotGone) (cm : List Word) (p : Nat) :
    ∀ W : List Waits, cm ∉ W.map (fun x => x.order.note m) →
      owedGoods m ⟨.leg cm :: G.items, p⟩ W = owedGoods m G W
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have e : ¬ x.order.note m = cm := fun e => h.1 e.symm
    simp [owedGoods, e, owedGoods_leg_other m G cm p l h.2]

theorem owedGoods_leg (m : Market) (G : TokenPotGone) (p : Nat) :
    ∀ {W : List Waits} {x : Waits}, (W.map fun x => x.order.note m).Nodup → x ∈ W →
      TokenPotWithin.leg (x.order.note m) ∉ G.items →
      owedGoods m ⟨.leg (x.order.note m) :: G.items, p⟩ W + waitsGoods x = owedGoods m G W
  | y :: l, x, once, h, new => by
    simp only [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.1 h with rfl | h
    · have r := owedGoods_leg_other m G (x.order.note m) p l once.1
      rw [owedGoods, owedGoods, ite_eq_left (List.mem_cons_self : TokenPotWithin.leg (x.order.note m) ∈ TokenPotWithin.leg (x.order.note m) :: G.items), ite_eq_right new, r]
      omega
    · have r := owedGoods_leg m G p once.2 h new
      have there := List.mem_map_of_mem (f := fun x : Waits => x.order.note m) h
      have e : ¬ y.order.note m = x.order.note m := by intro e; rw [e] at once; exact once.1 there
      simp only [owedGoods, List.mem_cons, TokenPotWithin.leg.injEq, e, false_or]; omega

/-- The notes & waiting goods ledger behind a frozen bridged-token pot of asset `a`. -/
structure StandsAsset (Q' : PanZk.Pool.NoteLedger.Asked) (d : Nat) (scope : List Word)
    (m : Market) (a : Asset) (L₀ : Notes) (W : List Waits) (port : Nat) (G : TokenPotGone) (L : Notes) : Prop where
  good : Good Q' d scope L
  made : L.made = L₀.made
  anchors : L.anchors = L₀.anchors
  spent : ∀ n, n ∈ L.spent ↔ TokenPotWithin.note n ∈ G.items ∨ n ∈ L₀.spent
  worth : L.live (noteAsset a) + owedGoods m G W + G.paid ≤ port

theorem standsAsset_at_freeze {Q' : PanZk.Pool.NoteLedger.Asked} {d : Nat} {scope : List Word}
    {m : Market} {a : Asset} {L₀ : Notes} {W : List Waits} {port : Nat} (g : Good Q' d scope L₀)
    (covered : L₀.live (noteAsset a) + (W.map waitsGoods).sum ≤ port) :
    StandsAsset Q' d scope m a L₀ W port ⟨[], 0⟩ L₀ :=
  ⟨g, rfl, rfl, fun _ => by simp, by rw [owedGoods_nothing_gone]; simpa using covered⟩

/-- **A bridged-token note leaves whole**, whatever left before. One proof of `FrozenEscape.noteCircuit`
with `asset = noteAsset a` pays its amount and preserves coverage for every remaining note and waiting goods leg of `a`. -/
theorem a_token_note_leaves_whole {Q' : PanZk.Pool.NoteLedger.Asked} {d : Nat} {scope : List Word}
    {m : Market} {a : Asset} {L₀ L : Notes} {W : List Waits} {port : Nat} {G : TokenPotGone}
    (b : StandsAsset Q' d scope m a L₀ W port G L)
    {x : Input d scope} (hx : x.Hashed Q') (asset : x.asset = noteAsset a)
    (known : x.anchor ∈ L₀.anchors) (unspent : x.nf ∉ L₀.spent) (here : TokenPotWithin.note x.nf ∉ G.items) :
    (G.paid + x.value.toNat ≤ port ∧
      StandsAsset Q' d scope m a L₀ W port ⟨.note x.nf :: G.items, G.paid + x.value.toNat⟩ (L.spend x)) ∨
    Break Q' d L₀.made x := by
  have fresh : x.nf ∉ L.spent := fun h => ((b.spent _).1 h).elim here unspent
  rcases consume_ok b.good x hx (b.anchors ▸ known) fresh with ⟨g, v⟩ | br
  rotate_left
  · exact .inr (b.made ▸ br)
  have v := v (noteAsset a)
  rw [asset] at v
  simp only [ite_true] at v
  have w := b.worth
  refine .inl ⟨by omega, g, b.made, b.anchors, fun n => ?_, ?_⟩
  · show n ∈ x.nf :: L.spent ↔ TokenPotWithin.note n ∈ TokenPotWithin.note x.nf :: G.items ∨ n ∈ L₀.spent
    simp only [List.mem_cons, TokenPotWithin.note.injEq, b.spent n, or_assoc]
  · rw [owedGoods_note]
    show (L.spend x).live (noteAsset a) + owedGoods m G W + (G.paid + x.value.toNat) ≤ port
    omega

/-- **A waiting cleared Flow order leaves with its bridged-token goods leg**, whoever left before.
One proof of `FrozenEscape.legCircuit` (`goods = true`) pays `(x.order.mint x.clear).2`, requires
`x.order.goodsOwner`'s spend key, and preserves coverage for every remaining note and goods leg. -/
theorem a_pending_order_leaves_with_its_goods {Q' : PanZk.Pool.NoteLedger.Asked} {d : Nat} {scope : List Word}
    {m : Market} (hm : m.Shaped) {a : Asset} {L₀ L : Notes} {W : List Waits} {port : Nat} {G : TokenPotGone}
    (b : StandsAsset Q' d scope m a L₀ W port G L)
    (once : (W.map fun x => x.order.note m).Nodup) {x : Waits} (waits : x ∈ W) (ho : x.order.Shaped)
    (here : TokenPotWithin.leg (x.order.note m) ∉ G.items)
    {out : Word} {binding : List Word} {w : Nat → Word}
    (sat : legCircuit.Sat (legPublics m x.clear (x.order.note m) true out binding) w) :
    (G.paid + out.toNat ≤ port ∧ out.toNat = waitsGoods x ∧
      StandsAsset Q' d scope m a L₀ W port ⟨.leg (x.order.note m) :: G.items, G.paid + out.toNat⟩ L ∧
      ∃ sk guard, sk.length = 4 ∧ guard.length = 4 ∧
        x.order.goodsOwner = PanZk.Pool.Pool5Spend.ownerRoot5 (PanZk.Pool.Pool5Spend.pkPrf5 sk) guard) ∨
    x.order.note m = PanZk.Pool.SwapClear.none4 ∨
    (∃ j : PanZk.Pool.FlowKeeperSettle.Order, TraceCollision (x.order.queries m ++ j.queries m)) ∨
    ∃ z : PanZk.Pool.FlowKeeperSettle.Opened, TraceCollision [z.query, (legNote m x.clear x.order true).query] := by
  rcases leg_is_the_fill (goods := true) hm ho sat with ⟨e, _, key⟩ | r
  rotate_left
  · exact .inr r
  have e : out.toNat = waitsGoods x := e
  have o := owedGoods_leg m G (G.paid + out.toNat) once waits here
  have w := b.worth
  refine .inl ⟨by omega, e, ⟨b.good, b.made, b.anchors, fun n => ?_, ?_⟩, key⟩
  · rw [b.spent n]; simp only [List.mem_cons, reduceCtorEq, false_or]
  · show L.live (noteAsset a) + owedGoods m ⟨.leg (x.order.note m) :: G.items, G.paid + out.toNat⟩ W + (G.paid + out.toNat) ≤ port
    omega

/-- Concrete refusal tooth: a keeper without the goods owner's key cannot prove a bridged goods leg. -/
#tooth tooth_a_goods_leg_without_its_key : ∀ {m : Market} {x : Waits} {out : Word} {binding : List Word} {w : Nat → Word},
    m.Shaped → x.order.Shaped →
    (∀ sk guard, x.order.goodsOwner ≠ PanZk.Pool.Pool5Spend.ownerRoot5 (PanZk.Pool.Pool5Spend.pkPrf5 sk) guard) →
    x.order.note m ≠ PanZk.Pool.SwapClear.none4 →
    legCircuit.Sat (legPublics m x.clear (x.order.note m) true out binding) w →
    (∃ j : PanZk.Pool.FlowKeeperSettle.Order, TraceCollision (x.order.queries m ++ j.queries m)) ∨
      ∃ z : PanZk.Pool.FlowKeeperSettle.Opened, TraceCollision [z.query, (legNote m x.clear x.order true).query] := by
  intro m x out binding w hm ho nokey live sat
  exact keeper_has_no_key (goods := true) hm ho nokey live sat

/-! ## What holders show for bridged tokens -/

/-- What `EscapeBridged` asks before writing a receipt for `n` units of bridged asset `a`:
* `itself`: a plain bare SVM token account signed by its own address;
* `unmade`: an unmade keyed account (deposited before its first L2 tx) holding a bare SVM token
  balance at its derived address, authorized by `KeySigns` over `consentFor H vault k to`;
* `whole`: a made keyed account (`tagPlain` or `tagFloor`) authorized by `KeySigns` (Ed25519 OR
  last one-time key) over the exact same `consentFor H vault k to` message as SOL! -/
inductive TokenShows (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (signed : Dg → Prop) :
    List Dg → Asset → Dg → Nat → Prop where
  | itself (k d to : Dg) (l a m : Word) (empty : d = emptyData) (sig : signed k) :
      TokenShows H Q N vault signed [k, d, ⟨2#64, l, a, m⟩, Dg.zero, Dg.zero, Dg.zero] a to m.toNat
  | unmade (k d x fl cm to : Dg) (floored : Bool) (number l a m : Word) (empty : d = emptyData)
      (plain : floored = false → fl = Dg.zero)
      (addr : k = chain H [x, fl, cm, ⟨if floored then tagFloor else tagPlain, number, 0#64, 0#64⟩])
      (signs : KeySigns H Q N x (consentFor H vault k to)) :
      TokenShows H Q N vault signed [k, d, ⟨2#64, l, a, m⟩, Dg.zero, Dg.zero, Dg.zero] a to m.toNat
  | whole (k x m fl cm to : Dg) (l a n : Word) (tag : Keyed m)
      (signs : KeySigns H Q N x (consentFor H vault k to)) :
      TokenShows H Q N vault signed [k, x, m, fl, cm, ⟨2#64, l, a, n⟩] a to n.toNat

/-- A shielded pot holding bridged-token notes and cleared Flow goods legs of asset `a`. -/
structure TokenPot where
  key : Dg
  asset : Asset
  port : Nat
  scope : List Word
  market : Market
  notes : Notes
  waits : List Waits

structure TokenPot.In (H : Comp) (Q : Asked) (N : Native M) (holds : Dg → Prop)
    (Q' : PanZk.Pool.NoteLedger.Asked) (d : Nat) (s : L2State) (P : TokenPot) : Prop where
  l1 : fromL1 P.asset = true
  there : ∃ e ∈ s.accounts, nar e.1 = P.key ∧ ∃ w, e.2 = .vk w ∧ tok P.asset e.2 = P.port ∧
    Unread H Q N (nar w.vk) ∧ ¬ holds (nar w.vk)
  good : Good Q' d P.scope P.notes
  covered : P.notes.live (noteAsset P.asset) + (P.waits.map waitsGoods).sum ≤ P.port
  market : P.market.Shaped
  shaped : ∀ x ∈ P.waits, x.order.Shaped
  once : (P.waits.map fun x => x.order.note P.market).Nodup

/-- What `EscapeBridged.openTokenNote` + `certify` asks for `n` units of a bridged token in `P`:
either an unspent note of `noteAsset P.asset` or the goods leg (`goods = true`) of a cleared order. -/
inductive TokenPot.Pays (Q' : PanZk.Pool.NoteLedger.Asked) (d : Nat) (P : TokenPot) :
    TokenPotWithin → Nat → Prop where
  | note (x : Input d P.scope) (hashed : x.Hashed Q') (asset : x.asset = noteAsset P.asset)
      (known : x.anchor ∈ P.notes.anchors) (unspent : x.nf ∉ P.notes.spent) :
      TokenPot.Pays Q' d P (.note x.nf) x.value.toNat
  | leg (x : Waits) (waits : x ∈ P.waits) (out : Word) (binding : List Word) (w : Nat → Word)
      (sat : legCircuit.Sat (legPublics P.market x.clear (x.order.note P.market) true out binding) w) :
      TokenPot.Pays Q' d P (.leg (x.order.note P.market)) out.toNat

def TokenPot.Broken (Q' : PanZk.Pool.NoteLedger.Asked) (d : Nat) (P : TokenPot) : Prop :=
  (∃ x : Input d P.scope, Break Q' d P.notes.made x) ∨
  ∃ x ∈ P.waits, x.order.note P.market = PanZk.Pool.SwapClear.none4 ∨
    (∃ j : PanZk.Pool.FlowKeeperSettle.Order, TraceCollision (x.order.queries P.market ++ j.queries P.market)) ∨
    ∃ z : PanZk.Pool.FlowKeeperSettle.Opened, TraceCollision [z.query, (legNote P.market x.clear x.order true).query]

/-- An item that leaves with a bridged token under its own replay identifier. -/
inductive TokenItem where
  | account (k : Dg) (a : Asset)
  | pot (k : Dg) (a : Asset) (i : TokenPotWithin)
  | share (name k : Dg) (a : Asset)
  deriving DecidableEq

def TokenItem.shared : TokenItem → Prop
  | .share _ _ _ => True
  | _ => False

def TokenItem.asset : TokenItem → Asset
  | .account _ a => a
  | .pot _ a _ => a
  | .share _ _ a => a

/-- One bridged-token payment of the frozen vault. -/
structure TokenPaid where
  item : TokenItem
  place : Nat
  mint : Dg
  kind : Word
  to : Dg
  n : Nat

def tokenPlaces (a : Asset) (l : List TokenPaid) : List (Nat × Nat) :=
  (l.filter fun p => p.item.asset == a).map fun p => (p.place, p.n)

def paidOutAsset (a : Asset) (l : List TokenPaid) : Nat :=
  ((l.filter fun p => p.item.asset == a).map (·.n)).sum

def outAsset (a : Asset) (l : List TokenPaid) (i : Nat) : Nat := out (tokenPlaces a l) i

theorem outAsset_cons (a : Asset) (p : TokenPaid) (l : List TokenPaid) (i : Nat) :
    outAsset a (p :: l) i = (if p.item.asset = a ∧ p.place = i then p.n else 0) + outAsset a l i := by
  unfold outAsset tokenPlaces
  rw [List.filter_cons]
  by_cases ha : p.item.asset = a
  · simp [ha, out]
  · have hb : (p.item.asset == a) = false := beq_false_of_ne ha
    simp [ha, hb]

theorem outAsset_cons_eq {a : Asset} {p : TokenPaid} {l : List TokenPaid} {i : Nat}
    (ha : p.item.asset = a) (hp : p.place = i) : outAsset a (p :: l) i = p.n + outAsset a l i := by
  rw [outAsset_cons, ite_eq_left ⟨ha, hp⟩]

theorem outAsset_cons_ne {a : Asset} {p : TokenPaid} {l : List TokenPaid} {i : Nat}
    (h : p.item.asset ≠ a ∨ p.place ≠ i) : outAsset a (p :: l) i = outAsset a l i := by
  have hc : ¬ (p.item.asset = a ∧ p.place = i) := fun ⟨q1, q2⟩ => h.elim (· q1) (· q2)
  rw [outAsset_cons, ite_eq_right hc, Nat.zero_add]

theorem paidOutAsset_cons (a : Asset) (p : TokenPaid) (l : List TokenPaid) :
    paidOutAsset a (p :: l) = (if p.item.asset = a then p.n else 0) + paidOutAsset a l := by
  unfold paidOutAsset
  rw [List.filter_cons]
  by_cases ha : p.item.asset = a
  · simp [ha]
  · have hb : (p.item.asset == a) = false := beq_false_of_ne ha
    simp [ha, hb]

/-- What left the ledger's accounts of asset `a`, and what remains. -/
def outOfAsset (a : Asset) : Ledger → List TokenPaid → Nat
  | [], _ => 0
  | e :: l, m => outAsset a m (slot e.1) + outOfAsset a l m

def staysAsset (a : Asset) : Ledger → List TokenPaid → Nat
  | [], _ => 0
  | e :: l, m => (tok a e.2 - outAsset a m (slot e.1)) + staysAsset a l m

theorem outOfAsset_staysAsset {a : Asset} (l1 : fromL1 a = true) {m : List TokenPaid} :
    ∀ {l : Ledger}, (∀ e ∈ l, GoodAcc e.2) →
      (∀ e ∈ l, ∀ n b c d, e.2 = .mint n b c d → fromL1 b = false) →
      (∀ e ∈ l, outAsset a m (slot e.1) ≤ tok a e.2) →
      ((outOfAsset a l m + staysAsset a l m : Nat) : Int) = net (SolanaSquared.held l) a
  | [], _, _, _ => rfl
  | e :: l, g, hm, h => by
    have ih := outOfAsset_staysAsset l1 (m := m) (fun x q => g x (List.mem_cons_of_mem _ q))
      (fun x q => hm x (List.mem_cons_of_mem _ q)) (fun x q => h x (List.mem_cons_of_mem _ q))
    have ht := tok_int (g e List.mem_cons_self) l1 (hm e List.mem_cons_self)
    have he := h e List.mem_cons_self
    show _ = net (e.2.holds ++ SolanaSquared.held l) a
    rw [net_append, ← ih, ← ht]
    simp only [outOfAsset, staysAsset]
    omega

theorem outOfAsset_nil (a : Asset) : ∀ l : Ledger, outOfAsset a l [] = 0
  | [] => rfl
  | _ :: l => by simp [outOfAsset, outAsset, tokenPlaces, out, outOfAsset_nil a l]

theorem outOfAsset_other {a : Asset} {p : TokenPaid} {m : List TokenPaid} :
    ∀ {l : Ledger}, (∀ e ∈ l, p.item.asset ≠ a ∨ slot e.1 ≠ p.place) → outOfAsset a l (p :: m) = outOfAsset a l m
  | [], _ => rfl
  | e :: l, h => by
    have he : ¬ (p.item.asset = a ∧ p.place = slot e.1) := by
      rcases h e List.mem_cons_self with h1 | h2
      · exact fun ⟨q, _⟩ => h1 q
      · exact fun ⟨_, q⟩ => h2 q.symm
    simp only [outOfAsset, outAsset_cons, he, ite_false, Nat.zero_add,
      outOfAsset_other fun x q => h x (List.mem_cons_of_mem _ q)]

theorem outOfAsset_cons {a : Asset} {e : Key × Account} {p : TokenPaid} {m : List TokenPaid} :
    ∀ {l : Ledger}, l.Pairwise (fun x y => slot x.1 ≠ slot y.1) → e ∈ l → p.item.asset = a → p.place = slot e.1 →
      outOfAsset a l (p :: m) = outOfAsset a l m + p.n
  | x :: l, pw, q, ha, hp => by
    obtain ⟨p₁, p₂⟩ := List.pairwise_cons.1 pw
    rcases List.mem_cons.1 q with rfl | q
    · simp only [outOfAsset, outAsset_cons, ha, hp, and_self, ite_true,
        outOfAsset_other (fun y hy => .inr (by rw [hp]; exact (p₁ y hy).symm))]; omega
    · have ne : ¬ (p.item.asset = a ∧ p.place = slot x.1) := fun ⟨_, eq⟩ => p₁ e q (eq.symm.trans hp)
      simp only [outOfAsset, outAsset_cons, ne, ite_false, Nat.zero_add, outOfAsset_cons p₂ q ha hp]; omega

theorem staysAsset_ge {a : Asset} {e : Key × Account} {m : List TokenPaid} :
    ∀ {l : Ledger}, e ∈ l → tok a e.2 - outAsset a m (slot e.1) ≤ staysAsset a l m
  | _ :: l, q => by
    rcases List.mem_cons.1 q with rfl | q
    · simp only [staysAsset]; omega
    · have := staysAsset_ge (a := a) (m := m) q; simp only [staysAsset]; omega

/-! ## What has a bridged-token receipt -/

variable {signed : Dg → Prop} {holds : Dg → Prop} {Q' : PanZk.Pool.NoteLedger.Asked} {d : Nat}
  {pots : List TokenPot} {root : Dg} {I : Type} {ident : TokenItem → I}

/-- What `EscapeBridged` checks before emitting an `EscapeStatementV3` receipt with `(mint, kind)`. -/
inductive TokenPays (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (signed : Dg → Prop)
    (holds : Dg → Prop) (Q' : PanZk.Pool.NoteLedger.Asked) (d : Nat) (pots : List TokenPot) (root : Dg) :
    TokenItem → Nat → Dg → Word → Dg → Nat → Prop where
  | account (k x m fl cm pt mint to : Dg) (a : Asset) (kind : Word) (n : Nat)
      (opens : Opens H Q root (slotOf k) [k, x, m, fl, cm, pt])
      (reg : RegOpens H Q root a mint kind)
      (shows_ : TokenShows H Q N vault signed [k, x, m, fl, cm, pt] a to n)
      (some_ : 0 < n) (fits : n ≤ tokOf a [k, x, m, fl, cm, pt]) :
      TokenPays H Q N vault signed holds Q' d pots root (.account k a) (slotOf k) mint kind to n
  | pot (P : TokenPot) (mem : P ∈ pots) (i : TokenPotWithin) (mint to : Dg) (kind : Word) (n : Nat)
      (reg : RegOpens H Q root P.asset mint kind)
      (pays : P.Pays Q' d i n) (some_ : 0 < n) :
      TokenPays H Q N vault signed holds Q' d pots root (.pot P.key P.asset i) (slotOf P.key) mint kind to n
  | share (i x m fl cm pt mint nm k to : Dg) (a : Asset) (kind : Word) (n : Nat)
      (inst : Opens H Q root (slotOf i) [i, x, m, fl, cm, pt]) (keyed : Keyed m) (holder : holds x)
      (reg : RegOpens H Q root a mint kind) (some_ : 0 < n) :
      TokenPays H Q N vault signed holds Q' d pots root (.share nm k a) (slotOf i) mint kind to n

/-- Per-asset room check for a holding account's share counter (`countAssetFor`). -/
def TokenRoom (H : Comp) (Q : Asked) (root : Dg) (l : List TokenPaid) (p : TokenPaid) : Prop :=
  ∀ R, Opens H Q root p.place R → outAsset p.item.asset l p.place + p.n ≤ tokOf p.item.asset R

/-- **The program's per-asset room check is enough**: comparing its count against the one opened
record's token balance suffices because no other record can open at `p.place` without breaking `H`. -/
theorem tokenRoom_of_count (nb : ¬ Broken H Q) {l : List TokenPaid} {p : TokenPaid} {R : List Dg}
    (shown : Opens H Q root p.place R)
    (count : outAsset p.item.asset l p.place + p.n ≤ tokOf p.item.asset R) :
    TokenRoom H Q root l p :=
  fun _ o => opened_unique nb o shown ▸ count

/-- Sequential bridged-token frozen escapes: each paid item has a fresh replay identity (`new`),
valid proof/authorization (`pays`), and per-asset room when drawn from a shared holding account (`room`). -/
inductive TokenLeft (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (signed : Dg → Prop)
    (holds : Dg → Prop) (Q' : PanZk.Pool.NoteLedger.Asked) (d : Nat) (pots : List TokenPot)
    (ident : TokenItem → I) (root : Dg) : List TokenPaid → Prop where
  | nil : TokenLeft H Q N vault signed holds Q' d pots ident root []
  | cons (p : TokenPaid) (l : List TokenPaid)
      (before : TokenLeft H Q N vault signed holds Q' d pots ident root l)
      (new : ident p.item ∉ l.map fun q => ident q.item)
      (pays : TokenPays H Q N vault signed holds Q' d pots root p.item p.place p.mint p.kind p.to p.n)
      (room : p.item.shared → TokenRoom H Q root l p) :
      TokenLeft H Q N vault signed holds Q' d pots ident root (p :: l)

/-- **A second try for any already-paid token item is refused.** -/
theorem no_token_item_is_paid_twice {l : List TokenPaid}
    (h : TokenLeft H Q N vault signed holds Q' d pots ident root l) :
    (l.map fun p => ident p.item).Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons p l _ new _ _ ih => exact List.nodup_cons.2 ⟨new, ih⟩

/-- Concrete refusal tooth: no sequence of frozen token escapes accepts a duplicate item identifier. -/
#tooth tooth_second_token_escape_refused :
    ∀ {p : TokenPaid} {l : List TokenPaid},
      ident p.item ∈ l.map (fun q => ident q.item) →
      ¬ TokenLeft H Q N vault signed holds Q' d pots ident root (p :: l) := by
  intro p l dup h
  cases h with
  | cons _ _ _ new => exact new dup

/-! ## Per-asset accounting behind the frozen state -/

def inTokenPot (k : Dg) (a : Asset) (p : TokenPaid) : Option TokenPotWithin :=
  match p.item with
  | .pot j b i => if j = k ∧ b = a then some i else none
  | _ => none

def tokenGone (k : Dg) (a : Asset) (l : List TokenPaid) : TokenPotGone :=
  ⟨l.filterMap (inTokenPot k a), outAsset a l (slotOf k)⟩

theorem tokenGone_elsewhere {k : Dg} {a : Asset} {p : TokenPaid} {l : List TokenPaid}
    (other : p.item.asset ≠ a ∨ p.place ≠ slotOf k) (no : inTokenPot k a p = none) :
    tokenGone k a (p :: l) = tokenGone k a l := by
  have hc : ¬ (p.item.asset = a ∧ p.place = slotOf k) := by
    rcases other with h1 | h2
    · exact fun ⟨q, _⟩ => h1 q
    · exact fun ⟨_, q⟩ => h2 q
  simp only [tokenGone, List.filterMap_cons, no, outAsset_cons, hc, ite_false, Nat.zero_add]

theorem a_token_pot_is_no_account_item {s : L2State} {P : TokenPot}
    (h : P.In H Q N holds Q' d s) {e : Key × Account} (here : e ∈ s.accounts) (key : nar e.1 = P.key)
    (slots : s.accounts.Pairwise fun x y => slot x.1 ≠ slot y.1) {a : Asset} {to : Dg} {n : Nat} :
    ¬ TokenShows H Q N vault signed (enc e.1 e.2) a to n := by
  obtain ⟨f, hf, kf, w, ew, -, unread, -⟩ := h.there
  obtain rfl := one_at_place slots hf here (by simp only [slot, kf, key])
  obtain ⟨m, fl, pt, r, keyed, -⟩ := keyed_vk f.1 w
  rw [ew, r]
  intro ts
  generalize hR : [nar f.1, nar w.vk, m, fl, nar w.commitment, pt] = R at ts
  cases ts with
  | itself _ _ _ _ _ _ _ =>
    simp only [List.cons.injEq] at hR
    have hm : m.a = 2#64 := by rw [hR.2.2.1]
    rcases keyed with t | t <;> rw [t] at hm <;> exact absurd hm (by decide)
  | unmade _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [List.cons.injEq] at hR
    have hm : m.a = 2#64 := by rw [hR.2.2.1]
    rcases keyed with t | t <;> rw [t] at hm <;> exact absurd hm (by decide)
  | whole _ _ _ _ _ _ _ _ _ _ signs =>
    simp only [List.cons.injEq] at hR
    rw [← hR.2.1] at signs
    obtain ⟨none_, tree, _⟩ := unread
    rcases signs with ⟨pk, e, made, _⟩ | ⟨ps, path, _, _, sig⟩
    · exact none_ _ made e
    · exact tree _ _ _ _ sig

theorem one_token_pot : ∀ {pots : List TokenPot}, (pots.map fun P => (P.key, P.asset)).Nodup →
    ∀ {P R : TokenPot}, P ∈ pots → R ∈ pots → P.key = R.key → P.asset = R.asset → P = R
  | _ :: _, k, P, R, hP, hR, ek, ea => by
    simp only [List.map_cons, List.nodup_cons] at k
    rcases List.mem_cons.1 hP with rfl | p <;> rcases List.mem_cons.1 hR with rfl | q
    · rfl
    · exact absurd (by rw [ek, ea]; exact List.mem_map_of_mem (f := fun X : TokenPot => (X.key, X.asset)) q) k.1
    · exact absurd (by rw [← ek, ← ea]; exact List.mem_map_of_mem (f := fun X : TokenPot => (X.key, X.asset)) p) k.1
    · exact one_token_pot k.2 p q ek ea

/-- What holds of every account and every bridged asset after payments `l`. -/
structure TokenFine (holds : Dg → Prop) (Q' : PanZk.Pool.NoteLedger.Asked) (d : Nat)
    (pots : List TokenPot) (s : L2State) (l : List TokenPaid) : Prop where
  cover : ∀ P ∈ pots, ∃ L, StandsAsset Q' d P.scope P.market P.asset P.notes P.waits P.port (tokenGone P.key P.asset l) L
  others : ∀ a, fromL1 a = true → ∀ e ∈ s.accounts,
    (∀ P ∈ pots, P.key ≠ nar e.1 ∨ P.asset ≠ a) →
    outAsset a l (slot e.1) = 0 ∨
    (TokenItem.account (nar e.1) a ∈ l.map (·.item) ∧ outAsset a l (slot e.1) ≤ tok a e.2) ∨
    ((∃ w, e.2 = .vk w ∧ holds (nar w.vk)) ∧ outAsset a l (slot e.1) ≤ tok a e.2)
  there : ∀ p ∈ l, ∃ e ∈ s.accounts, slot e.1 = p.place ∧ fromL1 p.item.asset = true

/-- **Every bridged-token escape draws solely from its own account's balance of that asset.** -/
theorem token_left_is_fine (nb : ¬ Broken H Q) {s : L2State} (g : Good s) (w : StateIn H Q s)
    (ri : RootIn H Q s) (r : root = rootOf H s) (hp : ∀ P ∈ pots, P.In H Q N holds Q' d s)
    (keys : (pots.map fun P => (P.key, P.asset)).Nodup) (apart : ∀ x, holds x → Unread H Q N x)
    {l : List TokenPaid} (h : TokenLeft H Q N vault signed holds Q' d pots ident root l) :
    TokenFine holds Q' d pots s l ∨ ∃ P ∈ pots, P.Broken Q' d := by
  induction h with
  | nil =>
    exact .inl ⟨fun P m => ⟨_, standsAsset_at_freeze (hp P m).good (hp P m).covered⟩,
      fun _ _ _ _ _ => .inl rfl, fun p m => by cases m⟩
  | cons p l _ new pays room ih =>
    rcases ih with f | br
    rotate_left; · exact .inr br
    have newItem : p.item ∉ l.map (·.item) := fun m => new (by
      obtain ⟨q, hq, e⟩ := List.mem_map.1 m; exact List.mem_map.2 ⟨q, hq, by rw [e]⟩)
    obtain ⟨item, place, mint, kind, to, n⟩ := p
    cases pays with
    | account k x m fl cm pt _ _ a _ _ opens reg shows_ some_ fits =>
      obtain ⟨e, he, ps, eq⟩ := opens_state nb g.ledger w.ledger ri (r ▸ opens)
      have ke : nar e.1 = k := slotOf_inj ps
      have hl1 : fromL1 a = true := reg.choose_spec.choose_spec.choose_spec.1
      have hfit : n ≤ tok a e.2 := by
        rw [← eq, tokOf_enc (g.ledger.accounts e he) hl1 (fun n b c d h => (w.mints e he n b c d h).1.2)] at fits
        exact fits
      refine .inl ⟨fun P mP => ?_, fun b hb f' hf' noP => ?_, fun q mq => ?_⟩
      · have hne : P.key ≠ nar e.1 := fun eqk =>
          a_token_pot_is_no_account_item (hp P mP) he eqk.symm g.ledger.slots (eq ▸ shows_)
        have htg : tokenGone P.key P.asset (⟨.account k a, slotOf k, mint, kind, to, n⟩ :: l) = tokenGone P.key P.asset l :=
          tokenGone_elsewhere (.inr fun e' => hne (slotOf_inj (e'.symm.trans ps.symm))) rfl
        show ∃ L, StandsAsset Q' d P.scope P.market P.asset P.notes P.waits P.port
          (tokenGone P.key P.asset (⟨.account k a, slotOf k, mint, kind, to, n⟩ :: l)) L
        rw [htg]
        exact f.cover P mP
      · by_cases hsame : b = a ∧ slot e.1 = slot f'.1
        · obtain ⟨rfl, es⟩ := hsame
          obtain rfl := one_at_place g.ledger.slots he hf' es
          right; left
          have notHeld : ∀ vk', e.2 = .vk vk' → ¬ holds (nar vk'.vk) := fun vk' evk hhd => by
            obtain ⟨m', fl', pt', er, keyed', -⟩ := keyed_vk e.1 vk'
            rw [evk, er] at eq
            have sh : TokenShows H Q N vault signed [nar e.1, nar vk'.vk, m', fl', nar vk'.commitment, pt'] b to n := eq ▸ shows_
            generalize hR : [nar e.1, nar vk'.vk, m', fl', nar vk'.commitment, pt'] = R at sh
            cases sh with
            | itself _ _ _ _ _ _ _ =>
              simp only [List.cons.injEq] at hR
              have hm : m'.a = 2#64 := by rw [hR.2.2.1]
              rcases keyed' with t | t <;> rw [t] at hm <;> exact absurd hm (by decide)
            | unmade _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
              simp only [List.cons.injEq] at hR
              have hm : m'.a = 2#64 := by rw [hR.2.2.1]
              rcases keyed' with t | t <;> rw [t] at hm <;> exact absurd hm (by decide)
            | whole _ _ _ _ _ _ _ _ _ _ signs =>
              simp only [List.cons.injEq] at hR
              rw [← hR.2.1] at signs
              obtain ⟨none_, tree, _⟩ := apart _ hhd
              rcases signs with ⟨pk, epk, made, _⟩ | ⟨ps', path', _, _, sig⟩
              · exact none_ _ made epk
              · exact tree _ _ _ _ sig
          rcases f.others b hb e he noP with z | z | ⟨⟨vk', evk, hhd⟩, -⟩
          · refine ⟨by rw [ke]; exact List.mem_cons_self, ?_⟩
            have ho : outAsset b (⟨.account k b, slotOf k, mint, kind, to, n⟩ :: l) (slot e.1) = n + outAsset b l (slot e.1) :=
              outAsset_cons_eq rfl ps.symm
            change outAsset b (⟨.account k b, slotOf k, mint, kind, to, n⟩ :: l) (slot e.1) ≤ tok b e.2
            rw [ho, z, Nat.add_zero]; exact hfit
          · exact absurd (ke ▸ z.1) newItem
          · exact absurd hhd (notHeld vk' evk)
        · have hne : a ≠ b ∨ slotOf k ≠ slot f'.1 := by
            by_cases ha : a = b
            · exact .inr fun eq => hsame ⟨ha.symm, ps.trans eq⟩
            · exact .inl ha
          have ho : outAsset b (⟨.account k a, slotOf k, mint, kind, to, n⟩ :: l) (slot f'.1) = outAsset b l (slot f'.1) :=
            outAsset_cons_ne hne
          have hrest := (f.others b hb f' hf' noP).imp id (Or.imp (fun z => And.intro (List.mem_cons_of_mem (TokenItem.account k a) z.1) z.2) id)
          rw [← ho] at hrest
          exact hrest
      · rcases List.mem_cons.1 mq with rfl | mq
        · exact ⟨e, he, ps, hl1⟩
        · exact f.there q mq
    | pot P mP i _ _ _ _ reg potPays some_ =>
      obtain ⟨L, st⟩ := f.cover P mP
      have hP := hp P mP
      have fresh : i ∉ (tokenGone P.key P.asset l).items := fun hm => by
        obtain ⟨q, hq, eq⟩ := List.mem_filterMap.1 hm
        refine newItem (List.mem_map.2 ⟨q, hq, ?_⟩)
        unfold inTokenPot at eq
        split at eq
        · rename_i j b i' eqi
          split at eq
          · rename_i hjb; rw [eqi, hjb.1, hjb.2, Option.some.inj eq]
          · cases eq
        · cases eq
      have next : (∃ L', StandsAsset Q' d P.scope P.market P.asset P.notes P.waits P.port
          ⟨i :: (tokenGone P.key P.asset l).items, (tokenGone P.key P.asset l).paid + n⟩ L') ∨ P.Broken Q' d := by
        cases potPays with
        | note x hashed asset known unspent =>
          rcases a_token_note_leaves_whole st hashed asset known unspent fresh with ⟨_, st'⟩ | br
          · exact .inl ⟨L.spend x, st'⟩
          · exact .inr (.inl ⟨x, br⟩)
        | leg x waits out' binding w' sat =>
          rcases a_pending_order_leaves_with_its_goods hP.market st hP.once waits (hP.shaped x waits) fresh sat with ⟨_, _, st', _⟩ | br
          · exact .inl ⟨L, st'⟩
          · exact .inr (.inr ⟨x, waits, br⟩)
      rcases next with ⟨L', st'⟩ | br
      rotate_left
      · exact .inr ⟨P, mP, br⟩
      obtain ⟨e, he, ke, -⟩ := hP.there
      refine .inl ⟨fun P₂ m₂ => ?_, fun b hb f' hf' noP => ?_, fun q mq => ?_⟩
      · by_cases same : P₂.key = P.key ∧ P₂.asset = P.asset
        · obtain rfl := one_token_pot keys m₂ mP same.1 same.2
          refine ⟨L', ?_⟩
          have eG : tokenGone P₂.key P₂.asset (⟨.pot P₂.key P₂.asset i, slotOf P₂.key, mint, kind, to, n⟩ :: l) =
              ⟨i :: (tokenGone P₂.key P₂.asset l).items, (tokenGone P₂.key P₂.asset l).paid + n⟩ := by
            unfold tokenGone
            rw [List.filterMap_cons]
            have hin : inTokenPot P₂.key P₂.asset ⟨.pot P₂.key P₂.asset i, slotOf P₂.key, mint, kind, to, n⟩ = some i := by
              simp [inTokenPot]
            rw [hin]
            dsimp only
            have ho : outAsset P₂.asset (⟨.pot P₂.key P₂.asset i, slotOf P₂.key, mint, kind, to, n⟩ :: l) (slotOf P₂.key) =
                n + outAsset P₂.asset l (slotOf P₂.key) := outAsset_cons_eq rfl rfl
            rw [ho]
            congr 1; omega
          change StandsAsset Q' d P₂.scope P₂.market P₂.asset P₂.notes P₂.waits P₂.port
            (tokenGone P₂.key P₂.asset (⟨.pot P₂.key P₂.asset i, slotOf P₂.key, mint, kind, to, n⟩ :: l)) L'
          rw [eG]; exact st'
        · have hne : P.asset ≠ P₂.asset ∨ slotOf P.key ≠ slotOf P₂.key := by
            by_cases ha : P.asset = P₂.asset
            · exact .inr fun eq => same ⟨(slotOf_inj eq).symm, ha.symm⟩
            · exact .inl ha
          have hno : inTokenPot P₂.key P₂.asset ⟨.pot P.key P.asset i, slotOf P.key, mint, kind, to, n⟩ = none := by
            simp only [inTokenPot, ite_eq_right_iff, reduceCtorEq, imp_false]
            exact fun ⟨h1, h2⟩ => same ⟨h1.symm, h2.symm⟩
          have htg : tokenGone P₂.key P₂.asset (⟨.pot P.key P.asset i, slotOf P.key, mint, kind, to, n⟩ :: l) =
              tokenGone P₂.key P₂.asset l := tokenGone_elsewhere hne hno
          change ∃ L, StandsAsset Q' d P₂.scope P₂.market P₂.asset P₂.notes P₂.waits P₂.port
            (tokenGone P₂.key P₂.asset (⟨.pot P.key P.asset i, slotOf P.key, mint, kind, to, n⟩ :: l)) L
          rw [htg]
          exact f.cover P₂ m₂
      · have hne : P.asset ≠ b ∨ slotOf P.key ≠ slot f'.1 := by
          by_cases ha : P.asset = b
          · exact .inr fun eq => (noP P mP).elim (fun hk => hk (slotOf_inj eq)) (fun h => h ha)
          · exact .inl ha
        have ho : outAsset b (⟨.pot P.key P.asset i, slotOf P.key, mint, kind, to, n⟩ :: l) (slot f'.1) = outAsset b l (slot f'.1) :=
          outAsset_cons_ne hne
        have hrest := (f.others b hb f' hf' noP).imp id (Or.imp (fun z => And.intro (List.mem_cons_of_mem (TokenItem.pot P.key P.asset i) z.1) z.2) id)
        rw [← ho] at hrest
        exact hrest
      · rcases List.mem_cons.1 mq with rfl | mq
        · exact ⟨e, he, by show slot e.1 = slotOf P.key; rw [slot, ke], hP.l1⟩
        · exact f.there q mq
    | share i x m fl cm pt _ nm k _ a _ _ inst keyed holder reg some_ =>
      obtain ⟨e, he, ps, eq⟩ := opens_state nb g.ledger w.ledger ri (r ▸ inst)
      have hl1 : fromL1 a = true := reg.choose_spec.choose_spec.choose_spec.1
      obtain ⟨vk', evk, hvk⟩ : ∃ vk', e.2 = .vk vk' ∧ nar vk'.vk = x := by
        rcases e with ⟨j, acc⟩
        have tagged {y : Dg} (t : y.a = 1#64 ∨ y.a = 2#64 ∨ y.a = 3#64) : ¬ Keyed y := by
          rintro (u | u) <;> rw [u] at t <;> exact absurd t (by decide)
        cases acc with
        | svm l t y => cases t with
          | none => simp only [enc, List.cons.injEq] at eq; rw [← eq.2.2.1] at keyed; exact absurd keyed (tagged (.inl rfl))
          | some t => obtain ⟨_, _⟩ := t; simp only [enc, List.cons.injEq] at eq; rw [← eq.2.2.1] at keyed; exact absurd keyed (tagged (.inr (.inl rfl)))
        | mint => simp only [enc, List.cons.injEq] at eq; rw [← eq.2.2.1] at keyed; exact absurd keyed (tagged (.inr (.inr rfl)))
        | vk vk' => simp only [enc, List.cons.injEq] at eq; exact ⟨vk', rfl, eq.2.1⟩
      have hfit : outAsset a l (slot e.1) + n ≤ tok a e.2 := by
        have tr : outAsset a l (slotOf i) + n ≤ tokOf a [i, x, m, fl, cm, pt] := room trivial _ inst
        rw [← ps, ← eq, tokOf_enc (g.ledger.accounts e he) hl1 (fun n b c d h => (w.mints e he n b c d h).1.2)] at tr
        exact tr
      refine .inl ⟨fun P mP => ?_, fun b hb f' hf' noP => ?_, fun q mq => ?_⟩
      · have hne : slotOf i ≠ slotOf P.key := fun eqk => by
          obtain ⟨g', hg', kg', w', ew', -, -, nh⟩ := (hp P mP).there
          obtain rfl := one_at_place g.ledger.slots hg' he (by rw [ps]; exact (by simp only [slot, kg'] : slot g'.1 = slotOf P.key).trans eqk.symm)
          rw [evk] at ew'; cases ew'
          exact nh (hvk ▸ holder)
        have htg : tokenGone P.key P.asset (⟨.share nm k a, slotOf i, mint, kind, to, n⟩ :: l) = tokenGone P.key P.asset l :=
          tokenGone_elsewhere (.inr hne) rfl
        change ∃ L, StandsAsset Q' d P.scope P.market P.asset P.notes P.waits P.port
          (tokenGone P.key P.asset (⟨.share nm k a, slotOf i, mint, kind, to, n⟩ :: l)) L
        rw [htg]
        exact f.cover P mP
      · by_cases hsame : b = a ∧ slot e.1 = slot f'.1
        · obtain ⟨rfl, es⟩ := hsame
          obtain rfl := one_at_place g.ledger.slots he hf' es
          refine .inr (.inr ⟨⟨vk', evk, hvk ▸ holder⟩, ?_⟩)
          have ho : outAsset b (⟨.share nm k b, slotOf i, mint, kind, to, n⟩ :: l) (slot e.1) = n + outAsset b l (slot e.1) :=
            outAsset_cons_eq rfl ps.symm
          change outAsset b (⟨.share nm k b, slotOf i, mint, kind, to, n⟩ :: l) (slot e.1) ≤ tok b e.2
          rw [ho]; omega
        · have hne : a ≠ b ∨ slotOf i ≠ slot f'.1 := by
            by_cases ha : a = b
            · exact .inr fun eq => hsame ⟨ha.symm, ps.trans eq⟩
            · exact .inl ha
          have ho : outAsset b (⟨.share nm k a, slotOf i, mint, kind, to, n⟩ :: l) (slot f'.1) = outAsset b l (slot f'.1) :=
            outAsset_cons_ne hne
          have hrest := (f.others b hb f' hf' noP).imp id (Or.imp (fun z => And.intro (List.mem_cons_of_mem (TokenItem.share nm k a) z.1) z.2) id)
          rw [← ho] at hrest
          exact hrest
      · rcases List.mem_cons.1 mq with rfl | mq
        · exact ⟨e, he, ps, hl1⟩
        · exact f.there q mq

/-- No account pays more of bridged asset `a` than it holds. -/
theorem TokenFine.low {s : L2State} (slots : s.accounts.Pairwise fun x y => slot x.1 ≠ slot y.1)
    (hp : ∀ P ∈ pots, P.In H Q N holds Q' d s) {l : List TokenPaid}
    (f : TokenFine holds Q' d pots s l) {a : Asset} (hl1 : fromL1 a = true) :
    ∀ e ∈ s.accounts, outAsset a l (slot e.1) ≤ tok a e.2 := by
  intro e he
  by_cases c : ∀ P ∈ pots, P.key ≠ nar e.1 ∨ P.asset ≠ a
  · rcases f.others a hl1 e he c with z | z | z
    · omega
    · exact z.2
    · exact z.2
  · simp only [Classical.not_forall, not_or, Classical.not_not] at c
    obtain ⟨P, mP, hk, ha⟩ := c
    subst ha
    obtain ⟨L, st⟩ := f.cover P mP
    obtain ⟨g', hg', kg', _, _, port, -⟩ := (hp P mP).there
    obtain rfl := one_at_place slots he hg' (by simp only [slot, hk, kg'])
    have w := st.worth
    simp only [tokenGone] at w
    rw [slot, kg', port]; omega

/-- Total paid out of bridged asset `a` equals the sum of per-account payouts across `s.accounts`. -/
theorem paidOutAsset_eq_outOfAsset {s : L2State} (slots : s.accounts.Pairwise fun x y => slot x.1 ≠ slot y.1)
    {l : List TokenPaid} (there : ∀ p ∈ l, ∃ e ∈ s.accounts, slot e.1 = p.place ∧ fromL1 p.item.asset = true)
    (a : Asset) : paidOutAsset a l = outOfAsset a s.accounts l := by
  induction l with
  | nil => rw [outOfAsset_nil]; rfl
  | cons p l ih =>
    have ih := ih (fun q mq => there q (List.mem_cons_of_mem _ mq))
    obtain ⟨e, he, ps, _⟩ := there p List.mem_cons_self
    rw [paidOutAsset_cons]
    by_cases ha : p.item.asset = a
    · rw [ite_eq_left ha, outOfAsset_cons slots he ha ps.symm, ih]; omega
    · rw [ite_eq_right ha, Nat.zero_add, outOfAsset_other (fun _ _ => .inl ha), ih]

/-! ## Main Conservation & Liveness Theorems (welded to `Reserve.Batches`) -/

/-- **Per-asset frozen vault conservation (welded to `Reserve.tokens_covered`).**
After any sequence of proved live batches (`Reserve.Batches`) starting from a ledger with zero
supply of bridged asset `a`, and after any sequence of frozen escapes (`TokenLeft`):
1. No account pays more of `a` than it holds;
2. `paidOutAsset a l + staysAsset a s l = (supply s a).toNat`;
3. `net (amounts exits) a + paidOutAsset a l + staysAsset a s l = paidIn cfg s₀.inbox s.inbox a`,
so the L1 token reserve of `a`'s mint covers every settled exit and every frozen escape — paid and
still remaining — to the exact atom. -/
theorem frozen_token_vault_covers_every_item {P : Type} {cfg : Config} {be : Backend P} {inst : Dg}
    (nb : ¬ Broken H Q) {s₀ s : L2State} {es : List Crossing}
    (bs : Batches H Q cfg be inst s₀ es s) (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    (r : root = rootOf H s) (hp : ∀ P ∈ pots, P.In H Q N holds Q' d s)
    (keys : (pots.map fun P => (P.key, P.asset)).Nodup) (apart : ∀ x, holds x → Unread H Q N x)
    {l : List TokenPaid} (h : TokenLeft H Q N vault signed holds Q' d pots ident root l)
    {a : Asset} (hl1 : fromL1 a = true) (none₀ : supply s₀ a = 0) :
    ((∀ e ∈ s.accounts, outAsset a l (slot e.1) ≤ tok a e.2) ∧
      ((paidOutAsset a l + staysAsset a s.accounts l : Nat) : Int) = supply s a ∧
      net (amounts (es.map fun e => e.pays H)) a + (paidOutAsset a l + staysAsset a s.accounts l : Nat) =
        paidIn cfg s₀.inbox s.inbox a) ∨
    ∃ P ∈ pots, P.Broken Q' d := by
  refine (token_left_is_fine nb g w ri r hp keys apart h).imp (fun f => ?_) id
  have hlow := f.low g.ledger.slots hp hl1
  have hsum := outOfAsset_staysAsset hl1 g.ledger.accounts (fun e he n b c d eq => (w.mints e he n b c d eq).1.2) hlow
  rw [← paidOutAsset_eq_outOfAsset g.ledger.slots f.there a] at hsum
  have hsup : supply s a = net (SolanaSquared.held s.accounts) a := by
    unfold supply
    rw [ite_eq_right (ne_native_of_fromL1 hl1).symm, Int.add_zero]
  have hmov := (bs.moves a).2
  rw [none₀, Int.zero_add] at hmov
  refine ⟨hlow, hsum.trans hsup.symm, ?_⟩
  omega

/-- **Whoever was not paid their bridged tokens can be**, in any order, and the remaining balance
of `s` covers their payment. -/
theorem whoever_was_not_paid_tokens_can_be (nb : ¬ Broken H Q) {s : L2State} (g : Good s)
    (w : StateIn H Q s) (ri : RootIn H Q s) (r : root = rootOf H s)
    (hp : ∀ P ∈ pots, P.In H Q N holds Q' d s)
    (keys : (pots.map fun P => (P.key, P.asset)).Nodup) (apart : ∀ x, holds x → Unread H Q N x)
    {l : List TokenPaid} (h : TokenLeft H Q N vault signed holds Q' d pots ident root l)
    {p : TokenPaid} (new : ident p.item ∉ l.map fun q => ident q.item)
    (pays : TokenPays H Q N vault signed holds Q' d pots root p.item p.place p.mint p.kind p.to p.n)
    (room : p.item.shared → TokenRoom H Q root l p) :
    (TokenLeft H Q N vault signed holds Q' d pots ident root (p :: l) ∧
      p.n ≤ staysAsset p.item.asset s.accounts l) ∨
    ∃ P ∈ pots, P.Broken Q' d := by
  have h' : TokenLeft H Q N vault signed holds Q' d pots ident root (p :: l) := .cons p l h new pays room
  refine (token_left_is_fine nb g w ri r hp keys apart h').imp (fun f' => ⟨h', ?_⟩) id
  obtain ⟨e, he, ps, hl1⟩ := f'.there p List.mem_cons_self
  have hlow := f'.low g.ledger.slots hp hl1 e he
  rw [outAsset_cons_eq rfl ps.symm] at hlow
  have hge := staysAsset_ge (a := p.item.asset) (m := l) he
  omega

/-! ## Concrete holder lemmas: plain SVM, unmade/made Ed25519/OTK keys, and bridged-token notes -/

/-- **A plain bare SVM token account leaves with all its bridged tokens.** -/
theorem a_plain_account_leaves_tokens {s : L2State} {cfg : Config} (nb : ¬ Broken H Q)
    (bc : BookCfg H Q cfg) (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    {k : Key} {l n : Nat} {mint : Dg} {kind : Word}
    (reg : bridgeReg (bridgeOf H mint kind) ∈ s.registry)
    (qb : ChainIn H Q Dg.zero (bridgeOfL mint kind))
    (here : (k, .svm l (some (mintAsset H kind mint, n)) cfg.empty) ∈ s.accounts)
    (some_ : 0 < n) (sig : signed (nar k)) (to : Dg) :
    TokenPays H Q N vault signed holds Q' d pots (rootOf H s)
      (.account (nar k) (mintAsset H kind mint)) (slotOf (nar k)) mint kind to n := by
  have gacc := g.ledger.accounts _ here
  cases gacc with
  | token _ _ _ _ _ _ hn _ =>
    have o : Opens H Q (rootOf H s) (slotOf (nar k)) (enc k (.svm l (some (mintAsset H kind mint, n)) cfg.empty)) :=
      state_opens nb g.ledger w.ledger ri here
    have renc : enc k (.svm l (some (mintAsset H kind mint, n)) cfg.empty) =
        [nar k, emptyData, ⟨2#64, w64 l, mintAsset H kind mint, w64 n⟩, Dg.zero, Dg.zero, Dg.zero] := by
      simp only [enc, bc.empty, nar_wide]
    rw [renc] at o
    have nw : (w64 n).toNat = n := lim_word hn
    have sh := TokenShows.itself (H := H) (Q := Q) (N := N) (vault := vault) (nar k) emptyData to (w64 l) (mintAsset H kind mint) (w64 n) rfl sig
    rw [nw] at sh
    exact .account _ _ _ _ _ _ mint to (mintAsset H kind mint) kind n o
      (reg_opens_state nb g w ri reg qb) sh some_ (by simp [tokOf, nw])

/-- **An unmade keyed account (deposited before its first L2 tx) leaves with all its bridged tokens.** -/
theorem an_unmade_key_leaves_tokens {s : L2State} {cfg : Config} (nb : ¬ Broken H Q)
    (bc : BookCfg H Q cfg) (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    {k : Key} {x fl cm to : Dg} {floored : Bool} {number : Word} {l n : Nat} {mint : Dg} {kind : Word}
    (reg : bridgeReg (bridgeOf H mint kind) ∈ s.registry)
    (qb : ChainIn H Q Dg.zero (bridgeOfL mint kind))
    (here : (k, .svm l (some (mintAsset H kind mint, n)) cfg.empty) ∈ s.accounts)
    (plain : floored = false → fl = Dg.zero)
    (addr : nar k = chain H [x, fl, cm, ⟨if floored then tagFloor else tagPlain, number, 0#64, 0#64⟩])
    (some_ : 0 < n) (signs : KeySigns H Q N x (consentFor H vault (nar k) to)) :
    TokenPays H Q N vault signed holds Q' d pots (rootOf H s)
      (.account (nar k) (mintAsset H kind mint)) (slotOf (nar k)) mint kind to n := by
  have gacc := g.ledger.accounts _ here
  cases gacc with
  | token _ _ _ _ _ _ hn _ =>
    have o : Opens H Q (rootOf H s) (slotOf (nar k)) (enc k (.svm l (some (mintAsset H kind mint, n)) cfg.empty)) :=
      state_opens nb g.ledger w.ledger ri here
    have renc : enc k (.svm l (some (mintAsset H kind mint, n)) cfg.empty) =
        [nar k, emptyData, ⟨2#64, w64 l, mintAsset H kind mint, w64 n⟩, Dg.zero, Dg.zero, Dg.zero] := by
      simp only [enc, bc.empty, nar_wide]
    rw [renc] at o
    have nw : (w64 n).toNat = n := lim_word hn
    have sh := TokenShows.unmade (H := H) (Q := Q) (N := N) (vault := vault) (signed := signed)
      (nar k) emptyData x fl cm to floored number (w64 l) (mintAsset H kind mint) (w64 n) rfl plain addr signs
    rw [nw] at sh
    exact .account _ _ _ _ _ _ mint to (mintAsset H kind mint) kind n o
      (reg_opens_state nb g w ri reg qb) sh some_ (by simp [tokOf, nw])

/-- **An Ed25519 or one-time-key account leaves with all its bridged tokens**, using the SAME
`consentFor H vault k to` message as its SOL escape (zero one-time key reuse!). -/
theorem a_key_leaves_tokens (nb : ¬ Broken H Q) {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    {k : Key} {v : VkAccount} {mint : Dg} {kind : Word} {l n : Nat}
    (reg : bridgeReg (bridgeOf H mint kind) ∈ s.registry)
    (qb : ChainIn H Q Dg.zero (bridgeOfL mint kind))
    (here : (k, .vk v) ∈ s.accounts) (hport : v.port = [(native, (l : Int)), (mintAsset H kind mint, (n : Int))])
    (some_ : 0 < n) {to : Dg}
    (signs : KeySigns H Q N (nar v.vk) (consentFor H vault (nar k) to)) :
    TokenPays H Q N vault signed holds Q' d pots (rootOf H s)
      (.account (nar k) (mintAsset H kind mint)) (slotOf (nar k)) mint kind to n := by
  have gacc := g.ledger.accounts _ here
  cases gacc with
  | vk _ gv =>
    have hp := gv.port
    rw [hport] at hp
    cases hp with
    | two _ _ _ _ _ hn =>
      have o : Opens H Q (rootOf H s) (slotOf (nar k)) (enc k (.vk v)) :=
        state_opens nb g.ledger w.ledger ri here
      obtain ⟨m, fl, pt, er, keyed, -⟩ := keyed_vk k v
      have ept : pt = ⟨2#64, BitVec.ofInt 64 (l : Int), mintAsset H kind mint, BitVec.ofInt 64 (n : Int)⟩ := by
        simp only [enc, hport, portW, List.cons.injEq] at er
        exact er.2.2.2.2.2.1.symm
      rw [er, ept] at o
      have nw : (BitVec.ofInt 64 (n : Int)).toNat = n := lim_word_int hn
      have sh := TokenShows.whole (H := H) (Q := Q) (N := N) (vault := vault) (signed := signed)
        (nar k) (nar v.vk) m fl (nar v.commitment) to (BitVec.ofInt 64 (l : Int))
        (mintAsset H kind mint) (BitVec.ofInt 64 (n : Int)) keyed signs
      rw [nw] at sh
      have htag : m.a ≠ 2#64 := by rcases keyed with t | t <;> rw [t] <;> decide
      have hk : m.a = tagPlain ∨ m.a = tagFloor := keyed
      have hfit : n ≤ tokOf (mintAsset H kind mint)
          [nar k, nar v.vk, m, fl, nar v.commitment,
            ⟨2#64, BitVec.ofInt 64 (l : Int), mintAsset H kind mint, BitVec.ofInt 64 (n : Int)⟩] := by
        dsimp only [tokOf]
        rw [ite_eq_right htag, ite_eq_left hk, ite_eq_left ⟨rfl, rfl⟩, nw]
        exact Nat.le_refl n
      exact .account _ _ _ _ _ _ mint to (mintAsset H kind mint) kind n o
        (reg_opens_state nb g w ri reg qb) sh some_ hfit

/-- **A private note of a bridged token leaves via `FrozenEscape.noteCircuit`** with public
`asset = noteAsset (mintAsset H kind mint)`. -/
theorem a_bridged_note_leaves (nb : ¬ Broken H Q) {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    {P : TokenPot} (mem : P ∈ pots) {mint to : Dg} {kind : Word}
    (ha : P.asset = mintAsset H kind mint)
    (reg : bridgeReg (bridgeOf H mint kind) ∈ s.registry)
    (qb : ChainIn H Q Dg.zero (bridgeOfL mint kind))
    {root_ nf binding : List Word} {amount : Word}
    (hr : root_.length = 4) (hs : P.scope.length = 4) (hn : nf.length = 4)
    (hd : 2 * d < 64) {wit : Nat → Word}
    (sat : (PanZk.Pool.FrozenEscape.noteCircuit d).Sat
      (PanZk.Pool.FrozenEscape.notePublics root_ P.scope nf (noteAsset P.asset) amount binding) wit)
    (hashed : ∀ x : Input d P.scope, x.anchor = root_ → x.nf = nf → x.asset = noteAsset P.asset → x.value = amount → x.Hashed Q')
    (known : root_ ∈ P.notes.anchors) (unspent : nf ∉ P.notes.spent) (some_ : 0 < amount.toNat) :
    TokenPays H Q N vault signed holds Q' d pots (rootOf H s)
      (.pot P.key P.asset (.note nf)) (slotOf P.key) mint kind to amount.toNat := by
  obtain ⟨x, exr, exn, exa, exv, _⟩ := PanZk.Pool.FrozenEscape.noteCircuit_sound hd hr hs hn rfl sat
  have hreg : RegOpens H Q (rootOf H s) P.asset mint kind := ha ▸ reg_opens_state nb g w ri reg qb
  have hpay := TokenPays.pot (H := H) (Q := Q) (N := N) (vault := vault) (signed := signed) (holds := holds)
    P mem (.note x.nf) mint to kind x.value.toNat hreg
    (.note x (hashed x exr exn exa exv) exa (exr ▸ known) (exn ▸ unspent)) (exv ▸ some_)
  rwa [exn, exv] at hpay

/-- **The goods leg of a cleared Flow order leaves via `FrozenEscape.legCircuit`** (`goods = true`). -/
theorem a_bridged_goods_leg_leaves (nb : ¬ Broken H Q) {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s)
    {P : TokenPot} (mem : P ∈ pots) {mint to : Dg} {kind : Word}
    (ha : P.asset = mintAsset H kind mint)
    (reg : bridgeReg (bridgeOf H mint kind) ∈ s.registry)
    (qb : ChainIn H Q Dg.zero (bridgeOfL mint kind))
    {x : Waits} (waits : x ∈ P.waits) {out : Word} {binding : List Word} {wit : Nat → Word}
    (sat : legCircuit.Sat (legPublics P.market x.clear (x.order.note P.market) true out binding) wit)
    (some_ : 0 < out.toNat) :
    TokenPays H Q N vault signed holds Q' d pots (rootOf H s)
      (.pot P.key P.asset (.leg (x.order.note P.market))) (slotOf P.key) mint kind to out.toNat :=
  .pot P mem (.leg (x.order.note P.market)) mint to kind out.toNat
    (ha ▸ reg_opens_state nb g w ri reg qb) (.leg x waits out binding wit sat) some_

#assert_std_axioms
  tokOf_enc one_mint_per_bridged_asset reg_opens_state standsAsset_at_freeze a_token_note_leaves_whole
  a_pending_order_leaves_with_its_goods tooth_a_goods_leg_without_its_key
  no_token_item_is_paid_twice tooth_second_token_escape_refused tokenRoom_of_count token_left_is_fine
  frozen_token_vault_covers_every_item whoever_was_not_paid_tokens_can_be
  a_plain_account_leaves_tokens an_unmade_key_leaves_tokens a_key_leaves_tokens
  a_bridged_note_leaves a_bridged_goods_leg_leaves

end PanZk.Zkvm.FrozenTokenItems
