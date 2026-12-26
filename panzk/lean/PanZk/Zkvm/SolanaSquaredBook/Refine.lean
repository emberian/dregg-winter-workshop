-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Meaning

/-!
# A run of the step book is a batch of the kernel

`run_refines`: from a state whose commitment opens the run's first counters, a run whose claims hold and whose deposits are
the next of L1's queue is `applyAll` of some actions, and its last root commits the state they reach.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Type}

/-- The configurations the book runs under: lamports alone are bridged; a mint's asset is the first word of its entry; an
address has the place its low bits name; a change of key is done under the digest the book makes; the digest of a transaction
is of the accounts it names. `names` is asked of digests whose blocks were asked. -/
structure BookCfg (H : Comp) (Q : Asked) (cfg : Config) : Prop where
  bridged : ∀ a, cfg.bridged a = (a == native)
  asset : ∀ k : Dg, cfg.assetOf (wide k) = (mintOf H k).a
  empty : cfg.empty = wide emptyData
  place : ∀ k, cfg.place k = slot k
  handover : ∀ (k vk : Dg) (n : Word), cfg.handoverTx (wide k) n.toNat (wide vk) = wide (chain H (handoverOf k vk n))
  names : ∀ (salt : Dg) (ks : List Dg), ChainIn H Q Dg.zero (salt :: ks) → cfg.names (wide (chain H (salt :: ks))) = some (ks.map wide)
  /-- An account is made at the address the book makes of it. -/
  home : ∀ (floored : Bool) (vk fl cm : Dg) (n : Word), (floored = false → fl = Dg.zero) → ChainIn H Q Dg.zero (homeOf floored vk fl cm n) →
    cfg.home (wide vk) (if floored then some (wide fl) else none) (wide cm) n.toNat = wide (chain H (homeOf floored vk fl cm n))
  salt : ∀ (s pay : Dg) (ks : List Dg), Q s pay → ChainIn H Q Dg.zero (H s pay :: ks) →
    cfg.salt (wide (chain H (H s pay :: ks))) = some (wide s)

/-- The verifiers take the one-time signatures the book reads: of a leg, and of a change of key, each by a one-time key that is for one. -/
structure TakesSigs (H : Comp) (Q : Asked) (be : Backend P) (inst : Dg) : Prop where
  leg : ∀ (tx key com : Dg) (d0 a d1 : Word) (before vk : Dg) (nonce slot : Word) ps path, nonce.toNat % 2 ^ keyDepth < legKeys →
    SigOk H Q vk nonce.toNat (chain H (legOf tx key com d0 a d1 before vk inst nonce slot)) ps path →
      ∃ p, be.leg (wide vk) (legSt tx key com d0 a d1 before nonce slot) p = true
  change : ∀ (vk key next : Dg) (n : Word) ps path, n.toNat % 2 ^ keyDepth < changeKeys → ChainIn H Q Dg.zero (handoverOf key next n) →
    SigOk H Q vk n.toNat (chain H (changeOf H vk key next n inst)) ps path →
      ∃ p, be.handover (wide vk) (wide (chain H (handoverOf key next n))) (wide key) n.toNat (wide next) p = true

/-- The state `s` under the counters `c`, between two actions. -/
structure Rel (H : Comp) (Q : Asked) (c : Cx) (s : L2State) : Prop where
  good : Good s
  within : StateIn H Q s
  acc : c.acc = treeRoot H depth (accLeaf H s.accounts)
  done : c.done = treeRoot H depth (setLeaf s.done)
  reg : c.reg = treeRoot H depth (setLeaf s.registry)
  vault : s.vault = [(native, (c.vault.toNat : Int))] ∧ c.vault.toNat < lim
  fees : s.fees = c.fees.toNat
  inbox : s.inbox = c.inbox.toNat
  slot : s.slot = c.slot.toNat
  bond : w64 s.bondPool = c.bond

theorem Rel.root {c : Cx} {s : L2State} (h : Rel H Q c s) : rootOf H s = chain H (topBlocks H c) := by
  simp only [rootOf, headerRoot, header, commit, nar_wide, topBlocks, accBlocks, h.vault.1, vaultW, ofInt_toNat, h.fees, h.inbox,
    h.slot, h.bond, w64_of, h.acc, h.done, h.reg]

/-- Writes one after another, from `l`: each names what the ledger had at its key, no key's account, and leaves an account a
write may leave. -/
inductive Wrote (cfg : Config) (l : Ledger) : List (Dg × Option Account × Account) → Ledger → Prop where
  | nil : Wrote cfg l [] l
  | snoc {ws : List (Dg × Option Account × Account)} {m : Ledger} (h : Wrote cfg l ws m) (k : Dg) (v : Account)
      (kind : isVk (get (wide k) m) = false) (ok : writable cfg (wide k) v = true) :
      Wrote cfg l (ws ++ [(k, get (wide k) m, v)]) (put (wide k) v m)

/-- Distinct accounts written one after another are the kernel's writes. -/
theorem Wrote.all {cfg : Config} {l m : Ledger} {ws : List (Dg × Option Account × Account)} (h : Wrote cfg l ws m)
    (once : (ws.map (·.1)).Nodup) : m = putAll l (ws.map fun w => (wide w.1, w.2.2)) ∧
      ∀ w ∈ ws, w.2.1 = get (wide w.1) l ∧ isVk (get (wide w.1) l) = false ∧ writable cfg (wide w.1) w.2.2 = true := by
  induction h with
  | nil => exact ⟨rfl, fun _ m => by cases m⟩
  | @snoc ws m h k v kind ok ih =>
    rw [List.map_append, List.nodup_append] at once
    obtain ⟨o₁, _, o₂⟩ := once
    obtain ⟨rfl, all⟩ := ih o₁
    have away : wide k ∉ (ws.map fun w => (wide w.1, w.2.2)).map (·.1) := by
      intro m
      obtain ⟨y, hy, e⟩ := List.mem_map.1 m
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
      exact o₂ _ (List.mem_map_of_mem (f := (·.1)) hw) k (by simp) (wide_inj e)
    have same := get_putAll_other _ l away
    refine ⟨by simp only [putAll, List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil], ?_⟩
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact all w hw
    · rw [List.mem_singleton.1 hw]; exact ⟨same, by rw [← same]; exact kind, ok⟩

/-- An execution under way: from the state `s`, the transaction `tx` did `items`, by the writes and the legs `gs`, and the
ledger is `l`. -/
structure Mid (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (c : Cx) (s : L2State) (salt : Dg) (items : List EvItem)
    (gs : List (Leg P)) (l₁ l : Ledger) : Prop where
  base : Rel H Q { c with acc := treeRoot H depth (accLeaf H s.accounts), vault := vaultW s.vault } s
  acc : c.acc = treeRoot H depth (accLeaf H l)
  ledger : GoodLedger l
  within : LedgerIn H Q l
  mints : MintsIn H Q s.registry l
  /-- The writes, one after another, give `l₁`; each took the place of what the ledger had. -/
  wrote : Wrote cfg s.accounts (items.filterMap EvItem.write?) l₁
  legs : legAll be (wide c.tx) s.slot l₁ gs = some l
  calls : items.filterMap EvItem.call? = gs.map fun g => (g.key, g.commitment, g.deltas)
  vault : adjust s.vault (neg (amounts (items.filterMap EvItem.exit?))) = [(native, (c.vault.toNat : Int))] ∧ c.vault.toNat < lim
  flow : FlowIs c.fn c.fa c.fv
    (((items.filterMap EvItem.write?).flatMap fun w => w.2.2.holds ++ neg (heldBy w.2.1)) ++ (gs.flatMap fun g => ofDeltas g.deltas) ++
      amounts (items.filterMap EvItem.exit?))
  keys : ∃ ks : List Dg, ChainIn H Q Dg.zero (salt :: ks) ∧ c.nm = chain H (salt :: ks) ∧
    ks.map wide = (items.filterMap EvItem.write?).map (fun w => wide w.1) ++ gs.map (·.key)
  ev : c.ev = chain H (c.tx :: items.flatMap (EvItem.blocks H c.tx)) ∧ ChainIn H Q Dg.zero (c.tx :: items.flatMap (EvItem.blocks H c.tx)) ∧
    ∀ x ∈ items, x.In H Q c.tx
  /-- What was ordered is the salt's message, by the entry taken in last. -/
  turn : EvItem.posted ∈ items → ∃ m pay d, salt = H m pay ∧ Q m pay ∧ s.inbox ≠ 0 ∧ cfg.deposits[s.inbox - 1]? = some d ∧ d.call = some (wide m)
  op : c.op = 1#64 ∧ gs = [] ∨ c.op = 2#64 ∧ gs ≠ []
  wr : c.wr ≠ 1#64 ∧ items.filterMap EvItem.write? = [] ∨ c.wr = 1#64 ∧ items.filterMap EvItem.write? ≠ []

/-- The exits an action asks for. -/
def exitsOf : Action P → List (Asset × Nat)
  | .exec e => e.exits
  | .refund d => [(d.asset, d.amount)]
  | _ => []

/-- What the kernel calls the asset of a mint of the layer above. Its highest bit is set, so it is never lamports, whatever the mint's address is. -/
def mintAsset (mint : Dg) : Asset := mint.a ||| (1#64 <<< 63)

theorem mintAsset_ne_native (mint : Dg) : mintAsset mint ≠ native := by
  intro h
  have hbit := congrArg (fun x : BitVec 64 => x.getLsbD 63) h
  simp only [mintAsset, BitVec.getLsbD_or, show (1#64 <<< 63 : BitVec 64).getLsbD 63 = true by decide, Bool.or_true,
    show native.getLsbD 63 = false by decide] at hbit
  cases hbit

/-- No configuration of the book bridges it. -/
theorem BookCfg.unbridged {cfg : Config} (bc : BookCfg H Q cfg) (mint : Dg) : cfg.bridged (mintAsset mint) = false := by
  rw [bc.bridged]; exact beq_eq_false_iff_ne.2 (mintAsset_ne_native mint)

/-- What an exit pays: lamports, or tokens of the mint that its data is. -/
def Crossing.pays (x : Crossing) : Asset × Nat := (if x.token then mintAsset x.data else native, x.n.toNat)

theorem Crossing.pays_of {x : Crossing} (h : x.kind &&& 0xff#64 ≠ kToken) : x.pays = (native, x.n.toNat) := by
  unfold Crossing.pays; rw [ite_eq_right fun t => h (token_iff.1 t)]

theorem Crossing.pays_token {x : Crossing} (h : x.kind &&& 0xff#64 = kToken) : x.pays = (mintAsset x.data, x.n.toNat) := by
  unfold Crossing.pays; rw [ite_eq_left (token_iff.2 h)]

/-- An entry given back is paid in lamports. -/
theorem givenBack_pays (back : Dg) (n i : Word) : (givenBack back n i).pays = (native, n.toNat) :=
  Crossing.pays_of (show kBack &&& 0xff#64 ≠ kToken by decide)

/-- What a run from the state `s` comes to, with `xs` of exits already asked for. -/
def Reaches (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (s : L2State) (xs : List (Asset × Nat)) (x : Left) (r : Dg) : Prop :=
  ∃ (acts : List (Action P)) (s' : L2State), applyAll cfg be s acts = some s' ∧ Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧ rootOf H s' = r ∧
    acts.length = x.acts ∧ acts.flatMap exitsOf = xs ++ x.exits.map fun e => e.pays

/-- The deposit `d` of L1's queue is the entry `x`: lamports alone, or with the message its data has, or the account; or tokens, of an asset that the ledger does not
bridge (`BookCfg.unbridged`). -/
def EntryIs (H : Comp) (Q : Asked) (d : Deposit) (x : Crossing) : Prop :=
  (x.kind = kValue ∧ d = ⟨native, x.n.toNat, wide x.to, none, none⟩) ∨
    (x.kind = kCall ∧ ∃ back m, Q back m ∧ x.data = carried H back m ∧ d = ⟨native, x.n.toNat, wide x.to, some (wide m), none⟩) ∨
    (x.kind = kAccount ∧ ∃ back a, Q back a ∧ x.data = carried H back a ∧ d = ⟨native, x.n.toNat, wide x.to, none, some (wide a)⟩) ∨
    (x.kind &&& 0xff#64 = kToken ∧ ∃ back mint, Q back mint ∧ x.data = carried H back mint ∧ d = ⟨mintAsset mint, x.n.toNat, wide x.to, none, none⟩)

theorem EntryIs.value {k data : Dg} {n : Word} {d : Deposit} (h : EntryIs H Q d ⟨k, n, kValue, data⟩) : d = ⟨native, n.toNat, wide k, none, none⟩ := by
  rcases h with ⟨_, e⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · exact e
  · exact absurd (show kValue = kCall from e) (by decide)
  · exact absurd (show kValue = kAccount from e) (by decide)
  · exact absurd (show kValue &&& 0xff#64 = kToken from e) (by decide)

theorem EntryIs.call (nb : ¬ Broken H Q) {k back m : Dg} {n : Word} {d : Deposit} (h : EntryIs H Q d ⟨k, n, kCall, carried H back m⟩) (hq : Q back m) :
    d = ⟨native, n.toNat, wide k, some (wide m), none⟩ := by
  rcases h with ⟨e, _⟩ | ⟨_, b, m', q, e, h⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · exact absurd (show kCall = kValue from e) (by decide)
  · obtain ⟨_, rfl⟩ := block_inj nb hq q e; exact h
  · exact absurd (show kCall = kAccount from e) (by decide)
  · exact absurd (show kCall &&& 0xff#64 = kToken from e) (by decide)

theorem EntryIs.account (nb : ¬ Broken H Q) {k back a : Dg} {n : Word} {d : Deposit} (h : EntryIs H Q d ⟨k, n, kAccount, carried H back a⟩) (hq : Q back a) :
    d = ⟨native, n.toNat, wide k, none, some (wide a)⟩ := by
  rcases h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, b, a', q, e, h⟩ | ⟨e, _⟩
  · exact absurd (show kAccount = kValue from e) (by decide)
  · exact absurd (show kAccount = kCall from e) (by decide)
  · obtain ⟨_, rfl⟩ := block_inj nb hq q e; exact h
  · exact absurd (show kAccount &&& 0xff#64 = kToken from e) (by decide)

theorem EntryIs.tokens (nb : ¬ Broken H Q) {k back mint : Dg} {n kind : Word} {d : Deposit} (h : EntryIs H Q d ⟨k, n, kind, carried H back mint⟩)
    (token : kind &&& 0xff#64 = kToken) (hq : Q back mint) : d = ⟨mintAsset mint, n.toNat, wide k, none, none⟩ := by
  rcases h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, b, m', q, e, h⟩
  · have e : kind = kValue := e
    rw [e] at token; exact absurd token (by decide)
  · have e : kind = kCall := e
    rw [e] at token; exact absurd token (by decide)
  · have e : kind = kAccount := e
    rw [e] at token; exact absurd token (by decide)
  · obtain ⟨_, rfl⟩ := block_inj nb hq q e; exact h

/-- The entries `ds` are the next of L1's queue after the first `n`. -/
def NextDeposits (H : Comp) (Q : Asked) (cfg : Config) (n : Nat) (ds : List Crossing) : Prop :=
  ∀ i (h : i < ds.length), ∃ d, cfg.deposits[n + i]? = some d ∧ EntryIs H Q d ds[i]

theorem NextDeposits.tail {cfg : Config} {n : Nat} {d : Crossing} {ds : List Crossing} (h : NextDeposits H Q cfg n (d :: ds)) :
    (∃ e, cfg.deposits[n]? = some e ∧ EntryIs H Q e d) ∧ NextDeposits H Q cfg (n + 1) ds := by
  refine ⟨by have := h 0 (by simp); simpa using this, fun i hi => ?_⟩
  have := h (i + 1) (by simpa using hi)
  rw [show n + 1 + i = n + (i + 1) by omega]; simpa using this

theorem applyAll_one {cfg : Config} {be : Backend P} {s m : L2State} {a : Action P} {as : List (Action P)} (h : apply cfg be s a = some m) :
    applyAll cfg be s (a :: as) = applyAll cfg be m as := by simp only [applyAll, h]

/-- After an action, the rest. -/
theorem Reaches.after {cfg : Config} {be : Backend P} {s m : L2State} {a : Action P} {xs : List (Asset × Nat)} {x y : Left} {r : Dg}
    (h : apply cfg be s a = some m) (ha : exitsOf a = xs ++ x.exits.map fun e => e.pays) (hn : x.acts = 1)
    (hr : Reaches H Q cfg be m [] y r) : Reaches H Q cfg be s xs (x.add y) r := by
  obtain ⟨acts, s', run, g, i, j, e, len, ex⟩ := hr
  refine ⟨a :: acts, s', by rw [applyAll_one h]; exact run, g, i, j, e, by simp only [List.length_cons, len, Left.add, hn]; omega, ?_⟩
  simp only [List.flatMap_cons, ex, ha, Left.add, List.map_append, List.nil_append, List.append_assoc]

/-- An item inside an execution asks for its exits; the action comes later. -/
theorem Reaches.skip {cfg : Config} {be : Backend P} {s : L2State} {xs xs' : List (Asset × Nat)} {x y : Left} {r : Dg}
    (hr : Reaches H Q cfg be s xs' y r) (hn : x.acts = 0) (e : xs' = xs ++ x.exits.map fun e => e.pays) :
    Reaches H Q cfg be s xs (x.add y) r := by
  obtain ⟨acts, s', run, g, i, j, er, len, ex⟩ := hr
  exact ⟨acts, s', run, g, i, j, er, by rw [len, Left.add, hn, Nat.zero_add], by rw [ex, e]; simp [Left.add]⟩

variable {cfg : Config} {be : Backend P}

theorem tick_refines {c : Cx} {s : L2State} (h : Rel H Q c s) (room : c.slot + 1#64 ≠ 0#64) :
    ∃ m, apply cfg be s .tick = some m ∧ Rel H Q { c with slot := c.slot + 1#64 } m := by
  have e := succ_word room
  refine ⟨_, rfl, ⟨⟨h.good.ledger, h.good.done, h.good.registry, h.good.vault, h.good.fees, h.good.inbox, ?_, h.good.bond⟩,
    ⟨h.within.ledger, h.within.done, h.within.registry, h.within.mints⟩, h.acc, h.done, h.reg, h.vault, h.fees, h.inbox, ?_, h.bond⟩⟩
  · show s.slot + 1 < 2 ^ 64
    rw [h.slot, ← e]; exact BitVec.isLt _
  · show s.slot + 1 = _
    rw [e, h.slot]

/-- A deposit credited to an account. -/
theorem credited_rel (bc : BookCfg H Q cfg) {c : Cx} {s : L2State} (h : Rel H Q c s) {k acc' : Dg} {n : Word} {v : Account}
    (room : c.inbox + 1#64 ≠ 0#64) (amount : n.toNat < lim) (held : (c.vault + n).toNat < lim)
    {o i : Option Digest} (cr : credited cfg s.accounts ⟨native, n.toNat, wide k, o, i⟩ = some v) (gl : GoodLedger (put (wide k) v s.accounts))
    (li : LedgerIn H Q (put (wide k) v s.accounts)) (mi : MintsIn H Q s.registry (put (wide k) v s.accounts))
    (ha : acc' = treeRoot H depth (accLeaf H (put (wide k) v s.accounts))) (next : cfg.deposits[s.inbox]? = some ⟨native, n.toNat, wide k, o, i⟩) :
    ∃ t, apply cfg be s .deposit = some t ∧ Rel H Q { c with acc := acc', inbox := c.inbox + 1#64, vault := c.vault + n } t := by
  have ei := succ_word room
  have ev : ((c.vault + n).toNat : Int) = c.vault.toNat + n.toNat := by
    rw [amount_add h.vault.2 (small_of_lt amount) held, toInt_of_lt amount]
  refine ⟨{ s with accounts := put (wide k) v s.accounts, vault := bump native n.toNat s.vault, inbox := s.inbox + 1 }, ?_, ?_⟩
  · simp only [apply, next, cr]
  · have vv : bump native (n.toNat : Int) s.vault = [(native, ((c.vault + n).toNat : Int))] := by
      rw [h.vault.1, ev]; simp [bump]
    refine ⟨⟨gl, h.good.done, h.good.registry, ⟨_, held, vv⟩, h.good.fees, ?_, h.good.slot, h.good.bond⟩,
      ⟨li, h.within.done, h.within.registry, mi⟩, ha, h.done, h.reg, ⟨vv, held⟩, h.fees, ?_, h.slot, h.bond⟩
    · show s.inbox + 1 < 2 ^ 64
      rw [h.inbox, ← ei]; exact BitVec.isLt _
    · show s.inbox + 1 = _
      rw [ei, h.inbox]

theorem deposit_refines (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {c : Cx} {s : L2State} (h : Rel H Q c s)
    {k vk m fl cm pt pt' acc' : Dg} {n : Word} (room : c.inbox + 1#64 ≠ 0#64) (tag : m.a = tagPlain ∨ m.a = tagFloor)
    (amount : n.toNat < lim) (paid : PortAdd pt n 0#64 0#64 pt') (held : (c.vault + n).toNat < lim)
    (old : ChainIn H Q Dg.zero [k, vk, m, fl, cm, pt]) (new : ChainIn H Q Dg.zero [k, vk, m, fl, cm, pt'])
    (put_ : Put H Q (slotOf k) (chain H [k, vk, m, fl, cm, pt]) (chain H [k, vk, m, fl, cm, pt']) c.acc acc')
    (next : cfg.deposits[s.inbox]? = some ⟨native, n.toNat, wide k, none, none⟩) :
    ∃ t, apply cfg be s .deposit = some t ∧
      Rel H Q { c with acc := acc', inbox := c.inbox + 1#64, vault := c.vault + n } t := by
  obtain ⟨sibs, hl, p, p'⟩ := id put_
  -- The account there, from the leaf it had.
  have ht := h.within.ledger.tree
  have hr := h.acc
  rw [← hl] at ht hr
  obtain ⟨_, ev, _, _⟩ := path_opens nb ht p p' hr
  obtain ⟨a, ga, ea⟩ := get_of_leaf nb old rfl h.good.ledger.keys h.within.ledger.records ev.symm
  obtain ⟨v, rfl, gv, b⟩ := vk_of_enc (good_get h.good.ledger ga) ea tag
  have hp := gv.port
  rw [← b.port] at paid
  obtain ⟨gp, ep⟩ := port_adjust hp paid
  have en : (n.toInt : Int) = n.toNat := toInt_of_lt amount
  have padj : adjust v.port (ofDeltas (deltasOf n 0#64 0#64)) = bump native (n.toNat : Int) v.port := by
    simp [deltasOf, ofDeltas, adjust, en]
  rw [padj] at gp ep
  have enew : enc (wide k) (.vk { v with port := bump native (n.toNat : Int) v.port }) = [k, vk, m, fl, cm, pt'] := by
    simp only [enc, List.cons.injEq, and_true] at ea ⊢
    exact ⟨ea.1, ea.2.1, ea.2.2.1, ea.2.2.2.1, ea.2.2.2.2.1, ep⟩
  rw [← enew] at put_ new
  have gnew : GoodVk { v with port := bump native (n.toNat : Int) v.port } := ⟨gv.vk, gv.floor, gv.commitment, gv.nonce, gp⟩
  obtain ⟨_, _, gl, li, ha⟩ := ledger_put nb h.good.ledger h.within.ledger h.acc (.vk _ gnew) new (.inr ⟨_, rfl, old, rfl⟩) put_
  refine credited_rel bc h room amount held ?_ gl li (h.within.mints.put fun _ _ _ _ e => by cases e) ha next
  simp only [credited, bc.bridged, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, ga, creditTo]

/-- Lamports added to a Solana account or a mint, in the kernel and in its blocks. -/
theorem sol_credit {k x m : Dg} {a : Account} {n : Word} (ha : GoodAcc a) (e : enc (wide k) a = solRec k x m)
    (kind : m.a = 1#64 ∨ m.a = 2#64 ∨ m.a = 3#64) (amount : n.toNat < lim) (total : (m.b + n).toNat < lim) :
    ∃ v, creditTo native n.toNat a = some v ∧ GoodAcc v ∧ enc (wide k) v = solRec k x ⟨m.a, m.b + n, m.c, m.d⟩ ∧
      ∀ l b s d, v = .mint l b s d → ∃ l', a = .mint l' b s d := by
  have add : ∀ l : Nat, l < lim → (w64 l + n).toNat < lim → l + n.toNat < lim ∧ w64 (l + n.toNat) = w64 l + n := by
    intro l hl t
    have a₁ := lt_lim amount
    have a₂ : l < 4611686018427387904 := hl
    refine ⟨?_, by rw [w64, BitVec.ofNat_add]; exact congrArg _ (w64_of n)⟩
    rw [BitVec.toNat_add, lim_word hl, Nat.mod_eq_of_lt (by omega)] at t; exact t
  cases ha with
  | svm l y hl hy =>
    simp only [enc, solRec, List.cons.injEq, and_true] at e
    obtain ⟨_, rfl, rfl⟩ := e
    obtain ⟨t, q⟩ := add l hl total
    exact ⟨.svm (l + n.toNat) none y, by simp [creditTo], .svm _ _ t hy, by simp only [enc, solRec, nar_wide, q], fun _ _ _ _ e => by cases e⟩
  | token l b s y hl hb hs hy =>
    simp only [enc, solRec, List.cons.injEq, and_true] at e
    obtain ⟨_, rfl, rfl⟩ := e
    obtain ⟨t, q⟩ := add l hl total
    exact ⟨.svm (l + n.toNat) (some (b, s)) y, by simp [creditTo], .token _ _ _ _ t hb hs hy, by simp only [enc, solRec, nar_wide, q],
      fun _ _ _ _ e => by cases e⟩
  | mint l b s y hl hb hs hy =>
    simp only [enc, solRec, List.cons.injEq, and_true] at e
    obtain ⟨_, rfl, rfl⟩ := e
    obtain ⟨t, q⟩ := add l hl total
    exact ⟨.mint (l + n.toNat) b s y, by simp [creditTo], .mint _ _ _ _ t hb hs hy, by simp only [enc, solRec, nar_wide, q],
      fun _ _ _ _ e => by cases e; exact ⟨l, rfl⟩⟩
  | vk v hv =>
    simp only [enc, solRec, List.cons.injEq, and_true] at e
    obtain ⟨_, _, rfl, _⟩ := e
    simp only at kind
    split at kind <;> exact absurd kind (by decide)

/-- **A deposit to a Solana account, or to an address where nothing is**: the kernel credits the one, and makes the other. -/
theorem credit_refines (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {c : Cx} {s : L2State} (h : Rel H Q c s)
    {k x m acc' : Dg} {there : Bool} {n : Word} (room : c.inbox + 1#64 ≠ 0#64) (amount : n.toNat < lim)
    (kind : m.a = 1#64 ∨ m.a = 2#64 ∨ m.a = 3#64) (fresh : there = false → x = emptyData ∧ m = ⟨1#64, 0#64, 0#64, 0#64⟩)
    (total : (m.b + n).toNat < lim) (held : (c.vault + n).toNat < lim)
    (old : ChainIn H Q Dg.zero (solRec k x m)) (new : ChainIn H Q Dg.zero (solRec k x ⟨m.a, m.b + n, m.c, m.d⟩))
    (put_ : Put H Q (slotOf k) (if there then chain H (solRec k x m) else Dg.zero) (chain H (solRec k x ⟨m.a, m.b + n, m.c, m.d⟩)) c.acc acc')
    {o : Option Digest} (next : cfg.deposits[s.inbox]? = some ⟨native, n.toNat, wide k, o, none⟩) :
    ∃ t, apply cfg be s .deposit = some t ∧ Rel H Q { c with acc := acc', inbox := c.inbox + 1#64, vault := c.vault + n } t := by
  obtain ⟨sibs, hl, p, p'⟩ := id put_
  have ht := h.within.ledger.tree
  have hr := h.acc
  rw [← hl] at ht hr
  obtain ⟨_, ev, _, _⟩ := path_opens nb ht p p' hr
  cases there with
  | true =>
    simp only [ite_true] at put_ ev
    obtain ⟨a, ga, ea⟩ := get_of_leaf nb old rfl h.good.ledger.keys h.within.ledger.records ev.symm
    obtain ⟨v, cv, gv, eq, mv⟩ := sol_credit (good_get h.good.ledger ga) ea kind amount total
    rw [← eq] at put_ new
    obtain ⟨_, _, gl, li, ha⟩ := ledger_put nb h.good.ledger h.within.ledger h.acc gv new (.inr ⟨_, rfl, old, rfl⟩) put_
    refine credited_rel bc h room amount held ?_ gl li (h.within.mints.put fun l b s d e => ?_) ha next
    · simp only [credited, bc.bridged, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, ga, cv]
    · obtain ⟨l', rfl⟩ := mv l b s d e
      exact h.within.mints _ (mem_of_get_at ga) _ _ _ _ rfl
  | false =>
    obtain ⟨rfl, rfl⟩ := fresh rfl
    simp only [Bool.false_eq_true, ite_false] at put_ ev
    have away := absent_of_leaf nb h.within.ledger.records ev.symm
    have eq : enc (wide k) (.svm n.toNat none (wide emptyData)) = solRec k emptyData ⟨1#64, 0#64 + n, 0#64, 0#64⟩ := by
      simp only [enc, solRec, nar_wide, w64_of, BitVec.zero_add]
    simp only at put_ new
    rw [← eq] at put_ new
    obtain ⟨_, _, gl, li, ha⟩ := ledger_put nb h.good.ledger h.within.ledger h.acc (.svm _ _ amount (narrow_wide _)) new (.inl rfl) put_
    refine credited_rel bc h room amount held ?_ gl li (h.within.mints.put fun _ _ _ _ e => by cases e) ha next
    have fr : free cfg (wide k) s.accounts = true := List.all_eq_true.2 fun e m => by
      rw [bc.place, bc.place, slot_wide]; simpa using away e m
    simp only [credited, bc.bridged, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, get_none away, fr, and_self, ite_true, bc.empty]

/-- **An account that comes down**: the kernel puts it at its address, with the data it left with. -/
theorem arrive_refines (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {c : Cx} {s : L2State} (h : Rel H Q c s)
    {k acc' what : Dg} {l n : Word} {there : Bool} (room : c.inbox + 1#64 ≠ 0#64) (amount : n.toNat < lim)
    (fresh : there = false → l = 0#64) (total : (l + n).toNat < lim) (held : (c.vault + n).toNat < lim)
    (old : ChainIn H Q Dg.zero (solRec k emptyData ⟨1#64, l, 0#64, 0#64⟩)) (new : ChainIn H Q Dg.zero (solRec k what ⟨1#64, l + n, 0#64, 0#64⟩))
    (put_ : Put H Q (slotOf k) (if there then chain H (solRec k emptyData ⟨1#64, l, 0#64, 0#64⟩) else Dg.zero)
      (chain H (solRec k what ⟨1#64, l + n, 0#64, 0#64⟩)) c.acc acc')
    (next : cfg.deposits[s.inbox]? = some ⟨native, n.toNat, wide k, none, some (wide what)⟩) :
    ∃ t, apply cfg be s .deposit = some t ∧ Rel H Q { c with acc := acc', inbox := c.inbox + 1#64, vault := c.vault + n } t := by
  obtain ⟨sibs, hl, p, p'⟩ := id put_
  have ht := h.within.ledger.tree
  have hr := h.acc
  rw [← hl] at ht hr
  obtain ⟨_, ev, _, _⟩ := path_opens nb ht p p' hr
  -- What is there after, as the kernel has it.
  have made : ∀ a : Nat, a < lim → w64 a = l + n → enc (wide k) (.svm a none (wide what)) = solRec k what ⟨1#64, l + n, 0#64, 0#64⟩ := by
    intro a _ e; simp only [enc, solRec, nar_wide, e]
  cases there with
  | true =>
    simp only [ite_true] at put_ ev
    obtain ⟨a, ga, ea⟩ := get_of_leaf nb old rfl h.good.ledger.keys h.within.ledger.records ev.symm
    have good := good_get h.good.ledger ga
    obtain ⟨m, rfl, hm, em⟩ : ∃ m : Nat, a = .svm m none (wide emptyData) ∧ m < lim ∧ w64 m = l := by
      cases good with
      | svm m y hm hy =>
        simp only [enc, solRec, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at ea
        exact ⟨m, by rw [hy, ea.2.1], hm, ea.2.2⟩
      | token m b x y hm hb hx hy => simp only [enc, solRec, List.cons.injEq, Dg.mk.injEq] at ea; exact absurd ea.2.2.1.1 (by decide)
      | mint m b x y hm hb hx hy => simp only [enc, solRec, List.cons.injEq, Dg.mk.injEq] at ea; exact absurd ea.2.2.1.1 (by decide)
      | vk v hv =>
        simp only [enc, solRec, List.cons.injEq, Dg.mk.injEq] at ea
        have := ea.2.2.1.1
        split at this <;> exact absurd this (by decide)
    have sum : m + n.toNat < lim ∧ w64 (m + n.toNat) = l + n := by
      have a₁ := lt_lim amount
      have a₂ : m < 4611686018427387904 := hm
      refine ⟨?_, by rw [w64, BitVec.ofNat_add, ← em]; exact congrArg _ (w64_of n)⟩
      rw [← em, BitVec.toNat_add, lim_word hm, Nat.mod_eq_of_lt (by omega)] at total; exact total
    rw [← made _ sum.1 sum.2] at put_ new
    obtain ⟨_, _, gl, li, ha⟩ := ledger_put nb h.good.ledger h.within.ledger h.acc (.svm _ _ sum.1 (narrow_wide _)) new (.inr ⟨_, rfl, old, rfl⟩) put_
    refine credited_rel bc h room amount held ?_ gl li (h.within.mints.put fun _ _ _ _ e => by cases e) ha next
    simp only [credited, arrived, bc.bridged, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, ga, bc.empty, and_self, ite_true]
  | false =>
    obtain rfl := fresh rfl
    simp only [Bool.false_eq_true, ite_false] at put_ ev
    have away := absent_of_leaf nb h.within.ledger.records ev.symm
    rw [← made n.toNat amount (by rw [BitVec.zero_add, w64_of])] at put_ new
    obtain ⟨_, _, gl, li, ha⟩ := ledger_put nb h.good.ledger h.within.ledger h.acc (.svm _ _ amount (narrow_wide _)) new (.inl rfl) put_
    refine credited_rel bc h room amount held ?_ gl li (h.within.mints.put fun _ _ _ _ e => by cases e) ha next
    have fr : free cfg (wide k) s.accounts = true := List.all_eq_true.2 fun e m => by
      rw [bc.place, bc.place, slot_wide]; simpa using away e m
    simp only [credited, arrived, bc.bridged, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, get_none away, fr, and_self, ite_true]

/-- An entry leaves the queue and nothing else changes. -/
theorem back_rel {c : Cx} {s : L2State} (h : Rel H Q c s) (room : c.inbox + 1#64 ≠ 0#64) {d : Deposit} (next : cfg.deposits[s.inbox]? = some d)
    (may : credited cfg s.accounts d = none ∨ d.call.isSome = true ∨ d.account.isSome = true) :
    ∃ t, apply cfg be s (.refund d) = some t ∧ Rel H Q { c with inbox := c.inbox + 1#64 } t := by
  have ei := succ_word room
  refine ⟨{ s with inbox := s.inbox + 1 }, by simp only [apply]; rw [ite_eq_left ⟨next, may⟩], ?_⟩
  refine ⟨⟨h.good.ledger, h.good.done, h.good.registry, h.good.vault, h.good.fees, ?_, h.good.slot, h.good.bond⟩,
    ⟨h.within.ledger, h.within.done, h.within.registry, h.within.mints⟩, h.acc, h.done, h.reg, h.vault, h.fees, ?_, h.slot, h.bond⟩
  · show s.inbox + 1 < 2 ^ 64
    rw [h.inbox, ← ei]; exact BitVec.isLt _
  · show s.inbox + 1 = _
    rw [ei, h.inbox]

/-- **A deposit paid back**: another account has the place, so the kernel credits none and lets it leave. -/
theorem refund_refines (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {c : Cx} {s : L2State} (h : Rel H Q c s) {k j x m fl cm pt r : Dg} {n : Word}
    (room : c.inbox + 1#64 ≠ 0#64) (other : j ≠ k) (leaf : ChainIn H Q Dg.zero [j, x, m, fl, cm, pt])
    (taken : Put H Q (slotOf k) (chain H [j, x, m, fl, cm, pt]) (chain H [j, x, m, fl, cm, pt]) c.acc r)
    (next : cfg.deposits[s.inbox]? = some ⟨native, n.toNat, wide k, none, none⟩) :
    ∃ t, apply cfg be s (.refund ⟨native, n.toNat, wide k, none, none⟩) = some t ∧ Rel H Q { c with inbox := c.inbox + 1#64 } t := by
  obtain ⟨sibs, hl, p, p'⟩ := taken
  have ht := h.within.ledger.tree
  have hr := h.acc
  rw [← hl] at ht hr
  obtain ⟨_, ev, _, _⟩ := path_opens nb ht p p' hr
  obtain ⟨⟨e, me, _, pl⟩, none_⟩ := taken_by nb h.good.ledger h.within.ledger.records leaf rfl ev.symm
  have un : credited cfg s.accounts ⟨native, n.toNat, wide k, none, none⟩ = none :=
    (native_uncredited rfl (by rw [bc.bridged]; rfl) rfl).2 ⟨none_ other, Bool.eq_false_iff.2 fun f => by
      have := List.all_eq_true.1 f e me
      rw [bc.place, bc.place, slot_wide, pl] at this; simp at this⟩
  exact back_rel h room next (.inl un)

/-- **Tokens paid back**: the ledger does not bridge the asset, so the kernel credits nobody and lets the entry leave. -/
theorem tokens_refines (bc : BookCfg H Q cfg) {c : Cx} {s : L2State} (h : Rel H Q c s) {k mint : Dg} {n : Word} (room : c.inbox + 1#64 ≠ 0#64)
    (next : cfg.deposits[s.inbox]? = some ⟨mintAsset mint, n.toNat, wide k, none, none⟩) :
    ∃ t, apply cfg be s (.refund ⟨mintAsset mint, n.toNat, wide k, none, none⟩) = some t ∧ Rel H Q { c with inbox := c.inbox + 1#64 } t :=
  back_rel h room next (.inl (by simp [credited, bc.unbridged]))

theorem register_refines (nb : ¬ Broken H Q) {c : Cx} {s : L2State} (h : Rel H Q c s) {vk reg' : Dg} (some_ : vk.a ≠ 0#64)
    (put_ : Put H Q (slotOf vk) Dg.zero vk c.reg reg') :
    ∃ t, apply cfg be s (.register (wide vk)) = some t ∧ Rel H Q { c with reg := reg' } t := by
  have fresh := set_put nb h.good.registry h.within.registry (fun e => some_ (by rw [e]; rfl)) h.reg put_
  exact ⟨_, rfl, ⟨h.good.ledger, h.good.done, fresh.2.1, h.good.vault, h.good.fees, h.good.inbox, h.good.slot, h.good.bond⟩,
    ⟨h.within.ledger, h.within.done, fresh.2.2.1, h.within.mints.cons _⟩, h.acc, h.done, fresh.2.2.2, h.vault, h.fees, h.inbox, h.slot, h.bond⟩

/-- A record of lamports alone is a wallet's. -/
theorem wallet_of_enc {k : Key} {a : Account} {l : Word} (good : GoodAcc a) (e : enc k a = solRec (nar k) emptyData ⟨1#64, l, 0#64, 0#64⟩) :
    ∃ m : Nat, a = .svm m none (wide emptyData) ∧ m < lim ∧ w64 m = l := by
  cases good with
  | svm m y hm hy =>
    simp only [enc, solRec, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at e
    exact ⟨m, by rw [hy, e.1], hm, e.2⟩
  | token m b x y hm hb hx hy => simp only [enc, solRec, List.cons.injEq, Dg.mk.injEq] at e; exact absurd e.2.2.1.1 (by decide)
  | mint m b x y hm hb hx hy => simp only [enc, solRec, List.cons.injEq, Dg.mk.injEq] at e; exact absurd e.2.2.1.1 (by decide)
  | vk v hv =>
    simp only [enc, solRec, List.cons.injEq, Dg.mk.injEq] at e
    have := e.2.2.1.1
    split at this <;> exact absurd this (by decide)

/-- **An account that is made**: the kernel makes it at the same address, with the lamports that were there. -/
theorem create_refines [Nonempty P] (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {c : Cx} {s : L2State} (h : Rel H Q c s)
    {k vk fl cm acc' r : Dg} {floored there : Bool} {number l : Word}
    (some_ : vk ≠ Dg.zero) (plain : floored = false → fl = Dg.zero) (known : Put H Q (slotOf vk) vk vk c.reg r)
    (home : ChainIn H Q Dg.zero (homeOf floored vk fl cm number)) (at_ : k = chain H (homeOf floored vk fl cm number))
    (old : ChainIn H Q Dg.zero (solRec k emptyData ⟨1#64, l, 0#64, 0#64⟩))
    (new : ChainIn H Q Dg.zero [k, vk, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩, fl, cm, if there then ⟨1#64, l, 0#64, 0#64⟩ else Dg.zero])
    (put_ : Put H Q (slotOf k) (if there then chain H (solRec k emptyData ⟨1#64, l, 0#64, 0#64⟩) else Dg.zero)
      (chain H [k, vk, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩, fl, cm, if there then ⟨1#64, l, 0#64, 0#64⟩ else Dg.zero]) c.acc acc')
    (hf : ChainIn H Q Dg.zero (floorOf fl vk)) (held : ∀ x ∈ (if floored then [chain H (floorOf fl vk)] else []), Held H Q be c.inst x) :
    ∃ a t, exitsOf a = [] ∧ apply cfg be s a = some t ∧ Rel H Q { c with acc := acc' } t := by
  obtain ⟨sibs, hl, p, p'⟩ := id put_
  have ht := h.within.ledger.tree
  have hr := h.acc
  rw [← hl] at ht hr
  obtain ⟨_, ev, _, _⟩ := path_opens nb ht p p' hr
  -- What was there, and what the account has of it.
  obtain ⟨port, wait, gp, ep, was⟩ : ∃ port : Balances, waiting cfg (get (wide k) s.accounts) = some port ∧ GoodPort port ∧
      portW port = (if there then ⟨1#64, l, 0#64, 0#64⟩ else Dg.zero) ∧
      ((if there then chain H (solRec k emptyData ⟨1#64, l, 0#64, 0#64⟩) else Dg.zero) = Dg.zero ∨
        ∃ R, R.head? = some k ∧ ChainIn H Q Dg.zero R ∧ (if there then chain H (solRec k emptyData ⟨1#64, l, 0#64, 0#64⟩) else Dg.zero) = chain H R) := by
    cases there with
    | true =>
      simp only [ite_true] at ev ⊢
      obtain ⟨a, ga, ea⟩ := get_of_leaf nb old rfl h.good.ledger.keys h.within.ledger.records ev.symm
      obtain ⟨m, rfl, hm, em⟩ := wallet_of_enc (good_get h.good.ledger ga) (by rw [nar_wide]; exact ea)
      exact ⟨[(native, (m : Int))], by rw [ga]; simp [waiting, bc.empty], .one m hm, by simp only [portW, ofInt_nat, em], .inr ⟨_, rfl, old, rfl⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ev ⊢
      exact ⟨[], by rw [get_none (absent_of_leaf nb h.within.ledger.records ev.symm)]; rfl, .none, rfl, .inl trivial⟩
  let v : VkAccount := ⟨wide vk, if floored then some (wide fl) else none, wide cm, port, 0⟩
  have fv : ∀ f, v.floor = some f → Narrow f := by
    intro f e
    cases floored with
    | true => rw [← Option.some.inj e]; exact narrow_wide _
    | false => cases e
  have gv : GoodVk v := ⟨narrow_wide _, fv, narrow_wide _, Nat.two_pow_pos 64, gp⟩
  have eq : enc (wide k) (.vk v) = [k, vk, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩, fl, cm,
      if there then ⟨1#64, l, 0#64, 0#64⟩ else Dg.zero] := by
    rw [← ep]
    cases floored with
    | true => simp [enc, v, nar_wide, w64]
    | false => rw [plain rfl]; simp [enc, v, nar_wide, w64]
  rw [← eq] at new put_
  obtain ⟨_, _, gl, li, ha⟩ := ledger_put nb h.good.ledger h.within.ledger h.acc (.vk _ gv) new was put_
  have mem := set_mem nb (fun y m => (h.good.registry.all y m).1) h.within.registry h.reg some_ known
  have adm : ∃ q, admits be v.floor (wide vk) q = true := by
    cases floored with
    | true => exact floor_held (held_list nb hf (held _ (by simp)))
    | false => exact ⟨Classical.choice ‹_›, rfl⟩
  obtain ⟨q, hq⟩ := adm
  have eh : cfg.home (wide vk) v.floor (wide cm) number.toNat = wide k := by rw [at_]; exact bc.home floored vk fl cm number plain home
  refine ⟨.create (wide vk) v.floor (wide cm) number.toNat q, { s with accounts := put (wide k) (.vk v) s.accounts }, rfl, ?_, ?_⟩
  · simp only [apply, eh, wait, List.contains_iff_mem.2 mem, hq, Bool.and_self, ite_true]; rfl
  · exact ⟨⟨gl, h.good.done, h.good.registry, h.good.vault, h.good.fees, h.good.inbox, h.good.slot, h.good.bond⟩,
      ⟨li, h.within.done, h.within.registry, h.within.mints.put fun _ _ _ _ e => by cases e⟩, ha, h.done, h.reg, h.vault, h.fees, h.inbox,
      h.slot, h.bond⟩

theorem upgrade_refines (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {c : Cx} {s : L2State} (h : Rel H Q c s) (sigs : TakesSigs H Q be c.inst)
    {k vk m fl cm pt vk' acc' done' r : Dg} {signed : Bool} {n : Word} (turn : MayBe m.b n) (tag : m.a = tagPlain ∨ m.a = tagFloor) (room : nextFirst n ≠ 0#64) (some_ : vk' ≠ Dg.zero)
    (known : Put H Q (slotOf vk') vk' vk' c.reg r)
    (old : ChainIn H Q Dg.zero [k, vk, m, fl, cm, pt])
    (new : ChainIn H Q Dg.zero [k, vk', ⟨m.a, nextFirst n, m.c, m.d⟩, fl, cm, pt])
    (put_ : Put H Q (slotOf k) (chain H [k, vk, m, fl, cm, pt]) (chain H [k, vk', ⟨m.a, nextFirst n, m.c, m.d⟩, fl, cm, pt]) c.acc acc')
    (hu : ChainIn H Q Dg.zero (handoverOf k vk' n)) (hc : ChainIn H Q Dg.zero (consentOf vk (chain H (handoverOf k vk' n))))
    (hf : ChainIn H Q Dg.zero (floorOf fl vk'))
    (putDone : Put H Q (slotOf (chain H (handoverOf k vk' n))) Dg.zero (chain H (handoverOf k vk' n)) c.done done')
    (sig : signed = true → n.toNat % 2 ^ keyDepth < changeKeys ∧ ∃ ps path, SigOk H Q vk n.toNat (chain H (changeOf H vk k vk' n c.inst)) ps path)
    (held : ∀ x ∈ (if signed then [] else [chain H (consentOf vk (chain H (handoverOf k vk' n)))]) ++ (if m.a = tagFloor then [chain H (floorOf fl vk')] else []),
      Held H Q be c.inst x) :
    ∃ a t, exitsOf a = [] ∧ apply cfg be s a = some t ∧ Rel H Q { c with acc := acc', done := done' } t := by
  obtain ⟨sibs, hl, p, p'⟩ := id put_
  have ht := h.within.ledger.tree
  have hr := h.acc
  rw [← hl] at ht hr
  obtain ⟨_, ev, _, _⟩ := path_opens nb ht p p' hr
  obtain ⟨a, ga, ea⟩ := get_of_leaf nb old rfl h.good.ledger.keys h.within.ledger.records ev.symm
  obtain ⟨v, rfl, gv, b⟩ := vk_of_enc (good_get h.good.ledger ga) ea tag
  have enew := enc_vk (vk' := vk') (cm' := cm) (p := v.port) (n := firstOfNext n.toNat) b ea (nextFirst_toNat room)
  rw [b.port] at enew
  have nlt : firstOfNext n.toNat < 2 ^ 64 := by rw [← nextFirst_toNat room]; exact BitVec.isLt _
  rw [← enew] at put_ new
  have gnew : GoodVk { v with vk := wide vk', commitment := wide cm, port := v.port, nonce := firstOfNext n.toNat } :=
    ⟨narrow_wide vk', gv.floor, narrow_wide cm, nlt, gv.port⟩
  obtain ⟨_, _, gl, li, ha⟩ := ledger_put nb h.good.ledger h.within.ledger h.acc (.vk _ gnew) new (.inr ⟨_, rfl, old, rfl⟩) put_
  have fresh := set_put nb h.good.done h.within.done (chain_ne_zero nb hu (by simp [handoverOf])) h.done putDone
  have mem := set_mem nb (fun y m => (h.good.registry.all y m).1) h.within.registry h.reg some_ known
  have agreed : ∃ p, be.handover (wide vk) (wide (chain H (handoverOf k vk' n))) (wide k) n.toNat (wide vk') p = true := by
    cases signed with
    | true => obtain ⟨few, ps, path, ok⟩ := sig rfl; exact sigs.change _ _ _ _ _ _ few hu ok
    | false => exact consent_held nb hu (held_list nb hc (held _ (List.mem_append_left _ List.mem_cons_self)))
  obtain ⟨auth, hauth⟩ := agreed
  have adm : ∃ q, admits be v.floor (wide vk') q = true := by
    by_cases t : m.a = tagFloor
    · obtain ⟨q, hq⟩ := floor_held (held_list nb hf (held _ (by simp [t])))
      exact ⟨q, by rw [b.floor t]; exact hq⟩
    · exact ⟨auth, by rw [b.plain t]; rfl⟩
  obtain ⟨q, hq⟩ := adm
  have hand : cfg.handoverTx (wide k) n.toNat (wide vk') = wide (chain H (handoverOf k vk' n)) := bc.handover k vk' n
  have count : v.nonce + (n.toNat - m.b.toNat) = n.toNat := by rw [b.nonce]; exact Nat.add_sub_of_le turn.later
  have same : ({ v with vk := wide vk', commitment := wide cm, port := v.port, nonce := firstOfNext n.toNat } : VkAccount) =
      { v with vk := wide vk', nonce := firstOfNext n.toNat } := by rw [← b.commitment]
  rw [same] at gl li ha
  refine ⟨.upgrade (wide k) (wide vk') (n.toNat - m.b.toNat) auth q,
    { s with accounts := put (wide k) (.vk { v with vk := wide vk', nonce := firstOfNext n.toNat }) s.accounts
             done := wide (chain H (handoverOf k vk' n)) :: s.done }, rfl, ?_, ?_⟩
  · simp only [apply, ga, count, hand, rekey]
    rw [← b.vk] at hauth
    rw [ite_eq_left]
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    exact ⟨⟨⟨⟨by simpa using fresh.1, List.contains_iff_mem.2 mem⟩, hauth⟩, hq⟩, by rw [b.nonce]; exact turn.own⟩
  · exact ⟨⟨gl, fresh.2.1, h.good.registry, h.good.vault, h.good.fees, h.good.inbox, h.good.slot, h.good.bond⟩,
      ⟨li, fresh.2.2.1, h.within.registry, h.within.mints.put fun _ _ _ _ e => by cases e⟩, ha, fresh.2.2.2, h.reg, h.vault, h.fees, h.inbox, h.slot, h.bond⟩

#assert_std_axioms Wrote.all tick_refines deposit_refines credit_refines arrive_refines refund_refines tokens_refines BookCfg.unbridged EntryIs.tokens register_refines create_refines upgrade_refines
  Rel.root

end PanZk.Zkvm.SolanaSquared.Book
