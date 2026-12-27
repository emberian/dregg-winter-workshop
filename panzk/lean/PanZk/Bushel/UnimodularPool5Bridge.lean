-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.UnimodularClearing
import PanZk.Pool.NoteLedger
import Dsig.Emit.TurboShake

/-!
# The settlement ledger over `DRGPOOL5` commitments and nullifiers

`UnimodularClearing` numbers its notes. A receiver sees neither numbers nor notes: it keeps a tree of commitments (`note5Commit`), the
roots it accepts, the batches with what was listed by commitment, and nullifiers. `Pool` is that state with the openings beside it, and
`Step` its checks: `SettlementLedger` of `pqois-clearing`, a deposit being a `DRGPOOL5` note whose tag is the digest of its terms
(`termsTag`) and its nullifier `settleNullifier`.

* `step_sim`, `run_sim`: each accepted act is one step of `CorruptStep` on the numbered ledger, whatever the committee listed; or
  something is `Broken`.
* `audited_run_conserves`: when each resolve is netted, in terms of the commitments listed, the vault is what the notes may take out.
* `settled_within_limit`: a deposit that settles does so within its own limit, whoever listed it.
* `nullifier_tells_exits`: a deposit's nullifier is in the list exactly when the deposit has left. So a table of the deposits that are in,
  by commitment, refuses the same exits.
* `one_opening`: a deposit's commitment has one holder, one payout owner and one order, so a slot of another holder cannot `BIND` it.

`Broken` is about finitely many things, those that the acts show (`Seen`): two blocks hashed collide, or one has the empty leaf's
digest; two terms have one tag, or one has the tag of a standard note; or a path shown has a node whose digest is another node's of the
tree. It says nothing of collisions that exist and nobody showed.
-/

namespace PanZk.Bushel.UnimodularPool5

open PanZk.Bushel.UnimodularClearing
open PanZk.Pool.NoteLedger (Word Note Asked Collide Input Notes Good Break leavesOf leaves_length input_unspent consume_ok)
open PanZk.Pool.PoolSpend (hash32Lo QuadStep StepWF pathRoot pathIdx poolLeaf pathQueries TraceCollision)
open PanZk.Pool.Pool5Spend

set_option autoImplicit false

/-! ## Words and digests -/

abbrev Digest := List Word

def zeros : Digest := List.replicate 4 0#64

/-- Words as one number. -/
def enc : List Word → Nat
  | [] => 0
  | w :: l => w.toNat + 2 ^ 64 * enc l

theorem enc_inj : ∀ {l m : List Word}, l.length = m.length → enc l = enc m → l = m
  | [], [], _, _ => rfl
  | v :: l, w :: m, len, h => by
    simp only [enc] at h
    have hv := v.isLt; have hw := w.isLt
    have e : v.toNat = w.toNat := by omega
    exact List.cons_eq_cons.2 ⟨BitVec.eq_of_toNat_eq e, enc_inj (by simpa using len) (by omega)⟩

def ascii (s : String) : List UInt8 := s.toList.map fun c => UInt8.ofNat c.toNat

/-- 32 bytes of `TurboSHAKE256` over any number of blocks, as four words. -/
def longHash (tag : List UInt8) (ws : List Word) : Digest :=
  let out := Dsig.Emit.turboShake256List (tag ++ ws.flatMap Dsig.Compiler.SlabKeccak.le8) 0x1F 32
  let word := fun i => BitVec.ofNat 64 (((out.drop i).take 8).foldr (fun b n => b.toNat + 256 * n) 0)
  [word 0, word 8, word 16, word 24]

/-- What a deposit is for. -/
structure Terms where
  market : Digest
  batch : Word
  pad : Word
  limit : Word
  lots : Word
  side : Word
  holder : Digest
  owner : Digest
  saltMoney : List Word
  saltGoods : List Word
  deriving DecidableEq

structure Terms.Shaped (T : Terms) : Prop where
  market : T.market.length = 4
  holder : T.holder.length = 4
  owner : T.owner.length = 4
  saltMoney : T.saltMoney.length = 3
  saltGoods : T.saltGoods.length = 3

/-- The 184 bytes of `DepositTerms::encode_184`. -/
def Terms.words (T : Terms) : List Word :=
  T.market ++ ([T.batch, T.pad, T.limit, T.lots, T.side] ++ (T.holder ++ (T.owner ++ (T.saltMoney ++ T.saltGoods))))

theorem Terms.words_length {T : Terms} (h : T.Shaped) : T.words.length = 23 := by
  simp [Terms.words, h.market, h.holder, h.owner, h.saltMoney, h.saltGoods]

theorem Terms.words_inj {T U : Terms} (ht : T.Shaped) (hu : U.Shaped) (h : T.words = U.words) : T = U := by
  obtain ⟨m, b, k, l, q, s, h₁, o, x, y⟩ := T; obtain ⟨m', b', k', l', q', s', h₁', o', x', y'⟩ := U
  obtain ⟨a₁, a₂, a₃, a₄, _⟩ := ht; obtain ⟨b₁, b₂, b₃, b₄, _⟩ := hu
  simp only at a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
  simp only [Terms.words] at h
  obtain ⟨e₁, h₂⟩ := List.append_inj h (a₁.trans b₁.symm)
  obtain ⟨e, h₃⟩ := List.append_inj h₂ rfl
  obtain ⟨e₂, h₄⟩ := List.append_inj h₃ (a₂.trans b₂.symm)
  obtain ⟨e₃, h₅⟩ := List.append_inj h₄ (a₃.trans b₃.symm)
  obtain ⟨e₄, e₅⟩ := List.append_inj h₅ (a₄.trans b₄.symm)
  subst e₁ e₂ e₃ e₄ e₅
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

/-- `DepositTerms::terms_tag`. -/
def tagOf (ws : List Word) : Digest := longHash (ascii "pqtr/settle/T/v1") ws
def termsTag (T : Terms) : Digest := tagOf T.words

def nfTag : List UInt8 := ascii "pqtr/settle/nf/v1"

/-- `settle_nullifier`: of a deposit's commitment, in one deployment. One block of 81 bytes. -/
def settleNullifier (cm scope : Digest) : Digest := hash32Lo nfTag (cm ++ scope)

theorem settleNullifier_bytes (cm scope : Digest) (hc : cm.length = 4) (hs : scope.length = 4) :
    nfTag.length + 8 * (cm ++ scope).length = 81 := by
  have : nfTag.length = 17 := by decide
  simp only [List.length_append]; omega

def Terms.sells (T : Terms) : Bool := T.side = 1#64

def Terms.abs (T : Terms) : DepositTerms := ⟨T.batch.toNat, T.limit.toNat, T.lots.toNat, T.sells, enc T.holder, enc T.owner⟩

/-! ## The state a receiver keeps, with the openings -/

/-- A note that was made: a standard one, or a deposit. -/
inductive Made where
  | plain (n : Note)
  | deposit (asset : Digest) (amount : Word) (salt : List Word) (T : Terms)

def Made.note : Made → Note
  | .plain n => n
  | .deposit a v s T => ⟨a, v, T.owner, termsTag T, s⟩

def Made.cm (m : Made) : Digest := m.note.cm

def Made.abs : Made → PoolNote
  | .plain n => .ordinary (enc n.asset) n.amount.toNat (enc n.owner)
  | .deposit a v _ T => .deposit (enc a) v.toNat T.abs

/-- `LiveSlotEntry`: a deposit's commitment, the value the committee opened, and the slot's public shift. -/
structure Listed where
  cm : Digest
  opened : Nat
  shift : Nat

inductive Stage where
  | opened
  | posting (p count hash : Nat)
  | resolved (p : Nat) (entries : List Listed)
  | dead

structure MarketOf where
  money : Digest
  goods : Digest
  moneyLength : money.length = 4
  goodsLength : goods.length = 4
  apart : money ≠ goods
  priceTable : Nat → Nat
  priceMono : ∀ l₁ l₂, l₁ ≤ l₂ → priceTable l₁ ≤ priceTable l₂
  lotAtoms : Nat
  lotAtomsPos : 0 < lotAtoms
  /-- The order of the field an order's pad is in. -/
  field : Nat
  resultDeadline : Nat
  postWindow : Nat

def MarketOf.abs (M : MarketOf) : Market where
  moneyAsset := enc M.money
  goodsAsset := enc M.goods
  distinctAssets := fun h => M.apart (enc_inj (M.moneyLength.trans M.goodsLength.symm) h)
  priceTable := M.priceTable
  priceMono := M.priceMono
  lotAtoms := M.lotAtoms
  lotAtomsPos := M.lotAtomsPos
  resultDeadline := M.resultDeadline
  postWindow := M.postWindow

/-- The lots a listed value stands for: the deposit's own pad taken off. -/
def MarketOf.lotsOf (M : MarketOf) (T : Terms) (e : Listed) : Nat := (e.opened + e.shift + (M.field - T.pad.toNat)) % M.field

/-- The note holds what its order may cost. -/
def MarketOf.Backed (M : MarketOf) (a : Digest) (v : Word) (T : Terms) : Prop :=
  (enc a, v.toNat) = worstCaseCollateral M.abs T.limit.toNat T.lots.toNat T.sells

/-- What a listed deposit is paid. -/
def MarketOf.pays (M : MarketOf) (T : Terms) (p : Nat) (e : Listed) : Nat × Nat :=
  payoutAmounts M.abs T.limit.toNat T.lots.toNat T.sells p (totalOrderFill T.limit.toNat T.lots.toNat p (M.lotsOf T e))

def lookup (cm : Digest) : List Listed → Option Listed
  | [] => none
  | e :: l => if e.cm = cm then some e else lookup cm l

structure Pool where
  made : List Made
  /-- The places of the standard notes spent, and of the deposits that left. -/
  used : List Nat
  gone : List Nat
  /-- The nullifiers of each. -/
  spent : List Digest
  nfs : List Digest
  anchors : List Digest
  batches : Nat → Stage
  vault : Nat → Nat

def Pool.notes (P : Pool) : Notes := ⟨P.made.map Made.note, P.used, P.spent, P.anchors⟩

def Pool.empty (d : Nat) : Pool := ⟨[], [], [], [], [], [pool5Root d (leavesOf [])], fun _ => .opened, fun _ => 0⟩

def Pool.grow (d : Nat) (P : Pool) (l : List Made) : Pool :=
  { P with made := P.made ++ l, anchors := pool5Root d (leavesOf ((P.made ++ l).map Made.note)) :: P.anchors }

/-- No commitment is in the tree twice. -/
def Distinct (l : List Made) : Prop := l.Pairwise fun m n => m.cm ≠ n.cm

/-! ## Acts -/

variable {d : Nat} {scope : List Word}

/-- A deposit opened, with its path. -/
structure Shown where
  asset : Digest
  amount : Word
  salt : List Word
  T : Terms
  leaf : Nat
  path : List QuadStep

def Shown.made (w : Shown) : Made := .deposit w.asset w.amount w.salt w.T

/-- The opening's shape, and that its path is one of the tree's depth under a kept root. -/
structure Shown.Ok (d : Nat) (anchors : List Digest) (w : Shown) : Prop where
  asset : w.asset.length = 4
  salt : w.salt.length = 3
  terms : w.T.Shaped
  depth : w.path.length = d
  steps : ∀ s ∈ w.path, StepWF s
  place : pathIdx w.path 0 = w.leaf
  known : pathRoot w.path w.made.cm ∈ anchors

inductive Act (d : Nat) (scope : List Word) where
  | shield (n : Note)
  | deposit (x : Input d scope) (amount : Word) (T : Terms) (salt change : List Word)
  | post (b p count hash now : Nat)
  | resolve (b p : Nat) (entries : List Listed) (now : Nat)
  | kill (b now : Nat) (stop : Bool)
  | settle (w : Shown) (money goods : Word)
  | refund (w : Shown)

def changeOf (x : Input d scope) (amount : Word) (salt : List Word) : Note :=
  ⟨x.note.asset, x.note.amount - amount, x.note.owner, zeros, salt⟩
def paidMoney (M : MarketOf) (T : Terms) (v : Word) : Note := ⟨M.money, v, T.owner, zeros, T.saltMoney⟩
def paidGoods (M : MarketOf) (T : Terms) (v : Word) : Note := ⟨M.goods, v, T.owner, zeros, T.saltGoods⟩
def paidBack (w : Shown) : Note := ⟨w.asset, w.amount, w.T.owner, zeros, w.T.saltMoney⟩

/-- The notes an act makes. -/
def Act.outs (M : MarketOf) : Act d scope → List Made
  | .shield n => [.plain n]
  | .deposit x v T s c => [.deposit x.note.asset v s T, .plain (changeOf x v c)]
  | .settle w m g => [.plain (paidMoney M w.T m), .plain (paidGoods M w.T g)]
  | .refund w => [.plain (paidBack w)]
  | _ => []

/-- Finitely many blocks, terms, spends and paths. -/
structure Seen (d : Nat) (scope : List Word) where
  blocks : List (List UInt8 × List Word)
  terms : List (List Word)
  inputs : List (Input d scope)
  paths : List (List QuadStep × Digest)

def Seen.asked (W : Seen d scope) : Asked := fun t b => (t, b) ∈ W.blocks

/-- What an act shows: the blocks it hashed, its paths aside, and those. -/
def Act.seen (M : MarketOf) (t : Act d scope) : Seen d scope :=
  let outs := (t.outs M).map fun m => (note5Tag, m.note.block)
  match t with
  | .deposit x _ T _ _ =>
    ⟨(pk5Tag, x.opened.skSpend) :: (own5Tag, pkPrf5 x.opened.skSpend ++ x.opened.guardRoot) :: (note5Tag, x.note.block) :: outs, [T.words], [x], []⟩
  | .settle w _ _ => ⟨(note5Tag, w.made.note.block) :: (nfTag, w.made.cm ++ scope) :: outs, [w.T.words], [], [(w.path, w.made.cm)]⟩
  | .refund w => ⟨(note5Tag, w.made.note.block) :: (nfTag, w.made.cm ++ scope) :: outs, [w.T.words], [], [(w.path, w.made.cm)]⟩
  | _ => ⟨outs, [], [], []⟩

structure Seen.Has (W V : Seen d scope) : Prop where
  blocks : ∀ x ∈ V.blocks, x ∈ W.blocks
  terms : ∀ x ∈ V.terms, x ∈ W.terms
  inputs : ∀ x ∈ V.inputs, x ∈ W.inputs
  paths : ∀ x ∈ V.paths, x ∈ W.paths

def Seen.none : Seen d scope := ⟨[], [], [], []⟩
def Seen.join (V W : Seen d scope) : Seen d scope := ⟨V.blocks ++ W.blocks, V.terms ++ W.terms, V.inputs ++ W.inputs, V.paths ++ W.paths⟩

/-- What some acts show. -/
def seenOf (M : MarketOf) : List (Act d scope) → Seen d scope
  | [] => .none
  | t :: ts => (t.seen M).join (seenOf M ts)

/-- One of the things seen is broken, against the tree over a prefix of `made`. -/
def Broken (W : Seen d scope) (made : List Note) : Prop :=
  Collide W.asked ∨
  (∃ a ∈ W.terms, (∃ b ∈ W.terms, a ≠ b ∧ tagOf a = tagOf b) ∨ tagOf a = zeros) ∨
  (∃ x ∈ W.inputs, ∃ k, x.anchor = pool5Root d (leavesOf (made.take k)) ∧
    PathsCollide d (leavesOf (made.take k)) x.note.cm x.opened.leafIdx.toNat) ∨
  ∃ q ∈ W.paths, ∃ k, pathRoot q.1 q.2 = pool5Root d (leavesOf (made.take k)) ∧
    TraceCollision (pathQueries (poolLeaf (leavesOf (made.take k))) q.1 q.2 0)

/-- The receiver's checks. `scope` is of the deployment. What `SettlementLedger` checks beyond them (that the terms name this market, the
field's bounds, the hash chain of the entries) refuses more and is left out. -/
inductive Step (M : MarketOf) : Pool → Act d scope → Pool → Prop
  | shield (P : Pool) (n : Note) (standard : n.tag = zeros) (shaped : n.Shaped) (new : Distinct (P.made ++ [.plain n])) :
      Step M P (.shield n) { P.grow d [.plain n] with vault := updVault P.vault (enc n.asset) n.amount.toNat }
  | deposit (P : Pool) (x : Input d scope) (v : Word) (T : Terms) (s c : List Word) (real : x.opened.isDummy = false)
      (known : x.anchor ∈ P.anchors) (fresh : x.nf ∉ P.spent) (le : v.toNat ≤ x.note.amount.toNat)
      (opened : P.batches T.batch.toNat = .opened) (terms : T.Shaped) (hs : s.length = 3) (hc : c.length = 3)
      (new : Distinct (P.made ++ [.deposit x.note.asset v s T, .plain (changeOf x v c)])) :
      Step M P (.deposit x v T s c) { P.grow d [.deposit x.note.asset v s T, .plain (changeOf x v c)] with
        used := x.opened.leafIdx.toNat :: P.used, spent := x.nf :: P.spent }
  | post (P : Pool) (b p count hash now : Nat) (opened : P.batches b = .opened) (early : now < M.resultDeadline) :
      Step M P (.post b p count hash now) { P with batches := fun x => if x = b then .posting p count hash else P.batches x }
  | resolve (P : Pool) (b p now : Nat) (es : List Listed) (unresolved : P.batches b = .opened ∨ ∃ p c h, P.batches b = .posting p c h)
      (early : now < M.resultDeadline + M.postWindow) :
      Step M P (.resolve b p es now) { P with batches := fun x => if x = b then .resolved p es else P.batches x }
  | kill (P : Pool) (b now : Nat) (stop : Bool)
      (late : match P.batches b with
        | .opened => stop = true ∨ M.resultDeadline ≤ now
        | .posting _ _ _ => stop = true ∨ M.resultDeadline + M.postWindow ≤ now
        | .dead => True
        | .resolved _ _ => False) :
      Step M P (.kill b now stop) { P with batches := fun x => if x = b then .dead else P.batches x }
  | settle (P : Pool) (w : Shown) (m g : Word) (p : Nat) (es : List Listed) (e : Listed) (ok : w.Ok d P.anchors)
      (fresh : settleNullifier w.made.cm scope ∉ P.nfs) (resolved : P.batches w.T.batch.toNat = .resolved p es)
      (listed : lookup w.made.cm es = some e) (backed : M.Backed w.asset w.amount w.T)
      (money : m.toNat = (M.pays w.T p e).1) (goods : g.toNat = (M.pays w.T p e).2)
      (new : Distinct (P.made ++ [.plain (paidMoney M w.T m), .plain (paidGoods M w.T g)])) :
      Step M P (.settle w m g) { P.grow d [.plain (paidMoney M w.T m), .plain (paidGoods M w.T g)] with
        gone := w.leaf :: P.gone, nfs := settleNullifier w.made.cm scope :: P.nfs }
  | refund (P : Pool) (w : Shown) (ok : w.Ok d P.anchors) (fresh : settleNullifier w.made.cm scope ∉ P.nfs)
      (exit : P.batches w.T.batch.toNat = .dead ∨
        (∃ p es, P.batches w.T.batch.toNat = .resolved p es ∧ lookup w.made.cm es = none) ∨
        ∃ p es, P.batches w.T.batch.toNat = .resolved p es ∧ ¬ M.Backed w.asset w.amount w.T)
      (new : Distinct (P.made ++ [.plain (paidBack w)])) :
      Step M P (.refund w) { P.grow d [.plain (paidBack w)] with
        gone := w.leaf :: P.gone, nfs := settleNullifier w.made.cm scope :: P.nfs }

/-- Check freshness across old and new notes and within the outputs.
A duplicate commitment is forbidden even for different openings. -/
def checkOutputs (P : Pool) (l : List Made) : Bool :=
  decide ((P.made.map Made.cm ++ l.map Made.cm).Nodup)

theorem checked_distinct {P : Pool} {l : List Made} (ok : checkOutputs P l = true) :
    Distinct (P.made ++ l) := by
  unfold checkOutputs at ok
  rw [← List.map_append] at ok
  have nd := of_decide_eq_true ok
  unfold List.Nodup at nd
  exact List.pairwise_map.mp nd

/-- The receiver's shield arm, including the standard-tag and shape checks. -/
def Pool.shield? (d : Nat) (P : Pool) (n : Note) : Option Pool :=
  if n.tag = zeros ∧ n.asset.length = 4 ∧ n.owner.length = 4 ∧ n.tag.length = 4 ∧
      n.salt.length = 3 ∧ checkOutputs P [.plain n] = true then
    some { P.grow d [.plain n] with vault := updVault P.vault (enc n.asset) n.amount.toNat }
  else none

theorem shield_step {P P' : Pool} {n : Note} (M : MarketOf) (ok : P.shield? d n = some P') :
    Step M P (Act.shield (d := d) (scope := scope) n) P' := by
  unfold Pool.shield? at ok
  split at ok
  · rename_i checks
    cases ok
    obtain ⟨standard, asset, owner, tag, salt, fresh⟩ := checks
    exact .shield _ _ standard ⟨asset, owner, tag, salt⟩ (checked_distinct fresh)
  · cases ok

/-! ## What stays true -/

def Made.Ok (W : Seen d scope) : Made → Prop
  | .plain n => n.tag = zeros
  | .deposit _ _ _ T => T.Shaped ∧ T.words ∈ W.terms

structure Inv (W : Seen d scope) (P : Pool) : Prop where
  notes : Good W.asked d scope P.notes
  distinct : Distinct P.made
  made : ∀ m ∈ P.made, m.Ok W
  used : ∀ i ∈ P.used, ∃ n, P.made[i]? = some (.plain n)
  gone : ∀ i ∈ P.gone, ∃ a v s T, P.made[i]? = some (.deposit a v s T) ∧ settleNullifier (Made.deposit a v s T).cm scope ∈ P.nfs
  nfs : ∀ nf ∈ P.nfs, ∃ i ∈ P.gone, ∃ m, P.made[i]? = some m ∧ nf = settleNullifier m.cm scope ∧ (nfTag, m.cm ++ scope) ∈ W.blocks

theorem empty_inv (W : Seen d scope) : Inv W (.empty d) where
  notes := ⟨fun _ h => by simp [Pool.notes, Pool.empty] at h,
    fun a h => ⟨0, by simpa [Pool.notes, Pool.empty] using h⟩, fun _ h => by simp [Pool.notes, Pool.empty] at h⟩
  distinct := List.Pairwise.nil
  made := fun _ h => by simp [Pool.empty] at h
  used := fun _ h => by simp [Pool.empty] at h
  gone := fun _ h => by simp [Pool.empty] at h
  nfs := fun _ h => by simp [Pool.empty] at h

theorem made_kept {l m : List Made} {i : Nat} {x : Made} (h : l[i]? = some x) : (l ++ m)[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem Made.cm_length (m : Made) : m.cm.length = 4 := rfl

/-- A shown opening is a deposit that was made, at the place its path says; or something is broken. -/
theorem shown_is_made {W : Seen d scope} {P : Pool} (inv : Inv W P) {w : Shown} (ok : w.Ok d P.anchors)
    (note : (note5Tag, w.made.note.block) ∈ W.blocks) (terms : w.T.words ∈ W.terms) (path : (w.path, w.made.cm) ∈ W.paths) :
    P.made[w.leaf]? = some w.made ∨ Broken W (P.made.map Made.note) := by
  have shaped : w.made.note.Shaped := ⟨ok.asset, ok.terms.owner, rfl, ok.salt⟩
  rcases inv.notes.opened_at (a := pathRoot w.path w.made.cm) (n := w.made.note) (i := w.leaf) ok.known shaped note
    ⟨w.path, ok.depth, ok.steps, rfl, ok.place⟩ with h | c | ⟨k, root, c⟩
  · simp only [Pool.notes, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, e⟩ := h
    have okm := inv.made m (List.mem_of_getElem? hm)
    cases m with
    | plain n =>
      have : n.tag = termsTag w.T := congrArg Note.tag e
      exact .inr (.inr (.inl ⟨_, terms, .inr (this.symm.trans okm)⟩))
    | deposit a v s T =>
      have ea : a = w.asset := congrArg Note.asset e
      have ev : v = w.amount := congrArg Note.amount e
      have es : s = w.salt := congrArg Note.salt e
      have et : termsTag T = termsTag w.T := congrArg Note.tag e
      by_cases same : T.words = w.T.words
      · rw [hm, ea, ev, es, Terms.words_inj okm.1 ok.terms same]; exact .inl rfl
      · exact .inr (.inr (.inl ⟨_, okm.2, .inl ⟨_, terms, same, et⟩⟩))
  · exact .inr (.inl c)
  · exact .inr (.inr (.inr (.inr ⟨_, path, k, root, c.onPath w.path ok.depth ok.steps root ok.place⟩)))

/-- A deposit whose nullifier is not in the list has not left. -/
theorem still_in {W : Seen d scope} {P : Pool} (inv : Inv W P) {i : Nat} {a : Digest} {v : Word} {s : List Word} {T : Terms}
    (h : P.made[i]? = some (.deposit a v s T)) (fresh : settleNullifier (Made.deposit a v s T).cm scope ∉ P.nfs) :
    i ∉ P.used ∧ i ∉ P.gone := by
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨n, hn⟩ := inv.used i hi; rw [h] at hn; cases hn
  · obtain ⟨a', v', s', T', hn, k⟩ := inv.gone i hi
    rw [h] at hn; cases hn; exact fresh k

theorem distinct_place {l : List Made} (h : Distinct l) : ∀ {i j : Nat} {m n : Made}, l[i]? = some m → l[j]? = some n → m.cm = n.cm →
    i = j := by
  intro i j m n hi hj e
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  rcases Nat.lt_trichotomy i j with lt | rfl | lt
  · exact absurd e (List.pairwise_iff_getElem.1 h i j li lj lt)
  · rfl
  · exact absurd e.symm (List.pairwise_iff_getElem.1 h j i lj li lt)

/-- **The nullifiers tell who has left.** Of a deposit whose nullifier's block was hashed: its nullifier is in the list exactly when the deposit
left, or two blocks that were hashed collide. -/
theorem nullifier_tells_exits {W : Seen d scope} {P : Pool} (inv : Inv W P) {i : Nat} {a : Digest} {v : Word} {s : List Word} {T : Terms}
    (h : P.made[i]? = some (.deposit a v s T)) (asked : (nfTag, (Made.deposit a v s T).cm ++ scope) ∈ W.blocks) :
    (settleNullifier (Made.deposit a v s T).cm scope ∈ P.nfs ↔ i ∈ P.gone) ∨ Collide W.asked := by
  by_cases gone : i ∈ P.gone
  · obtain ⟨a', v', s', T', hn, k⟩ := inv.gone i gone
    rw [h] at hn; cases hn
    exact .inl ⟨fun _ => gone, fun _ => k⟩
  · by_cases listed : settleNullifier (Made.deposit a v s T).cm scope ∈ P.nfs
    · obtain ⟨j, hj, m, hm, e, q⟩ := inv.nfs _ listed
      rcases Collide.or (Q := W.asked) asked q e with e | c
      · obtain ⟨e, _⟩ := List.append_inj e ((Made.cm_length _).trans (Made.cm_length _).symm)
        exact absurd (distinct_place inv.distinct h hm e ▸ hj) gone
      · exact .inr c
    · exact .inl ⟨fun h => absurd h listed, fun h => absurd h gone⟩

/-- **A commitment has one opening.** Two deposits' openings with one commitment are the same: one holder, one order, one payee. -/
theorem one_opening {W : Seen d scope} {a a' : Digest} {v v' : Word} {s s' : List Word} {T T' : Terms}
    (ha : a.length = 4) (ha' : a'.length = 4) (hs : s.length = 3) (hs' : s'.length = 3) (ht : T.Shaped) (ht' : T'.Shaped)
    (q : (note5Tag, (Made.deposit a v s T).note.block) ∈ W.blocks) (q' : (note5Tag, (Made.deposit a' v' s' T').note.block) ∈ W.blocks)
    (t : T.words ∈ W.terms) (t' : T'.words ∈ W.terms) (e : (Made.deposit a v s T).cm = (Made.deposit a' v' s' T').cm)
    (made : List Note) : (a = a' ∧ v = v' ∧ s = s' ∧ T = T') ∨ Broken W made := by
  rcases PanZk.Pool.NoteLedger.Note.cm_inj (Q := W.asked) (m := (Made.deposit a v s T).note) (n := (Made.deposit a' v' s' T').note)
    ⟨ha, ht.owner, rfl, hs⟩ ⟨ha', ht'.owner, rfl, hs'⟩ q q' e with e | c
  · have et : termsTag T = termsTag T' := congrArg Note.tag e
    by_cases same : T.words = T'.words
    · exact .inl ⟨congrArg Note.asset e, congrArg Note.amount e, congrArg Note.salt e, Terms.words_inj ht ht' same⟩
    · exact .inr (.inr (.inl ⟨_, t, .inl ⟨_, t', same, et⟩⟩))
  · exact .inr (.inl c)

/-! ## The numbered ledger of a state -/

/-- What a batch's list says of the deposits made for it, by commitment and by number. -/
inductive StageOf (M : MarketOf) (made : List Made) (b : Nat) : Stage → BatchStatus → Prop
  | opened : StageOf M made b .opened .openBatch
  | posting (p c h : Nat) : StageOf M made b (.posting p c h) (.posting p c h)
  | resolved (p : Nat) (es : List Listed) (es' : List LiveEntry)
      (same : ∀ i a v s T, made[i]? = some (.deposit a v s T) → T.batch.toNat = b →
        lookupEntry i es' = (lookup (Made.deposit a v s T).cm es).map (M.lotsOf T)) :
      StageOf M made b (.resolved p es) (.resolved p es')
  | dead : StageOf M made b .dead .dead

theorem StageOf.isOpen {M : MarketOf} {made : List Made} {b : Nat} {st : BatchStatus} (h : StageOf M made b .opened st) : st = .openBatch := by
  cases h; rfl

/-- `S` is `P` with numbers for commitments. -/
structure Of (M : MarketOf) (P : Pool) (S : LedgerSt) : Prop where
  notes : S.notes = P.made.map Made.abs
  spent : ∀ i, i ∈ S.spent ↔ i ∈ P.used ∨ i ∈ P.gone
  batches : ∀ b, StageOf M P.made b (P.batches b) (S.batches b)
  vault : S.vault = P.vault

theorem StageOf.grow {M : MarketOf} {made : List Made} {b : Nat} {st : Stage} {st' : BatchStatus} (h : StageOf M made b st st')
    {l : List Made} (new : ∀ a v s T, Made.deposit a v s T ∈ l → T.batch.toNat = b → st = .opened) : StageOf M (made ++ l) b st st' := by
  cases h with
  | opened => exact .opened
  | posting p c h => exact .posting p c h
  | dead => exact .dead
  | resolved p es es' same =>
    refine .resolved p es es' fun i a v s T hi hb => ?_
    by_cases lt : i < made.length
    · rw [List.getElem?_append_left lt] at hi; exact same i a v s T hi hb
    · rw [List.getElem?_append_right (by omega)] at hi
      cases new a v s T (List.mem_of_getElem? hi) hb

/-- The first place with a commitment. -/
def place (c : Digest) : List Made → Nat
  | [] => 0
  | m :: l => if m.cm = c then 0 else place c l + 1

theorem place_eq {c : Digest} : ∀ {l : List Made} {i : Nat} {m : Made}, Distinct l → l[i]? = some m → (place c l = i ↔ m.cm = c)
  | n :: l, 0, m, _, h => by
    obtain rfl : n = m := by simpa using h
    simp only [place]; split <;> simp_all
  | n :: l, i + 1, m, dis, h => by
    have h : l[i]? = some m := by simpa using h
    have dis := List.pairwise_cons.1 dis
    simp only [place]
    split
    · rename_i e
      exact ⟨fun h => by omega, fun e' => absurd (e.trans e'.symm) (dis.1 m (List.mem_of_getElem? h))⟩
    · rw [Nat.add_right_cancel_iff]; exact place_eq dis.2 h

/-- A listed value by number. One that names no deposit is of a number that is none's. -/
def Listed.abs (M : MarketOf) (made : List Made) (e : Listed) : LiveEntry :=
  ⟨place e.cm made, match made[place e.cm made]? with | some (.deposit _ _ _ T) => M.lotsOf T e | _ => 0⟩

theorem lookup_abs {M : MarketOf} {made : List Made} (dis : Distinct made) {i : Nat} {a : Digest} {v : Word} {s : List Word} {T : Terms}
    (h : made[i]? = some (.deposit a v s T)) : ∀ es : List Listed,
    lookupEntry i (es.map (Listed.abs M made)) = (lookup (Made.deposit a v s T).cm es).map (M.lotsOf T)
  | [] => rfl
  | e :: es => by
    simp only [List.map_cons, lookupEntry, lookup, Listed.abs]
    by_cases c : e.cm = (Made.deposit a v s T).cm
    · have pl := (place_eq (c := e.cm) dis h).2 c.symm
      rw [ite_eq_left pl, ite_eq_left c, pl, h]; rfl
    · rw [ite_eq_right fun pl => c ((place_eq dis h).1 pl).symm, ite_eq_right c]; exact lookup_abs dis h es

theorem abs_at {l : List Made} {i : Nat} {m : Made} (h : l[i]? = some m) : (l.map Made.abs)[i]? = some m.abs := by
  rw [List.getElem?_map, h]; rfl

theorem of_batch {M : MarketOf} {P : Pool} {S : LedgerSt} (r : Of M P S) (b : Nat) {st : Stage} {st' : BatchStatus}
    (h : StageOf M P.made b st st') (x : Nat) :
    StageOf M P.made x (if x = b then st else P.batches x) (updBatch S.batches b st' x) := by
  simp only [updBatch]; split
  · rename_i e; subst e; exact h
  · exact r.batches x

/-- What an audit of a list checks, by commitment: the deposits named are different ones, are in, are of the batch and hold their
collateral; each listed value is the order's own fill; and what they gain nets. -/
structure Audited (M : MarketOf) (P : Pool) (b p : Nat) (es : List Listed) : Prop where
  distinct : AllDistinct ((es.map (Listed.abs M P.made)).map (·.noteId))
  each : ∀ e ∈ es, ∃ i a v s T, P.made[i]? = some (.deposit a v s T) ∧ e.cm = (Made.deposit a v s T).cm ∧ i ∉ P.gone ∧ T.batch.toNat = b ∧
    M.Backed a v T ∧ totalOrderFill T.limit.toNat T.lots.toNat p (M.lotsOf T e) = M.lotsOf T e
  nets : es.foldl (fun acc e => match P.made[place e.cm P.made]? with
    | some (.deposit _ _ _ T) => acc + signedDelta T.lots.toNat T.sells (M.lotsOf T e)
    | _ => acc) (0 : Int) = 0

/-- An audit of the commitments is what an honest member checks of the numbers. -/
theorem Audited.checked {W : Seen d scope} {M : MarketOf} {P : Pool} {S : LedgerSt} (inv : Inv W P) (r : Of M P S) {b p : Nat}
    {es : List Listed} (h : Audited M P b p es) :
    CanonicalEntries S p (es.map (Listed.abs M P.made)) ∧ ValidNettedEntries M.abs S b p (es.map (Listed.abs M P.made)) := by
  have find : ∀ e ∈ es, ∃ i a v s T, P.made[i]? = some (.deposit a v s T) ∧ e.abs M P.made = ⟨i, M.lotsOf T e⟩ ∧ i ∉ P.gone ∧
      T.batch.toNat = b ∧ M.Backed a v T ∧ totalOrderFill T.limit.toNat T.lots.toNat p (M.lotsOf T e) = M.lotsOf T e := fun e he => by
    obtain ⟨i, a, v, s, T, hi, c, g, hb, bk, f⟩ := h.each e he
    have pl := (place_eq (c := e.cm) inv.distinct hi).2 c.symm
    exact ⟨i, a, v, s, T, hi, by simp only [Listed.abs, pl, hi], g, hb, bk, f⟩
  have num : ∀ {i : Nat} {m : Made}, P.made[i]? = some m → S.notes[i]? = some m.abs := fun h => by rw [r.notes]; exact abs_at h
  refine ⟨fun e' he' asset amt terms hn => ?_, h.distinct, fun e' he' => ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    obtain ⟨i, a, v, s, T, hi, ab, _, _, _, f⟩ := find e he
    rw [ab] at hn ⊢
    rw [num hi] at hn
    cases hn
    exact f
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    obtain ⟨i, a, v, s, T, hi, ab, g, hb, bk, f⟩ := find e he
    rw [ab]
    refine ⟨enc a, v.toNat, T.abs, num hi, fun hs => ?_, hb, bk, ?_, fun _ => ?_⟩
    · rcases (r.spent i).1 hs with hs | hs
      · obtain ⟨n, hn⟩ := inv.used i hs; rw [hi] at hn; cases hn
      · exact g hs
    · show M.lotsOf T e ≤ T.lots.toNat
      rw [← f]; exact totalOrderFill_le _ _ _ _
    · show M.lotsOf T e = 0 ∨ p ≤ T.limit.toNat
      by_cases z : 0 < M.lotsOf T e
      · exact .inr (totalOrderFill_pos_imp (q := T.lots.toNat) (opened := M.lotsOf T e) (by rw [f]; exact z))
      · exact .inl (by omega)
  · rw [List.foldl_map]
    refine Eq.trans ?_ h.nets
    have : ∀ (l : List Listed) (acc : Int), (∀ e ∈ l, e ∈ es) →
        l.foldl (fun acc e => match S.notes[(e.abs M P.made).noteId]? with
          | some (.deposit _ _ terms) => acc + signedDelta terms.quantity terms.sideSell (e.abs M P.made).fillX
          | _ => acc) acc =
        l.foldl (fun acc e => match P.made[place e.cm P.made]? with
          | some (.deposit _ _ _ T) => acc + signedDelta T.lots.toNat T.sells (M.lotsOf T e)
          | _ => acc) acc := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons e l ih =>
        intro acc sub
        simp only [List.foldl_cons]
        obtain ⟨i, a, v, s, T, hi, ab, _⟩ := find e (sub e List.mem_cons_self)
        have pl : place e.cm P.made = i := congrArg LiveEntry.noteId ab
        rw [ab, num hi, pl, hi]
        exact ih _ fun x hx => sub x (List.mem_cons_of_mem _ hx)
    exact this es 0 fun _ h => h

/-! ## Each act is a step of the numbered ledger -/

theorem Inv.grow {W : Seen d scope} {P : Pool} (inv : Inv W P) {l : List Made} (new : Distinct (P.made ++ l))
    (shaped : ∀ m ∈ l, m.note.Shaped ∧ (note5Tag, m.note.block) ∈ W.blocks) (ok : ∀ m ∈ l, m.Ok W) : Inv W (P.grow d l) where
  notes := by
    have := inv.notes.grow (l := l.map Made.note) fun n hn => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hn; exact shaped m hm
    simpa only [Pool.notes, Pool.grow, List.map_append] using this
  distinct := new
  made := fun m hm => (List.mem_append.1 hm).elim (inv.made m) (ok m)
  used := fun i hi => (inv.used i hi).imp fun _ => made_kept
  gone := fun i hi => by obtain ⟨a, v, s, T, h, k⟩ := inv.gone i hi; exact ⟨a, v, s, T, made_kept h, k⟩
  nfs := fun nf hn => by obtain ⟨i, hi, m, h, k⟩ := inv.nfs nf hn; exact ⟨i, hi, m, made_kept h, k⟩

/-- A deposit leaves: its place and its nullifier are kept. -/
theorem Inv.leave {W : Seen d scope} {P : Pool} (inv : Inv W P) {w : Shown} (h : P.made[w.leaf]? = some w.made)
    (asked : (nfTag, w.made.cm ++ scope) ∈ W.blocks) :
    Inv W { P with gone := w.leaf :: P.gone, nfs := settleNullifier w.made.cm scope :: P.nfs } where
  notes := inv.notes
  distinct := inv.distinct
  made := inv.made
  used := inv.used
  gone := fun i hi => by
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨_, _, _, _, h, List.mem_cons_self⟩
    · obtain ⟨a, v, s, T, h, k⟩ := inv.gone i hi; exact ⟨a, v, s, T, h, List.mem_cons_of_mem _ k⟩
  nfs := fun nf hn => by
    rcases List.mem_cons.1 hn with rfl | hn
    · exact ⟨_, List.mem_cons_self, _, h, rfl, asked⟩
    · obtain ⟨i, hi, k⟩ := inv.nfs nf hn; exact ⟨i, List.mem_cons_of_mem _ hi, k⟩

/-- The spend checker requires a real input to carry the standard tag.
If its authenticated ledger note was a deposit, the terms actually shown
therefore have the reserved tag. The witness stays local to this trace. -/
theorem broken_of_deposit_spend {W : Seen d scope} {P : Pool} (inv : Inv W P)
    {x : Input d scope} (real : x.opened.isDummy = false)
    {a : Digest} {v : Word} {s : List Word} {T : Terms}
    (atLeaf : P.made[x.opened.leafIdx.toNat]? = some (.deposit a v s T))
    (opened : (Made.deposit a v s T).note = x.note) : Broken W (P.made.map Made.note) := by
  have terms := (inv.made _ (List.mem_of_getElem? atLeaf)).2
  have standard : x.note.tag = zeros := x.opened.hrealStandard real
  exact .inr (.inl ⟨T.words, terms, .inr ((congrArg Note.tag opened).trans standard)⟩)

/-- A standard note is spent. -/
theorem Inv.spend {W : Seen d scope} {P : Pool} (inv : Inv W P) {x : Input d scope} (hx : x.Hashed W.asked)
    (known : x.anchor ∈ P.anchors) (fresh : x.nf ∉ P.spent) (real : x.opened.isDummy = false) (seen : x ∈ W.inputs) :
    (∃ n, P.made[x.opened.leafIdx.toNat]? = some (.plain n) ∧ n = x.note ∧ x.opened.leafIdx.toNat ∉ P.used ∧
      Inv W { P with used := x.opened.leafIdx.toNat :: P.used, spent := x.nf :: P.spent }) ∨ Broken W (P.made.map Made.note) := by
  have broken : Break W.asked d P.notes.made x → Broken W (P.made.map Made.note) := fun b =>
    b.elim .inl fun ⟨k, h⟩ => .inr (.inr (.inl ⟨x, seen, k, h⟩))
  rcases input_unspent inv.notes x hx known fresh real with ⟨hn, un⟩ | b
  rotate_left
  · exact .inr (broken b)
  rcases consume_ok inv.notes x hx known fresh with ⟨good, _⟩ | b
  rotate_left
  · exact .inr (broken b)
  simp only [Pool.notes, List.getElem?_map, Option.map_eq_some_iff] at hn
  obtain ⟨m, hm, e⟩ := hn
  cases m with
  | deposit a v s T => exact .inr (broken_of_deposit_spend inv real hm e)
  | plain n =>
    refine .inl ⟨n, hm, e, un, ?_⟩
    exact {
      notes := by simpa only [Notes.spend, real, Bool.false_eq_true, ite_false, Pool.notes] using good
      distinct := inv.distinct
      made := inv.made
      used := fun i hi => by
        rcases List.mem_cons.1 hi with rfl | hi
        · exact ⟨n, hm⟩
        · exact inv.used i hi
      gone := inv.gone
      nfs := inv.nfs }

/-- What an act must be for the numbered ledger to be solvent: a resolve is audited. -/
def Act.Audited (M : MarketOf) (P : Pool) : Act d scope → Prop
  | .resolve b p es _ => UnimodularPool5.Audited M P b p es
  | _ => True

/-- What a step of the commitments comes to in numbers. -/
structure Sim (M : MarketOf) (W : Seen d scope) (P : Pool) (t : Act d scope) (P' : Pool) (S : LedgerSt) : Prop where
  inv : Inv W P'
  step : ∃ act S', CorruptStep M.abs S act S' ∧ Of M P' S' ∧ (t.Audited M P → ResolveCanonical S act ∧ ResolveNetted M.abs S act) ∧
    (∀ w m g, t = .settle w m g → act = .settleDeposit w.leaf)

/-- **Each accepted act is one step of the numbered ledger**, under any committee; or something shown is broken. -/
theorem step_sim {M : MarketOf} {W : Seen d scope} {P P' : Pool} {t : Act d scope} {S : LedgerSt} (inv : Inv W P) (r : Of M P S)
    (h : Step M P t P') (seen : W.Has (t.seen M)) : Sim M W P t P' S ∨ Broken W (P.made.map Made.note) := by
  have spent : ∀ {i : Nat}, i ∉ P.used → i ∉ P.gone → i ∉ S.spent := fun h₁ h₂ h => ((r.spent _).1 h).elim h₁ h₂
  have num : ∀ {i : Nat} {m : Made}, P.made[i]? = some m → S.notes[i]? = some m.abs := fun h => by rw [r.notes]; exact abs_at h
  have plain : ∀ {l : List Made} {b : Nat} {st : Stage}, (∀ m ∈ l, ∃ n, m = .plain n) →
      ∀ a v s T, Made.deposit a v s T ∈ l → T.batch.toNat = b → st = .opened := fun h a v s T hm _ => by
    obtain ⟨n, hn⟩ := h _ hm; cases hn
  cases h with
  | shield n standard shaped new =>
    refine .inl ⟨{ inv.grow new (fun m hm => ?_) (fun m hm => ?_) with }, _, _, .shield S (enc n.asset) n.amount.toNat (enc n.owner),
      ⟨?_, r.spent, fun b => (r.batches b).grow (plain ?_), ?_⟩, fun _ => ⟨trivial, trivial⟩, fun _ _ _ h => by cases h⟩
    · obtain rfl := List.mem_singleton.1 hm
      exact ⟨shaped, seen.blocks _ (by simp [Act.seen, Act.outs])⟩
    · obtain rfl := List.mem_singleton.1 hm; exact standard
    · simp [r.notes, Pool.grow, Made.abs]
    · intro m hm; exact ⟨n, List.mem_singleton.1 hm⟩
    · simp [r.vault]
  | deposit x v T s c real known fresh le opened terms hs hc new =>
    have hx : x.Hashed W.asked :=
      ⟨seen.blocks _ (by simp [Act.seen]), seen.blocks _ (by simp [Act.seen]), seen.blocks _ (by simp [Act.seen])⟩
    rcases inv.spend hx known fresh real (seen.inputs x (by simp [Act.seen])) with ⟨n, hn, e, un, inv'⟩ | b
    rotate_left
    · exact .inr b
    subst e
    have sx := x.shaped
    have in_ : x.opened.leafIdx.toNat ∉ P.gone := fun hg => by
      obtain ⟨_, _, _, _, h, _⟩ := inv.gone _ hg; rw [hn] at h; cases h
    have o : S.batches T.abs.batchId = .openBatch := by
      have := r.batches T.batch.toNat
      rw [opened] at this; exact this.isOpen
    refine .inl ⟨{ inv'.grow new (fun m hm => ?_) (fun m hm => ?_) with }, _, _,
      .deposit S x.opened.leafIdx.toNat v.toNat (enc x.note.asset) x.note.amount.toNat (enc x.note.owner) T.abs (num hn) (spent un in_) le o,
      ⟨?_, fun i => ?_, fun b => (r.batches b).grow fun a v' s' T' hm hb => ?_, r.vault⟩, fun _ => ⟨trivial, trivial⟩,
      fun _ _ _ h => by cases h⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨⟨sx.asset, terms.owner, rfl, hs⟩, seen.blocks _ (by simp [Act.seen, Act.outs])⟩
      · obtain rfl := List.mem_singleton.1 hm
        exact ⟨⟨sx.asset, sx.owner, rfl, hc⟩, seen.blocks _ (by simp [Act.seen, Act.outs])⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨terms, seen.terms _ (by simp [Act.seen])⟩
      · obtain rfl := List.mem_singleton.1 hm; rfl
    · simp only [r.notes, Pool.grow, List.map_append, List.map_cons, List.map_nil, Made.abs, changeOf]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 le)]
    · simp only [Pool.grow, List.mem_cons, r.spent i, or_assoc]
    · rcases List.mem_cons.1 hm with e | hm
      · cases e; rw [← hb]; exact opened
      · cases List.mem_singleton.1 hm
  | post b p count hash now opened early =>
    have o : S.batches b = .openBatch := by have := r.batches b; rw [opened] at this; exact this.isOpen
    exact .inl ⟨{ inv with }, _, _, .postResult S b p count hash now o early,
      ⟨r.notes, r.spent, fun x => of_batch r b (.posting p count hash) x, r.vault⟩, fun _ => ⟨trivial, trivial⟩, fun _ _ _ h => by cases h⟩
  | resolve b p now es unresolved early =>
    have o : S.batches b = .openBatch ∨ ∃ p c h, S.batches b = .posting p c h := by
      have := r.batches b
      rcases unresolved with u | ⟨p, c, h, u⟩ <;> rw [u] at this <;> generalize S.batches b = st at this <;> cases this
      · exact .inl rfl
      · exact .inr ⟨p, c, h, rfl⟩
    exact .inl ⟨{ inv with }, _, _, .resolve S b p now (es.map (Listed.abs M P.made)) o early,
      ⟨r.notes, r.spent, fun x => of_batch r b (.resolved p es _ fun i a v s T hi _ => lookup_abs inv.distinct hi es) x, r.vault⟩,
      fun aud => Audited.checked inv r aud, fun _ _ _ h => by cases h⟩
  | kill b now stop late =>
    refine .inl ⟨{ inv with }, _, _, .markDead S b now stop ?_,
      ⟨r.notes, r.spent, fun x => of_batch r b .dead x, r.vault⟩, fun _ => ⟨trivial, trivial⟩, fun _ _ _ h => by cases h⟩
    have := r.batches b
    generalize P.batches b = st at this late
    generalize S.batches b = st' at this ⊢
    cases this <;> exact late
  | settle w m g p es e ok fresh resolved listed backed money goods new =>
    rcases shown_is_made inv ok (seen.blocks _ (by simp [Act.seen])) (seen.terms _ (by simp [Act.seen]))
      (seen.paths _ (by simp [Act.seen])) with hm | b
    rotate_left
    · exact .inr b
    obtain ⟨h₁, h₂⟩ := still_in inv hm fresh
    have st := r.batches w.T.batch.toNat
    rw [resolved] at st
    obtain ⟨es', hst, look⟩ : ∃ es', S.batches w.T.abs.batchId = .resolved p es' ∧ lookupEntry w.leaf es' = some (M.lotsOf w.T e) := by
      show ∃ es', S.batches w.T.batch.toNat = _ ∧ _
      generalize S.batches w.T.batch.toNat = st' at st
      cases st with
      | resolved _ _ es' same => exact ⟨es', rfl, (same _ _ _ _ _ hm rfl).trans (congrArg (Option.map _) listed)⟩
    refine .inl ⟨{ (inv.leave hm (seen.blocks _ (by simp [Act.seen]))).grow new (fun n hn => ?_) (fun n hn => ?_) with }, _, _,
      .settle S w.leaf (enc w.asset) w.amount.toNat p (M.lotsOf w.T e) w.T.abs es' (num hm) (spent h₁ h₂) hst look backed,
      ⟨?_, fun i => ?_, fun b => (r.batches b).grow (plain ?_), r.vault⟩, fun _ => ⟨trivial, trivial⟩, fun _ _ _ h => by cases h; rfl⟩
    · rcases List.mem_cons.1 hn with rfl | hn
      · exact ⟨⟨M.moneyLength, ok.terms.owner, rfl, ok.terms.saltMoney⟩, seen.blocks _ (by simp [Act.seen, Act.outs])⟩
      · obtain rfl := List.mem_singleton.1 hn
        exact ⟨⟨M.goodsLength, ok.terms.owner, rfl, ok.terms.saltGoods⟩, seen.blocks _ (by simp [Act.seen, Act.outs])⟩
    · rcases List.mem_cons.1 hn with rfl | hn
      · rfl
      · obtain rfl := List.mem_singleton.1 hn; rfl
    · simp only [r.notes, Pool.grow, List.map_append, List.map_cons, List.map_nil, Made.abs, paidMoney, paidGoods, money, goods]; rfl
    · simp only [Pool.grow, List.mem_cons, r.spent i, or_left_comm]
    · intro n hn
      rcases List.mem_cons.1 hn with rfl | hn
      · exact ⟨_, rfl⟩
      · exact ⟨_, List.mem_singleton.1 hn⟩
  | refund w ok fresh exit new =>
    rcases shown_is_made inv ok (seen.blocks _ (by simp [Act.seen])) (seen.terms _ (by simp [Act.seen]))
      (seen.paths _ (by simp [Act.seen])) with hm | b
    rotate_left
    · exact .inr b
    obtain ⟨h₁, h₂⟩ := still_in inv hm fresh
    have st := r.batches w.T.batch.toNat
    have out : S.batches w.T.abs.batchId = .dead ∨
        (∃ p es, S.batches w.T.abs.batchId = .resolved p es ∧ lookupEntry w.leaf es = none) ∨
        ∃ p es, S.batches w.T.abs.batchId = .resolved p es ∧
          (enc w.asset, w.amount.toNat) ≠ worstCaseCollateral M.abs w.T.abs.limitLevel w.T.abs.quantity w.T.abs.sideSell := by
      show S.batches w.T.batch.toNat = _ ∨ (∃ p es, S.batches w.T.batch.toNat = _ ∧ _) ∨ ∃ p es, S.batches w.T.batch.toNat = _ ∧ _
      rcases exit with u | ⟨p, es, u, l⟩ | ⟨p, es, u, l⟩ <;> rw [u] at st <;> generalize S.batches w.T.batch.toNat = st' at st
      · cases st; exact .inl rfl
      · cases st with
        | resolved _ _ es' same => exact .inr (.inl ⟨p, es', rfl, (same _ _ _ _ _ hm rfl).trans (congrArg (Option.map _) l)⟩)
      · cases st with
        | resolved _ _ es' same => exact .inr (.inr ⟨p, es', rfl, l⟩)
    refine .inl ⟨{ (inv.leave hm (seen.blocks _ (by simp [Act.seen]))).grow new (fun n hn => ?_) (fun n hn => ?_) with }, _, _,
      .refund S w.leaf (enc w.asset) w.amount.toNat w.T.abs (num hm) (spent h₁ h₂) out,
      ⟨?_, fun i => ?_, fun b => (r.batches b).grow (plain ?_), r.vault⟩, fun _ => ⟨trivial, trivial⟩, fun _ _ _ h => by cases h⟩
    · obtain rfl := List.mem_singleton.1 hn
      exact ⟨⟨ok.asset, ok.terms.owner, rfl, ok.terms.saltMoney⟩, seen.blocks _ (by simp [Act.seen, Act.outs])⟩
    · obtain rfl := List.mem_singleton.1 hn; rfl
    · simp only [r.notes, Pool.grow, List.map_append, List.map_cons, List.map_nil, Made.abs, paidBack]; rfl
    · simp only [Pool.grow, List.mem_cons, r.spent i, or_left_comm]
    · intro n hn; exact ⟨_, List.mem_singleton.1 hn⟩

/-! ## Runs -/

/-- Accepted acts, one after another. `audit` says whether resolves are audited. -/
inductive Runs (M : MarketOf) (audit : Prop) : Pool → List (Act d scope) → Pool → Prop
  | nil (P : Pool) : Runs M audit P [] P
  | cons {P P' P'' : Pool} {t : Act d scope} {ts : List (Act d scope)} (h : Step M P t P') (a : audit → t.Audited M P)
      (r : Runs M audit P' ts P'') : Runs M audit P (t :: ts) P''

theorem Step.grows {M : MarketOf} {P P' : Pool} {t : Act d scope} (h : Step M P t P') : ∃ l, P'.made = P.made ++ l := by
  cases h <;> first | exact ⟨_, rfl⟩ | exact ⟨[], (List.append_nil _).symm⟩

theorem Runs.grows {M : MarketOf} {audit : Prop} {P P' : Pool} {ts : List (Act d scope)} (h : Runs M audit P ts P') :
    ∃ l, P'.made = P.made ++ l := by
  induction h with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons h _ _ ih =>
    obtain ⟨l, e⟩ := h.grows; obtain ⟨m, e'⟩ := ih
    exact ⟨l ++ m, by rw [e', e, List.append_assoc]⟩

theorem Broken.grow {W : Seen d scope} {l : List Note} (h : Broken W l) (m : List Note) : Broken W (l ++ m) := by
  have pre : ∀ k, (l ++ m).take (min k l.length) = l.take k := fun k => by
    rw [List.take_append_of_le_length (Nat.min_le_right _ _), ← List.take_take, List.take_length]
  rcases h with c | c | ⟨x, hx, k, c⟩ | ⟨q, hq, k, c⟩
  · exact .inl c
  · exact .inr (.inl c)
  · exact .inr (.inr (.inl ⟨x, hx, _, by rw [pre]; exact c⟩))
  · exact .inr (.inr (.inr ⟨q, hq, _, by rw [pre]; exact c⟩))

theorem Seen.join_left {U V W : Seen d scope} (h : W.Has (U.join V)) : W.Has U :=
  ⟨fun x hx => h.blocks x (List.mem_append_left _ hx), fun x hx => h.terms x (List.mem_append_left _ hx),
    fun x hx => h.inputs x (List.mem_append_left _ hx), fun x hx => h.paths x (List.mem_append_left _ hx)⟩

theorem Seen.join_right {U V W : Seen d scope} (h : W.Has (U.join V)) : W.Has V :=
  ⟨fun x hx => h.blocks x (List.mem_append_right _ hx), fun x hx => h.terms x (List.mem_append_right _ hx),
    fun x hx => h.inputs x (List.mem_append_right _ hx), fun x hx => h.paths x (List.mem_append_right _ hx)⟩

theorem Seen.has_self (W : Seen d scope) : W.Has W := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem run_sim_from {M : MarketOf} {audit : Prop} {W : Seen d scope} {P P' : Pool} {ts : List (Act d scope)}
    (h : Runs M audit P ts P') : ∀ {S : LedgerSt}, Inv W P → Of M P S → W.Has (seenOf M ts) →
      (Inv W P' ∧ ∃ S', CorruptRuns M.abs S S' ∧ Of M P' S' ∧ (audit → NettedCorruptRuns M.abs S S')) ∨ Broken W (P'.made.map Made.note) := by
  induction h with
  | nil P => intro S inv r _; exact .inl ⟨inv, S, .refl S, r, fun _ => .refl S⟩
  | cons hs a run ih =>
    intro S inv r seen
    rcases step_sim inv r hs (Seen.join_left seen) with ⟨inv', act, S₁, st, r', net, _⟩ | b
    · rcases ih inv' r' (Seen.join_right seen) with ⟨inv'', S₂, cr, r'', net'⟩ | b
      · exact .inl ⟨inv'', S₂, .step act st cr, r'', fun au => .step act st (net (a au)).1 (net (a au)).2 (net' au)⟩
      · exact .inr b
    · obtain ⟨l, e⟩ := hs.grows; obtain ⟨m, e'⟩ := run.grows
      refine .inr ?_
      rw [e', e, List.append_assoc, List.map_append]
      exact b.grow _

theorem empty_of (M : MarketOf) : Of M (.empty d) initLedger :=
  ⟨rfl, fun i => by simp [initLedger, Pool.empty], fun _ => .opened, rfl⟩

/-- **What a receiver of commitments accepts is a run of the numbered ledger**, whatever the committee listed; or something among the
finitely many things the acts showed is broken. -/
theorem run_sim {M : MarketOf} {audit : Prop} {ts : List (Act d scope)} {P : Pool} (h : Runs M audit (.empty d) ts P) :
    (∃ S, CorruptRuns M.abs initLedger S ∧ Of M P S) ∨ Broken (seenOf M ts) (P.made.map Made.note) :=
  (run_sim_from h (empty_inv _) (empty_of M) (Seen.has_self _)).imp (fun ⟨_, S, r, o, _⟩ => ⟨S, r, o⟩) id

/-- **With audited resolves the vault is the claims.** Whoever the committee is. -/
theorem audited_run_conserves {M : MarketOf} {ts : List (Act d scope)} {P : Pool} (h : Runs M True (.empty d) ts P) :
    (∃ S, Of M P S ∧ ∀ a, totalExercisableClaims M.abs S a = P.vault a) ∨ Broken (seenOf M ts) (P.made.map Made.note) :=
  (run_sim_from h (empty_inv _) (empty_of M) (Seen.has_self _)).imp
    (fun ⟨_, S, _, o, net⟩ => ⟨S, o, fun a => o.vault ▸ netted_corrupt_run_conserves_value M.abs (net trivial) a⟩) id

/-- **A deposit settles within its own limit**, under any committee and after any run: it is paid `payoutAmounts` of a fill that no
quantity betters at the published price. -/
theorem settled_within_limit {M : MarketOf} {audit : Prop} {ts : List (Act d scope)} {P P' : Pool} {w : Shown} {m g : Word}
    (h : Runs M audit (.empty d) ts P) (hs : Step M P (.settle w m g : Act d scope) P') :
    (∃ S S' p fill, Of M P S ∧ Of M P' S' ∧ LimitSafeSettle M.abs S S' w.leaf (enc w.asset) w.amount.toNat w.T.abs p fill) ∨
      Broken (seenOf M (ts ++ [.settle w m g])) (P'.made.map Made.note) := by
  have last : ∀ {P : Pool} {ts : List (Act d scope)} {Q : Pool}, Runs M False P ts Q → Step M Q (.settle w m g : Act d scope) P' →
      Runs M False P (ts ++ [.settle w m g]) P' := by
    intro P ts Q h hs
    induction h with
    | nil => exact .cons hs (fun h => h.elim) (.nil _)
    | cons h _ _ ih => exact .cons h (fun h => h.elim) (ih hs)
  have weak : ∀ {P Q : Pool} {ts : List (Act d scope)}, Runs M audit P ts Q → Runs M False P ts Q := fun h => by
    induction h with
    | nil => exact .nil _
    | cons h _ _ ih => exact .cons h (fun h => h.elim) ih
  have parts : ∀ ts : List (Act d scope), (seenOf M (ts ++ [.settle w m g])).Has (seenOf M ts) ∧
      (seenOf M (ts ++ [.settle w m g])).Has ((Act.settle w m g : Act d scope).seen M) := by
    intro ts
    induction ts with
    | nil => exact ⟨⟨nofun, nofun, nofun, nofun⟩,
        Seen.join_left (V := seenOf M []) (Seen.has_self _)⟩
    | cons t ts ih =>
      obtain ⟨i₁, i₂⟩ := ih
      have up : (seenOf M (t :: ts ++ [.settle w m g])).Has (seenOf M (ts ++ [.settle w m g])) := Seen.join_right (Seen.has_self _)
      have le : ∀ {U : Seen d scope}, (seenOf M (ts ++ [.settle w m g])).Has U → (seenOf M (t :: ts ++ [.settle w m g])).Has U := fun h =>
        ⟨fun x hx => up.blocks x (h.blocks x hx), fun x hx => up.terms x (h.terms x hx), fun x hx => up.inputs x (h.inputs x hx),
          fun x hx => up.paths x (h.paths x hx)⟩
      have own : (seenOf M (t :: ts ++ [.settle w m g])).Has (t.seen M) := Seen.join_left (Seen.has_self _)
      refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, le i₂⟩
      · exact (List.mem_append.1 hx).elim (own.blocks x) ((le i₁).blocks x)
      · exact (List.mem_append.1 hx).elim (own.terms x) ((le i₁).terms x)
      · exact (List.mem_append.1 hx).elim (own.inputs x) ((le i₁).inputs x)
      · exact (List.mem_append.1 hx).elim (own.paths x) ((le i₁).paths x)
  obtain ⟨grown, e⟩ := hs.grows
  have lift : Broken (seenOf M (ts ++ [.settle w m g])) (P.made.map Made.note) →
      Broken (seenOf M (ts ++ [.settle w m g])) (P'.made.map Made.note) := fun b => by rw [e, List.map_append]; exact b.grow _
  rcases run_sim_from h (empty_inv _) (empty_of M) (parts ts).1 with ⟨inv, S, _, o, _⟩ | b
  rotate_left
  · exact .inr (lift b)
  rcases step_sim inv o hs (parts ts).2 with ⟨_, act, S', st, o', _, is⟩ | b
  rotate_left
  · exact .inr (lift b)
  obtain rfl := is w m g rfl
  cases st with
  | settle _ asset amt p x terms es hnote hun hres hlook hcoll =>
    have before := corrupt_committee_individual_trader_safe M.abs w.leaf asset amt terms hnote hun
      (.settle S w.leaf asset amt p x terms es hnote hun hres hlook hcoll)
    rcases before with ⟨no, _⟩ | ⟨no, _⟩ | ⟨p', fill, _, safe⟩
    · exact absurd List.mem_cons_self no
    · cases no
    · cases hs with
      | settle _ _ _ _ _ _ ok fresh _ _ _ _ _ _ =>
        rcases shown_is_made inv ok ((parts ts).2.blocks _ (by simp [Act.seen])) ((parts ts).2.terms _ (by simp [Act.seen]))
          ((parts ts).2.paths _ (by simp [Act.seen])) with hm | b
        rotate_left
        · exact .inr (lift b)
        have : S.notes[w.leaf]? = some w.made.abs := by rw [o.notes]; exact abs_at hm
        rw [hnote] at this
        cases this
        exact .inl ⟨S, _, p', fill, o, o', safe⟩

/-! ## The bytes are the receiver's

`panzk_unimodular_clearing::account::tests::bytes_are_leans` has the same strings. `hash32Lo` is a
function of the word asked for, which nothing evaluates in reasonable time: the note and the nullifier are hashed here by the sponge that
`termsTag` uses, from the bytes `Note.block` and `settleNullifier` give theirs. -/

private def hex (l : Digest) : String :=
  String.join ((l.flatMap Dsig.Compiler.SlabKeccak.le8).map fun b =>
    let digit := fun n : Nat => String.singleton ("0123456789abcdef".toList.getD n '?')
    digit (b.toNat / 16) ++ digit (b.toNat % 16))
private def rep (n b : Nat) : List Word := List.replicate n (BitVec.ofNat 64 (b * 0x0101010101010101))
private def sample : Terms := ⟨rep 4 1, 2, 3, 4, 5, 1, rep 4 6, rep 4 7, rep 3 8, rep 3 9⟩
private def sampleCm : Digest := longHash note5Tag (Made.deposit (rep 4 10) 11 (rep 3 12) sample).note.block

#guard hex (termsTag sample) = "a26cc0c9fa2ee89d4086259ac796b0e9dc6f39a43584f437438216198dd49aaa"
#guard hex sampleCm = "88210b8dd0dfbeea8f15be4a01ea74971628526298a6789cc2f2d9acf849c0dd"
#guard hex (longHash nfTag (sampleCm ++ rep 4 13)) = "feb52edc86882d8ed04ae50ee219cd180d1438d8f3436345ae507fc601f20cc3"

#assert_std_axioms enc_inj Terms.words_inj settleNullifier_bytes shown_is_made nullifier_tells_exits one_opening Audited.checked step_sim
  run_sim audited_run_conserves settled_within_limit

#assert_std_axioms Terms.words_length empty_inv made_kept Made.cm_length still_in distinct_place
  StageOf.isOpen StageOf.grow place_eq lookup_abs abs_at of_batch Inv.grow Inv.leave Inv.spend
  Step.grows Runs.grows Broken.grow Seen.join_left Seen.join_right Seen.has_self run_sim_from
  empty_of

end PanZk.Bushel.UnimodularPool5
