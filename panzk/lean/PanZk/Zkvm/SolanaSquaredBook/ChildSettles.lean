-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.BatchSpan
import PanZk.Zkvm.SolanaSquaredBook.ChildIdentity
import PanZk.Zkvm.SolanaSquaredBook.Liveness
import PanZk.Zkvm.SolanaSquaredBook.Pays

/-!
# A ledger inside a ledger, settled by its proof, at any depth

A child ledger is an account of its parent, whose commitment is the child's root (`ChildIdentity`). A batch of the child is a leg of that account. The step book does not check the leg: it
names it by a claim. What shows it is the child's own proof, and `LegFits` is what has to be compared of the two. Who compares it now is another proof, which takes both in (`SolanaSquaredClosing.belowProg`,
`SolanaSquaredClosingTree`), so that L1 checks one proof and hears of no child.

The theorems here with `Tree` are of a receiver that checks the proof of each ledger by itself, L1 or whoever follows the network's batches one by one. A child's batch leaves claims too then, legs of its own
children among them, and the receiver establishes them in the same way, for the child's name.

`Tree` is what such a receiver has when it takes a batch: at each ledger the statement of a check that it finished, the calls that it carried out for the claims of that statement, and a tree for each leg that
is a child's. `Tree.Ok` is what it compared. The theorems have `Tree.Ok` for their hypothesis, and that a finished check under a key of the step book means a step of the book (`Sound`), which is the
soundness of the proof system and is stated here as the assumption it is.

* `every_ledger_runs`: at every ledger of the tree, however deep, some actions of the kernel take a state under the batch's root before to one under its root after. They take in the entries the
  parent's transaction names and pay the exits it names.
* `child_goes_by_its_batches`: in those actions a child's account moves by its batches alone, one after another from the root that it had, and its lamports by what each of them took in less what it
  paid. Nobody changes its key.
* `vault_moves`, `covered_stays`: so what a parent holds for a child covers what the child counts as its own, after as before.
* `no_more_out_than_in`: a child pays out, over any number of batches, no more than it took in.
* `no_ledger_below_has_more`: down any path of ledgers, none has more than the one it began at.

`LedgersAtAnyDepth` has the same of a tower of kernels between settlements, and takes for given that a child's account changes by its settlements alone: that is `child_goes_by_its_batches`.

`LegFits.lands` and `LegFits.value` are about who is paid. Every exit of a child is of lamports. One with the data `landing` is for an account of the ledger above, and the parent's transaction has two
accounts then, the child's and that one: as what a transaction moves comes to nothing (`balanced`), the one gets what the other gives, less the fee (`landing_is_paid`). The others are the exits of the
parent's transaction, and the parent's batch pays them (`ups_are_paid`), so they go up from ledger to ledger to L1.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {M : Type}

/-! ## A batch of a child -/

/-- The data of an exit that is for an account of the ledger above. An exit of lamports whose data is another goes on up. -/
def landing : Dg := ⟨17#64, 0#64, 0#64, 0#64⟩

def Crossing.lands (x : Crossing) : Bool := decide (x.data = landing)

/-- The lamports that cross in all. -/
def total' (l : List Crossing) : Int := (l.map fun x => (x.lamports : Int)).sum

/-- What a finished check of a proof of the step book says, with the entries and the exits that were told of its two digests. -/
structure Said where
  /-- The digest of the key it was checked under. -/
  under : Dg
  inst : Dg
  pre : Dg
  post : Dg
  n : Word
  claims : Dg
  ds : List Crossing
  es : List Crossing

/-- What is told of a child's leg beside its batch: the account, the keys its proofs count under, a number that tells apart two settlements alike, the accounts the parent's transaction touches, and
the account's count, the slot and the lamports as the leg has them. -/
structure ChildLeg where
  key : Dg
  code : List Dg
  number : Word
  touched : List Dg
  nonce : Word
  slot : Word
  gain : Word

/-- The salt of the parent's transaction: of all that the child takes in and pays, so whoever signs the transaction signs that. -/
def settleSalt (H : Comp) (ds es : List Crossing) (number : Word) : Dg := chain H [chain H (inBlocks ds), chain H (outBlocks es), ⟨16#64, number, 0#64, 0#64⟩]

/-- The parent's transaction. Its exits are the child's that go on up. -/
def ChildLeg.tx (H : Comp) (g : ChildLeg) (b : Said) : Dg :=
  chain H (H (settleSalt H b.ds b.es g.number) (owed H (b.es.filter fun x => !x.lands)) :: g.touched)

/-- The blocks of the leg's claim. `V` makes the key of a child's account of its code. -/
def ChildLeg.blocks (H : Comp) (V : List Dg → Dg) (inst : Dg) (g : ChildLeg) (b : Said) : List Dg :=
  legOf (g.tx H b) g.key b.post g.gain 0#64 0#64 b.pre (V g.code) inst g.nonce g.slot

/-- The leg, as the kernel's verifiers are asked of it. -/
def ChildLeg.states (H : Comp) (g : ChildLeg) (b : Said) : LegStatement := legSt (g.tx H b) g.key b.post g.gain 0#64 0#64 b.pre g.nonce g.slot

/-- What L1 compares of a child's leg in the ledger `inst` with the check of its batch. `Nm` makes the word a program has for a child of its name (`ChildIdentity`). -/
structure LegFits (H : Comp) (Nm : Dg → Dg) (inst : Dg) (g : ChildLeg) (b : Said) : Prop where
  named : b.under ∈ g.code
  child : b.inst = Nm (chain H (childOf inst g.key))
  value : ∀ x ∈ b.ds ++ b.es, x.kind = kValue
  gain : g.gain.toInt = total' b.ds - total' b.es
  touched : g.key ∈ g.touched
  lands : b.es.filter Crossing.lands = [] ∨ ∃ to, to ≠ g.key ∧ (g.touched = [g.key, to] ∨ g.touched = [to, g.key]) ∧ ∀ x ∈ b.es.filter Crossing.lands, x.to = to

/-! ## What L1 has -/

/-- What L1 has of a batch: what the finished check says, its calls for the claims, and the same of each child whose leg is among them. -/
inductive Tree (M : Type) where
  | node (b : Said) (calls : List (Call M)) (m : Nat) (leg : Fin m → ChildLeg) (kid : Fin m → Tree M)

def Tree.said : Tree M → Said
  | .node b _ _ _ _ => b

section
variable (H Q) (N : Native M) (V : List Dg → Dg) (Nm : Dg → Dg) (A : Dg → Dg → Dg → Dg → Word → Dg → Dg → Dg → Prop)

open Classical in
/-- What the program computes, with the children's legs among the statements that a finished check proves. -/
noncomputable def sees (inst : Dg) {m : Nat} (leg : Fin m → ChildLeg) (kid : Fin m → Tree M) : Native M :=
  { N with proves := fun vk d => N.proves vk d || decide (∃ i, vk = V (leg i).code ∧ d = chain H ((leg i).blocks H V inst (kid i).said)) }

/-- **What L1 compared.** `A` is that it finished a check, under the key with the digest that comes first, of a proof of the statement that follows: the instance, the two roots, how many actions, and the
digests of the claims, of the entries and of the exits. -/
def Tree.Ok : Tree M → Prop
  | .node b calls _ leg kid =>
    A b.under b.inst b.pre b.post b.n b.claims (chain H (inBlocks b.ds)) (chain H (outBlocks b.es)) ∧
    ChainIn H Q Dg.zero (inBlocks b.ds) ∧ ChainIn H Q Dg.zero (outBlocks b.es) ∧
    Hashing H Q (sees H N V b.inst leg kid) b.inst calls ∧
    (b.claims = Dg.zero ∨ established H (sees H N V b.inst leg kid) b.inst Dg.zero calls = some b.claims) ∧
    ∀ i, LegFits H Nm b.inst (leg i) (kid i).said ∧ ChainIn H Q Dg.zero ((leg i).blocks H V b.inst (kid i).said) ∧ (kid i).Ok

open Classical in
/-- The kernel's verifiers at a ledger of the tree: L1's own sight, and of a child's leg that it is the one of a batch below. -/
noncomputable def treeBackend (inst : Dg) {m : Nat} (leg : Fin m → ChildLeg) (kid : Fin m → Tree M) : Backend (Seen M) :=
  { l1Backend H Q N inst with
    leg := fun vk st p => (l1Backend H Q N inst).leg vk st p || decide (∃ i, vk = wide (V (leg i).code) ∧ st = (leg i).states H (kid i).said) }

noncomputable def Tree.backend : Tree M → Backend (Seen M)
  | .node b _ _ leg kid => treeBackend H Q N V b.inst leg kid

/-- **The proof system**: a finished check under a key of the step book says that the book made the step. -/
def Sound (step : Dg → Prop) : Prop := ∀ {under inst pre post : Dg} {n : Word} {claims d e : Dg}, step under → A under inst pre post n claims d e →
  ∃ x : Left, BookStep H Q pre inst post x ∧ zeroAc.In H Q x ∧ (zeroAc.after H x).words = n :: (claims.words ++ (d.words ++ e.words))
end

/-- `u` is a ledger of the tree `t`, at whatever depth. -/
inductive Tree.Has : Tree M → Tree M → Prop where
  | here (t : Tree M) : Tree.Has t t
  | deeper {b : Said} {calls : List (Call M)} {m : Nat} {leg : Fin m → ChildLeg} {kid : Fin m → Tree M} {u : Tree M} (i : Fin m) (h : Tree.Has (kid i) u) :
      Tree.Has (.node b calls m leg kid) u

variable {N : Native M} {V : List Dg → Dg} {Nm : Dg → Dg} {A : Dg → Dg → Dg → Dg → Word → Dg → Dg → Dg → Prop}

theorem Tree.Has.ok {t u : Tree M} (h : t.Has u) : t.Ok H Q N V Nm A → u.Ok H Q N V Nm A := by
  induction h with
  | here => exact id
  | deeper i _ ih => intro o; exact ih (o.2.2.2.2.2 i).2.2

theorem treeBackend_sigs (inst : Dg) {m : Nat} (leg : Fin m → ChildLeg) (kid : Fin m → Tree M) : TakesSigs H Q (treeBackend H Q N V inst leg kid) inst := by
  refine ⟨fun tx key com d0 a d1 before vk nonce slot u ps path few still h => ?_, (l1Backend_sigs (H := H) (Q := Q) N inst).change⟩
  obtain ⟨p, hp⟩ := (l1Backend_sigs (H := H) (Q := Q) N inst).leg tx key com d0 a d1 before vk nonce slot u ps path few still h
  exact ⟨p, by simp only [treeBackend, hp, Bool.true_or]⟩

/-- What L1 saw itself, the verifiers with the children take. -/
theorem ok_mono {inst : Dg} {m : Nat} (leg : Fin m → ChildLeg) (kid : Fin m → Tree M) {d : Discharge (Seen M)} (h : d.ok (H := H) (l1Backend H Q N inst) = true) :
    d.ok (H := H) (treeBackend H Q N V inst leg kid) = true := by
  cases d with
  | leg => simp only [Discharge.ok, treeBackend, Bool.or_eq_true]; exact .inl h
  | evidence _ _ _ _ e => cases e <;> exact h
  | _ => exact h

/-- **What a call shows, with the children's legs among what checks prove, the verifiers take**: a check that proves the digest of a child's leg proves that leg. -/
theorem finds_ok (nb : ¬ Broken H Q) {inst : Dg} {m : Nat} {leg : Fin m → ChildLeg} {kid : Fin m → Tree M}
    (hl : ∀ i, ChainIn H Q Dg.zero ((leg i).blocks H V inst (kid i).said)) {c : Call M} {d : Discharge (Seen M)}
    (h : c.finds H (sees H N V inst leg kid) inst = some d) (hq : d.Hashed H Q inst) : d.ok (H := H) (treeBackend H Q N V inst leg kid) = true := by
  classical
  by_cases k : c.finds H N inst = some d
  · exact ok_mono leg kid (Call.finds_ok k)
  cases c with
  | provenLeg tx key com d0 a d1 before vk nonce slot =>
    simp only [Call.finds] at h k
    split at h
    · rename_i s
      cases h
      simp only [sees, Bool.or_eq_true, decide_eq_true_eq] at s
      rcases s with s | ⟨i, rfl, e⟩
      · exact absurd (by rw [s]; rfl) k
      have q := chain_eq nb hq.claim (hl i) e
      simp only [Discharge.blocks, ChildLeg.blocks, legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at q
      obtain ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := q
      simp only [Discharge.ok, treeBackend, Bool.or_eq_true, decide_eq_true_eq]
      exact .inr ⟨i, rfl, rfl⟩
    · cases h
  | _ => exact absurd h k

theorem all_found_ok (nb : ¬ Broken H Q) {inst : Dg} {m : Nat} {leg : Fin m → ChildLeg} {kid : Fin m → Tree M}
    (hl : ∀ i, ChainIn H Q Dg.zero ((leg i).blocks H V inst (kid i).said)) : ∀ {cs : List (Call M)} {ds : List (Discharge (Seen M))},
    found H (sees H N V inst leg kid) inst cs = some ds → (∀ d ∈ ds, d.Hashed H Q inst) → ds.all (Discharge.ok (H := H) (treeBackend H Q N V inst leg kid)) = true
  | [], ds, h, _ => by cases h; rfl
  | c :: cs, ds, h, hq => by
    simp only [found, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨d, e, ds', e', rfl⟩ := h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨finds_ok nb hl e (hq _ List.mem_cons_self), all_found_ok nb hl e' fun x hx => hq x (List.mem_cons_of_mem _ hx)⟩

/-! ## Every ledger runs -/

variable {cfg : Config}

/-- What a batch did in the kernel, under the verifiers `be`. -/
structure TreeDid (H : Comp) (Q : Asked) (cfg : Config) (be : Backend (Seen M)) (b : Said) (s s' : L2State) (acts : List (Action (Seen M))) : Prop where
  run : applyAll cfg be s acts = some s'
  good : Good s'
  state : StateIn H Q s'
  root : RootIn H Q s'
  post : rootOf H s' = b.post
  count : w64 acts.length = b.n
  exits : acts.flatMap exitsOf = b.es.map fun e => e.pays H
  inbox : s'.inbox = s.inbox + b.ds.length

/-- **Every ledger of the tree runs.** L1 settled the batch at the top. Then at each ledger `u` of its tree, at any depth, some actions of the kernel take any state under the root that `u` was at to one
under the root that it is settled at, taking in the entries and paying the exits that `u`'s parent, or L1, was told. `step` are the keys of the step book: of a child whose own key names others, whoever
made it says what it is. -/
theorem every_ledger_runs {step : Dg → Prop} (sound : Sound H Q A step) (bc : BookCfg H Q cfg) {t u : Tree M} (ok : t.Ok H Q N V Nm A) (has : t.Has u) (key : step u.said.under)
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = u.said.pre) (nd : NextDeposits H Q cfg s.inbox u.said.ds) :
    Broken H Q ∨ ∃ acts s', TreeDid H Q cfg (u.backend H Q N V) u.said s s' acts := by
  by_cases nb : Broken H Q
  · exact .inl nb
  have o := has.ok ok
  obtain ⟨b, calls, m, leg, kid⟩ := u
  obtain ⟨acc, hd, he, hq, cl, kids⟩ := o
  simp only [Tree.said] at key e nd acc
  obtain ⟨x, st, hin, outs⟩ := sound key acc
  haveI : Nonempty (Seen M) := ⟨.oneTime default []⟩
  have sigs := treeBackend_sigs (H := H) (Q := Q) (N := N) (V := V) b.inst leg kid
  obtain ⟨_, _, o₂, _⟩ := outs_eq outs
  have ds := inBlocks_inj (chain_eq nb hin.deposits hd o₂)
  have close : (∃ (acts : List (Action (Seen M))) (s' : L2State), applyAll cfg (treeBackend H Q N V b.inst leg kid) s acts = some s' ∧ Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧
      rootOf H s' = b.post ∧ w64 acts.length = b.n ∧ acts.flatMap exitsOf = b.es.map fun e => e.pays H) →
      ∃ acts s', TreeDid H Q cfg (treeBackend H Q N V b.inst leg kid) b s s' acts := by
    rintro ⟨acts, s', r, g', w', ri', e', n, ex⟩
    exact ⟨acts, s', r, g', w', ri', e', n, ex, by rw [st.inbox nb g w ri e g' w' ri' e', ds]⟩
  refine .inr (close ?_)
  rcases cl with z | a
  · rw [z] at outs
    exact (settles bc sigs st hin hd he outs g w ri e nd).resolve_left nb
  · obtain ⟨bundle, f, _, q⟩ := established_eq a
    rw [q] at outs
    exact ((settles_with_claims bc sigs st hin (all_found_ok nb (fun i => (kids i).2.1) f (hq _ f).1) (hq _ f).1 (hq _ f).2 hd he outs g w ri e nd).resolve_left nb).2

/-! ## What moves a child's account -/

/-- The account of a child from one state to another: by batches of the children `is` of the tree, one after another, each from the root that the last one left; and by lamports or tokens sent to it from
above, which are nobody's in the child. -/
inductive LegsCarried (H : Comp) {m : Nat} (leg : Fin m → ChildLeg) (kid : Fin m → Tree M) (k : Key) : VkAccount → VkAccount → List (Fin m) → Prop where
  | same (v : VkAccount) : LegsCarried H leg kid k v v []
  | batch {v w : VkAccount} {is : List (Fin m)} (i : Fin m) (key : wide (leg i).key = k) (pre : wide (kid i).said.pre = v.commitment)
      (rest : LegsCarried H leg kid k { v with commitment := wide (kid i).said.post, port := adjust v.port (ofDeltas (deltasOf (leg i).gain 0#64 0#64)), nonce := (leg i).nonce.toNat + 1 } w is) :
      LegsCarried H leg kid k v w (i :: is)
  | sent {v w : VkAccount} {is : List (Fin m)} (a : Asset) (n : Nat) (rest : LegsCarried H leg kid k { v with port := bump a n v.port } w is) : LegsCarried H leg kid k v w is

namespace LegsCarried
variable {m : Nat} {leg : Fin m → ChildLeg} {kid : Fin m → Tree M} {k : Key}

theorem trans {u v w : VkAccount} {is js : List (Fin m)} (h : LegsCarried H leg kid k u v is) (h' : LegsCarried H leg kid k v w js) : LegsCarried H leg kid k u w (is ++ js) := by
  induction h with
  | same => exact h'
  | batch i key pre _ ih => exact .batch i key pre (ih h')
  | sent a n _ ih => exact .sent a n (ih h')

theorem vk {v w : VkAccount} {is : List (Fin m)} (h : LegsCarried H leg kid k v w is) : w.vk = v.vk := by
  induction h with
  | same => rfl
  | batch _ _ _ _ ih | sent _ _ _ ih => exact ih

/-- The roots are one chain: each batch begins where the last one ended. -/
def Chain (kid : Fin m → Tree M) : Digest → List (Fin m) → Digest → Prop
  | c, [], c' => c = c'
  | c, i :: is, c' => wide (kid i).said.pre = c ∧ Chain kid (wide (kid i).said.post) is c'

theorem chain {v w : VkAccount} {is : List (Fin m)} (h : LegsCarried H leg kid k v w is) : Chain kid v.commitment is w.commitment := by
  induction h with
  | same => rfl
  | batch _ _ pre _ ih => exact ⟨pre, ih⟩
  | sent _ _ _ ih => exact ih

/-- What the batches moved into the account in all. -/
def gains (leg : Fin m → ChildLeg) (is : List (Fin m)) : Int := (is.map fun i => (leg i).gain.toInt).sum

theorem port {v w : VkAccount} {is : List (Fin m)} (h : LegsCarried H leg kid k v w is) : net v.port native + gains leg is ≤ net w.port native := by
  induction h with
  | same => simp [gains]
  | batch i _ _ _ ih =>
    simp only [net_adjust, deltasOf, ite_true, ofDeltas, List.map_cons, List.map_nil, net, Int.add_zero] at ih
    simp only [gains, List.map_cons, List.sum_cons] at ih ⊢
    omega
  | sent a n _ ih =>
    simp only [net_bump] at ih
    split at ih <;> omega
end LegsCarried

/-- A child's key is no key that L1 reads: no signer's, program's or treasury's, the key of no book, and the root of no tree of one-time keys. In the code its digest has a label of its own. -/
structure Own (H : Comp) (Q : Asked) (N : Native M) (vk : Dg) : Prop where
  read : ∀ a, N.made a = true → N.vk a ≠ vk
  book : ∀ d, N.proves vk d = false
  tree : ∀ i d s path, ¬ SigOk H Q vk i d s path

variable {inst : Dg} {m : Nat} {leg : Fin m → ChildLeg} {kid : Fin m → Tree M}

/-- A leg under a child's key is a batch of a child. -/
theorem leg_is_a_batch {vk : Dg} (own : Own H Q N vk) {st : LegStatement} {p : Seen M} (h : (treeBackend H Q N V inst leg kid).leg (wide vk) st p = true) :
    ∃ i, st = (leg i).states H (kid i).said := by
  classical
  simp only [treeBackend, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨i, _, e⟩
  · exfalso
    cases p with
    | signer pk => obtain ⟨_, _, _, _, _, _, _, v, _, _, e, _, a, q, _⟩ := of_decide_eq_true h; exact own.read _ a (q.symm.trans (wide_inj e).symm)
    | program => obtain ⟨_, _, _, _, _, _, _, v, _, _, e, _, a, q, _⟩ := of_decide_eq_true h; exact own.read _ a (q.symm.trans (wide_inj e).symm)
    | vault => obtain ⟨_, _, _, _, _, _, _, v, _, _, e, _, a, q, _⟩ := of_decide_eq_true h; exact own.read _ a (q.symm.trans (wide_inj e).symm)
    | tx => obtain ⟨_, _, _, _, _, _, _, v, _, _, e, _, a⟩ := of_decide_eq_true h; exact a
    | address => obtain ⟨_, _, _, _, _, _, _, v, _, _, e, _, a⟩ := of_decide_eq_true h; exact a
    | oneTime => obtain ⟨_, _, _, _, _, _, _, v, _, _, e, _, _, _, a⟩ := of_decide_eq_true h; obtain rfl := wide_inj e; exact own.tree _ _ _ _ a
    | proof => obtain ⟨_, _, _, _, _, _, _, v, _, _, e, _, a⟩ := of_decide_eq_true h; obtain rfl := wide_inj e; rw [own.book] at a; cases a
  · exact ⟨i, e⟩

theorem updated_carried {vk : Dg} (own : Own H Q N vk) {tx : Digest} {slot : Nat} {k : Key} {v w : VkAccount} (u : Updated (treeBackend H Q N V inst leg kid) tx slot k v w) :
    v.vk = wide vk → ∃ is, LegsCarried H leg kid k v w is := by
  induction u with
  | same v => exact fun _ => ⟨[], .same v⟩
  | @leg v w g key ok _ ih =>
    intro e
    rw [e] at ok
    obtain ⟨i, q⟩ := leg_is_a_batch own ok
    obtain ⟨is, c⟩ := ih e
    simp only [VkAccount.states, ChildLeg.states, legSt, LegStatement.mk.injEq] at q
    obtain ⟨_, qk, qn, _, qb, qa, qd⟩ := q
    refine ⟨i :: is, .batch i (qk.symm.trans key) qb.symm ?_⟩
    rw [VkAccount.after, qa, qd, qn] at c
    exact c

/-- **A child's account goes by the child's batches**: over any actions that the kernel takes under what L1 saw, the account stays the child's, under its key, and is moved by batches of the tree, each
from the root that the one before left. -/
theorem child_goes_by_its_batches {vk : Dg} (own : Own H Q N vk) {k : Key} : ∀ {acts : List (Action (Seen M))} {s s' : L2State} {v : VkAccount},
    applyAll cfg (treeBackend H Q N V inst leg kid) s acts = some s' → get k s.accounts = some (.vk v) → v.vk = wide vk →
      ∃ w is, get k s'.accounts = some (.vk w) ∧ LegsCarried H leg kid k v w is
  | [], s, s', v, h, g, _ => by obtain rfl := Option.some.inj h; exact ⟨v, [], g, .same v⟩
  | a :: acts, s, s', v, h, g, e => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i m₁ ha
    obtain ⟨u, gu, _, moved⟩ := vkAccount_needs_its_key ha g
    have one : ∃ is, LegsCarried H leg kid k v u is := by
      rcases moved with rfl | ⟨_, _, up⟩ | ⟨_, _, auth, _, _, up⟩ | ⟨d, _, _, rfl⟩
      · exact ⟨[], .same _⟩
      · exact updated_carried own up e
      · classical
        have agreed := up.handover
        cases auth with
        | oneTime ps path =>
          obtain ⟨_, _, _, _, q, _, _, _, _, sig⟩ := of_decide_eq_true agreed
          obtain rfl := wide_inj (q.symm.trans e)
          exact absurd sig (own.tree _ _ _ _)
        | _ =>
          obtain ⟨a', _, made, q, _⟩ := of_decide_eq_true agreed
          exact absurd (wide_inj (q.symm.trans e)) (own.read _ made)
      · exact ⟨[], .sent d.asset d.amount (.same _)⟩
    obtain ⟨is, c⟩ := one
    obtain ⟨w, js, gw, c'⟩ := child_goes_by_its_batches own h gu (c.vk.trans e)
    exact ⟨w, is ++ js, gw, c.trans c'⟩

/-! ## What a child has -/

variable {P : Type} {be : Backend P}

/-- The lamports of the entry number `i`. -/
def cameAt (cfg : Config) (i : Nat) : Int :=
  match cfg.deposits[i]? with
  | some d => if d.asset = native then (d.amount : Int) else 0
  | none => 0

/-- The lamports of the first `n` entries. -/
def came (cfg : Config) : Nat → Int
  | 0 => 0
  | n + 1 => came cfg n + cameAt cfg n

/-- One action moves the vault by the entries it takes and the exits it asks for. -/
theorem action_vault {s s' : L2State} {a : Action P} (h : apply cfg be s a = some s') :
    net s'.vault native - came cfg s'.inbox = net s.vault native - came cfg s.inbox - net (amounts (exitsOf a)) native := by
  cases a with
  | exec e =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := clear_some (exec_clears h).2
    simp only [exitsOf, net_adjust, net_neg, net_paid (counted_native cfg)]; omega
  | register => obtain rfl := (Option.some.inj h).symm; simp [exitsOf, amounts, net]
  | draw n =>
    obtain ⟨_, _, rfl⟩ := draw_some h
    simp only [net_bump, exitsOf, amounts, List.map_cons, List.map_nil, net, ite_true]; omega
  | create => obtain ⟨_, _, _, _, rfl⟩ := create_some h; simp [exitsOf, amounts, net]
  | upgrade k vk auth p =>
    simp only [apply] at h
    split at h
    · obtain ⟨_, _, _, _, rfl⟩ := rekey_some h; simp [exitsOf, amounts, net]
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    rename_i d ed
    split at h
    · cases h
    obtain rfl := (Option.some.inj h).symm
    by_cases e : d.asset = native
    · simp only [e, counted_native, ite_true, net_bump, came, cameAt, ed, exitsOf, amounts, List.map_nil, net]; omega
    · split <;> simp only [net_bump, ite_eq_right e, came, cameAt, ed, exitsOf, amounts, List.map_nil, net] <;> omega
  | refund d =>
    obtain ⟨ed, _, rfl⟩ := refund_some h
    simp only [came, cameAt, ed, exitsOf, amounts, List.map_cons, List.map_nil, net]; omega
  | tick => obtain rfl := (Option.some.inj h).symm; simp [exitsOf, amounts, net]

theorem actions_vault : ∀ {acts : List (Action P)} {s s' : L2State}, applyAll cfg be s acts = some s' →
    net s'.vault native - came cfg s'.inbox = net s.vault native - came cfg s.inbox - net (amounts (acts.flatMap exitsOf)) native
  | [], s, s', h => by obtain rfl := Option.some.inj h; simp [amounts, net]
  | a :: acts, s, s', h => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i u ha
    have h₁ := action_vault ha
    have h₂ := actions_vault h
    simp only [List.flatMap_cons, amounts, List.map_append, net_append] at h₁ h₂ ⊢
    omega

theorem came_next : ∀ {ds : List Crossing} {n : Nat}, NextDeposits H Q cfg n ds → came cfg (n + ds.length) = came cfg n + total' ds
  | [], n, _ => by simp [total']
  | d :: ds, n, h => by
    obtain ⟨⟨e, at_, is⟩, rest⟩ := NextDeposits.tail h
    have := came_next rest
    have one : cameAt cfg n = (d.lamports : Int) := by
      simp only [cameAt, at_]
      rcases is with ⟨k, rfl⟩ | ⟨k, _, _, _, _, rfl⟩ | ⟨k, _, _, _, _, rfl⟩ | ⟨k, _, mint, _, _, rfl⟩
      · rw [Crossing.lamports_of (by rw [k]; decide)]; simp
      · rw [Crossing.lamports_of (by rw [k]; decide)]; simp
      · rw [Crossing.lamports_of (by rw [k]; decide)]; simp
      · rw [Crossing.lamports_token k]; simp [mintAsset_ne_native H d.kind mint]
    rw [show n + (d :: ds).length = n + 1 + ds.length by simp only [List.length_cons]; omega, this]
    simp only [came, one, total', List.map_cons, List.sum_cons]; omega

theorem net_exits : ∀ es : List Crossing, net (amounts (es.map fun e => e.pays H)) native = total' es
  | [] => rfl
  | e :: es => by
    have := net_exits es
    by_cases t : e.kind &&& 0xff#64 = kToken
    · simp only [amounts, total', List.map_cons, List.sum_cons, Crossing.pays_token t, Crossing.lamports_token t, net, ite_eq_right (mintAsset_ne_native H e.kind e.data)] at this ⊢
      omega
    · simp only [amounts, total', List.map_cons, List.sum_cons, Crossing.pays_of t, Crossing.lamports_of t, net, ite_true] at this ⊢
      omega

/-- **What a ledger counts as its own moves by what it takes in less what it pays.** -/
theorem vault_moves {be : Backend (Seen M)} {b : Said} {s s' : L2State} {acts : List (Action (Seen M))} (d : TreeDid H Q cfg be b s s' acts) (nd : NextDeposits H Q cfg s.inbox b.ds) :
    net s'.vault native = net s.vault native + total' b.ds - total' b.es := by
  have h := actions_vault d.run
  rw [d.inbox, came_next nd, d.exits, net_exits] at h
  omega

/-- A child's batches, one after another in the kernel, each under the verifiers that L1 had for it. A child has its own entries `cfg`: those its parent's transactions named. -/
inductive Lives (H : Comp) (Q : Asked) (cfg : Config) : L2State → List Said → L2State → Prop where
  | nil (s : L2State) : Lives H Q cfg s [] s
  | cons {s u s' : L2State} {b : Said} {bs : List Said} {be : Backend (Seen M)} {acts : List (Action (Seen M))} (d : TreeDid H Q cfg be b s u acts) (nd : NextDeposits H Q cfg s.inbox b.ds)
      (rest : Lives H Q cfg u bs s') : Lives H Q cfg s (b :: bs) s'

theorem Lives.vault {s s' : L2State} {bs : List Said} (h : Lives (M := M) H Q cfg s bs s') :
    net s'.vault native = net s.vault native + (bs.map fun b => total' b.ds - total' b.es).sum := by
  induction h with
  | nil => simp
  | cons d nd _ ih => rw [ih, vault_moves d nd]; simp only [List.map_cons, List.sum_cons]; omega

theorem Lives.good {s s' : L2State} {bs : List Said} (h : Lives (M := M) H Q cfg s bs s') : Good s → Good s' := by
  induction h with
  | nil => exact id
  | cons d _ _ ih => exact fun _ => ih d.good

theorem vault_nonneg {s : L2State} (g : Good s) : 0 ≤ net s.vault native := by
  obtain ⟨v, _, e⟩ := g.vault
  rw [e]; simp only [net, ite_true]; omega

/-- **Nobody below takes out more than was put in.** A child that began with nothing has paid, over any number of batches, no more than it took in. -/
theorem no_more_out_than_in {s s' : L2State} {bs : List Said} (h : Lives (M := M) H Q cfg s bs s') (g : Good s) (empty : net s.vault native = 0) :
    (bs.map fun b => total' b.es).sum ≤ (bs.map fun b => total' b.ds).sum := by
  have v := h.vault
  have p := vault_nonneg (h.good g)
  have split : ∀ l : List Said, (l.map fun b => total' b.ds - total' b.es).sum = (l.map fun b => total' b.ds).sum - (l.map fun b => total' b.es).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [split] at v
  omega

/-- **What a parent holds for a child covers what the child counts as its own**, after a batch of the parent as before it: the account moved by the batches `is`, and the child went through the same. -/
theorem covered_stays {k : Key} {v w : VkAccount} {is : List (Fin m)} (c : LegsCarried H leg kid k v w is) (fits : ∀ i ∈ is, LegFits H Nm inst (leg i) (kid i).said)
    {s s' : L2State} (h : Lives (M := M) H Q cfg s (is.map fun i => (kid i).said) s') (covers : net s.vault native ≤ net v.port native) :
    net s'.vault native ≤ net w.port native := by
  have p := c.port
  have q := h.vault
  have e : (((is.map fun i => (kid i).said)).map fun b => total' b.ds - total' b.es).sum = LegsCarried.gains leg is := by
    clear p q h c
    induction is with
    | nil => rfl
    | cons i is ih =>
      have := (fits i List.mem_cons_self).gain
      simp only [LegsCarried.gains, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih fun j hj => fits j (List.mem_cons_of_mem _ hj)]
      omega
  rw [e] at q
  omega

/-! ## Down a path of ledgers -/

theorem holds_nonneg {a : Account} (h : GoodAcc a) : 0 ≤ net a.holds native := by
  cases h with
  | svm l x _ _ => simp only [Account.holds, net, ite_true]; omega
  | token l a n x _ ha _ _ => simp only [Account.holds, net, ite_true, ite_eq_right ha]; omega
  | mint l a n x _ ha _ _ => simp only [Account.holds, net, ite_true, ite_eq_right ha]; omega
  | vk v h =>
    cases hp : v.port with
    | nil => simp only [Account.holds, hp, net]; omega
    | cons => have := h.port; rw [hp] at this; simp only [Account.holds, hp]; cases this <;> simp only [net, ite_true] <;> (try rw [ite_eq_right (by assumption)]) <;> omega

theorem held_nonneg : ∀ {l : Ledger}, (∀ e ∈ l, GoodAcc e.2) → 0 ≤ net (held l) native
  | [], _ => by simp [held, net]
  | e :: l, h => by
    have := held_nonneg (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := holds_nonneg (h e List.mem_cons_self)
    simp only [held, List.flatMap_cons, net_append] at *
    omega

/-- An account of a key has no more than its ledger. -/
theorem port_within {s : L2State} (g : Good s) (b : Backed s) {k : Key} {v : VkAccount} (h : get k s.accounts = some (.vk v)) : net v.port native ≤ net s.vault native := by
  have rest : 0 ≤ net (held (put k (.vk { v with port := [] }) s.accounts)) native := by
    refine held_nonneg fun e he => ?_
    rcases mem_put he with rfl | he
    · obtain ⟨j, mj⟩ := mem_of_get h
      cases g.ledger.accounts _ mj with
      | vk _ gv => exact .vk _ ⟨gv.vk, gv.floor, gv.commitment, gv.nonce, .none⟩
    · exact g.ledger.accounts e he
  rw [held_put, h] at rest
  simp only [heldBy, Option.map_some, Option.getD_some, Account.holds, net] at rest
  unfold Backed supply at b
  simp only [ite_true] at b
  omega

/-- `u` is a ledger below `s`: a child of it, or of one below it. Each has the state of its account's commitment, and is covered (`covered_stays`). -/
inductive Beneath (H : Comp) : L2State → L2State → Prop where
  | here (s : L2State) : Beneath H s s
  | child {s t u : L2State} (b : Beneath H s t) {k : Key} {v : VkAccount} (at_ : get k t.accounts = some (.vk v)) (root : v.commitment = wide (rootOf H u))
      (covers : net u.vault native ≤ net v.port native) (good : Good t) (backed : Backed t) : Beneath H s u

/-- **No ledger below has more than the one above it all**, at any depth: what it could ever pay out is within what L1 holds for the first. -/
theorem no_ledger_below_has_more {s u : L2State} (h : Beneath H s u) : net u.vault native ≤ net s.vault native := by
  induction h with
  | here => omega
  | child _ at_ _ covers good backed ih => have := port_within good backed at_; omega

/-! ## Who is paid above -/

/-- `y` is the digest of a leg's statement in the transaction `tx`. -/
def LegIn (H : Comp) (Q : Asked) (tx y : Dg) : Prop :=
  ∃ (k cm : Dg) (d0 a d1 : Word) (b vk i : Dg) (n t : Word), y = chain H (legOf tx k cm d0 a d1 b vk i n t) ∧ ChainIn H Q Dg.zero (legOf tx k cm d0 a d1 b vk i n t)

theorem LegIn.one (nb : ¬ Broken H Q) {tx tx' y : Dg} (h : LegIn H Q tx y) (h' : LegIn H Q tx' y) : tx = tx' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, q⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, e, q'⟩ := h'
  have := chain_eq nb q q' e
  simp only [legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq] at this
  exact this.1

/-- `y` is the digest of a statement of another kind: its last block begins with another word than a leg's. -/
def Other (H : Comp) (Q : Asked) (y : Dg) : Prop := ∃ z e : Dg, y = H z e ∧ Q z e ∧ e.a ≠ 1#64

theorem Other.no_leg (nb : ¬ Broken H Q) {tx y : Dg} (o : Other H Q y) : ¬ LegIn H Q tx y := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, rfl, q⟩
  obtain ⟨z, e, h, q', ne⟩ := o
  have q := ((ChainIn.append (l := callOf _ _ _ _ _ _ ++ [_, _, _]) (m := [_])).1 (by simpa only [legOf, List.append_assoc, List.cons_append, List.nil_append] using q)).2.1
  have := (block_inj nb q q' (by rw [← h]; rfl)).2
  exact ne (by rw [← this])

theorem Other.of_two {a b e : Dg} (q : ChainIn H Q Dg.zero [a, b, e]) (ne : e.a ≠ 1#64) : Other H Q (chain H [a, b, e]) := ⟨_, e, rfl, q.2.2.1, ne⟩

/-- What a run says of each leg that it leaves as a claim: its transaction pays what its digest names, in this batch. -/
def ClaimsPaid (H : Comp) (Q : Asked) (x : Left) (tx y : Dg) : Prop := y ∈ x.claims → LegIn H Q tx y → ∃ xs, Pays H Q tx xs ∧ xs.Sublist x.exits

theorem run_leg_pays (nb : ¬ Broken H Q) {k : Nat} {c : Cx} {x : Left} {r : Dg} (run : Run H Q k c x r) :
    (c.op = 0#64 → ∀ tx y, ClaimsPaid H Q x tx y) ∧
    (c.op ≠ 0#64 → ∃ (left : List Crossing) (ks : List Dg) (rest : List Crossing), c.pay = owed H left ∧ OwedIn H Q left ∧ c.tx = chainFrom H c.nm ks ∧ ChainIn H Q c.nm ks ∧
      x.exits = left ++ rest ∧ ∀ tx y, tx = c.tx ∨ ClaimsPaid H Q x tx y) := by
  induction run with
  | halt c idle _ _ => exact ⟨fun _ _ _ m => (by cases m), fun b => absurd idle b⟩
  | @more k k' c c' x y r step rest ih =>
    -- What the rest of the run leaves, all of it leaves.
    have up : ∀ {tx z}, ClaimsPaid H Q y tx z → (z ∈ x.claims → ¬ LegIn H Q tx z) → ClaimsPaid H Q (x.add y) tx z := fun h no m l => by
      rcases List.mem_append.1 m with m | m
      · exact absurd l (no m)
      · obtain ⟨xs, p, s⟩ := h m l
        exact ⟨xs, p, s.trans (List.sublist_append_right _ _)⟩
    -- An action of one item.
    have alone : c'.op = 0#64 → (∀ z ∈ x.claims, Other H Q z) → ∀ tx z, ClaimsPaid H Q (x.add y) tx z := fun o no tx z =>
      up (ih.1 o tx z) fun m => (no z m).no_leg nb
    -- An item that opens a transaction.
    have opens : ∀ {tx s pay : Dg}, c'.op ≠ 0#64 → x.claims = [] → c'.tx = tx → c'.pay = pay → c'.nm = chain H [H s pay] → Q s pay → ChainIn H Q Dg.zero [H s pay] →
        ∀ t z, ClaimsPaid H Q (x.add y) t z := fun {tx s pay} o no et ep en hs hn t z m l => by
      obtain ⟨left, ks, more, h₁, h₂, h₃, h₄, h₅, all⟩ := ih.2 o
      rw [en] at h₃ h₄
      rw [ep] at h₁
      rw [et] at h₃ all
      subst h₁
      have m : z ∈ y.claims := by simpa only [Left.add, no, List.nil_append] using m
      rcases all t z with rfl | p
      · exact ⟨left, ⟨s, ks, h₃, ChainIn.append (l := [_]).2 ⟨hn, h₄⟩, hs, h₂⟩, by
          simp only [Left.add, h₅]; exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)⟩
      · obtain ⟨xs, p, s⟩ := p m l
        exact ⟨xs, p, s.trans (List.sublist_append_right _ _)⟩
    -- An item of a transaction, that pays nothing.
    have inside : ∀ {ks' : List Dg}, c'.op ≠ 0#64 → x.exits = [] → c'.pay = c.pay → c'.tx = c.tx → c'.nm = chainFrom H c.nm ks' → ChainIn H Q c.nm ks' →
        (∀ t z, z ∈ x.claims → LegIn H Q t z → t = c.tx) →
        ∃ (left : List Crossing) (ks : List Dg) (rest : List Crossing), c.pay = owed H left ∧ OwedIn H Q left ∧ c.tx = chainFrom H c.nm ks ∧ ChainIn H Q c.nm ks ∧
          (x.add y).exits = left ++ rest ∧ ∀ tx z, tx = c.tx ∨ ClaimsPaid H Q (x.add y) tx z := fun {ks'} o e ep et en qn mine => by
      obtain ⟨left, ks, more, h₁, h₂, h₃, h₄, h₅, all⟩ := ih.2 o
      rw [en] at h₃ h₄
      refine ⟨left, ks' ++ ks, more, ep ▸ h₁, h₂, by rw [chainFrom_append, ← et]; exact h₃, ChainIn.append.2 ⟨qn, h₄⟩, by simp only [Left.add, e, List.nil_append, h₅], fun t z => ?_⟩
      by_cases q : t = c.tx
      · exact .inl q
      · exact .inr (up ((all t z).resolve_left (by rw [et]; exact q)) fun m l => q (mine t z m l))
    have none_ : ∀ {l : List Dg}, l = [] → ∀ z ∈ l, Other H Q z := fun e z m => by rw [e] at m; cases m
    cases step with
    | tick _ idle | register _ _ _ idle | mint _ _ _ idle | bridge _ _ _ _ idle | draw _ _ idle => exact ⟨fun _ => alone idle (none_ rfl), fun b => absurd idle b⟩
    | deposit _ _ _ _ _ _ _ _ _ _ _ idle => exact ⟨fun _ => alone idle (none_ rfl), fun b => absurd idle b⟩
    | credit _ _ _ _ _ _ _ _ idle | arrive _ _ _ _ _ _ _ _ idle => exact ⟨fun _ => alone idle (none_ rfl), fun b => absurd idle b⟩
    | tokens _ _ _ _ _ _ _ _ idle | bring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ idle => exact ⟨fun _ => alone idle (none_ rfl), fun b => absurd idle b⟩
    | bounce _ _ _ _ _ _ _ idle _ _ _ _ _ hs =>
      exact ⟨fun _ => alone idle fun z m => by rw [List.mem_singleton.1 m]; exact ⟨_, _, rfl, hs.2.2.2.1, by simp⟩, fun b => absurd idle b⟩
    | create _ _ _ _ _ _ floored _ _ _ idle _ _ _ _ _ _ _ _ hf =>
      refine ⟨fun _ => alone idle fun z m => ?_, fun b => absurd idle b⟩
      cases floored
      · cases m
      · rw [List.mem_singleton.1 m]; exact .of_two hf (by decide)
    | upgrade _ _ _ _ _ _ _ _ _ _ signed idle _ _ _ _ _ _ _ _ _ _ hc hf =>
      refine ⟨fun _ => alone idle fun z m => ?_, fun b => absurd idle b⟩
      rcases List.mem_append.1 m with m | m
      · split at m
        · cases m
        · rw [List.mem_singleton.1 m]; exact .of_two hc (by decide)
      · split at m
        · rw [List.mem_singleton.1 m]; exact .of_two hf (by decide)
        · cases m
    | call _ _ _ _ _ _ s tx pay _ _ idle _ _ _ _ _ _ _ _ _ _ hs hn _ => exact ⟨fun _ => opens (by simp) rfl rfl rfl rfl hs hn, fun b => absurd idle b⟩
    | begin _ tx s pay idle hs hn he => exact ⟨fun _ => opens (by simp) rfl rfl rfl rfl hs hn, fun b => absurd idle b⟩
    | write _ k _ _ _ _ _ _ _ _ _ _ _ first _ _ _ _ _ _ _ _ _ _ _ hn =>
      have b : c.op ≠ 0#64 := by rw [first]; decide
      exact ⟨fun o => absurd o b, fun _ => inside (ks' := [k]) b rfl rfl rfl rfl ⟨hn, trivial⟩ fun _ _ m => by cases m⟩
    | leg _ k _ _ _ _ _ _ _ _ _ _ _ _ _ _ signed opened _ _ _ _ _ _ _ _ _ _ _ good hl hn _ _ =>
      refine ⟨fun o => absurd o opened, fun _ => inside (ks' := [k]) (by simp) rfl rfl rfl rfl ⟨hn, trivial⟩ fun t z m l => ?_⟩
      cases signed
      · obtain rfl := good.claimed rfl
        simp only [Bool.false_eq_true, ite_false, List.mem_singleton] at m
        subst m
        exact l.one nb ⟨_, _, _, _, _, _, _, _, _, _, rfl, hl⟩
      · simp at m
    | exit _ e rest opened _ _ _ _ _ _ hp owes _ =>
      refine ⟨fun o => absurd o opened, fun _ => ?_⟩
      obtain ⟨left, ks, more, h₁, h₂, h₃, h₄, h₅, all⟩ := ih.2 opened
      simp only at h₁
      subst h₁
      exact ⟨e :: left, ks, more, owes, ⟨hp.1, hp.2.1, hp.2.2, h₂⟩, h₃, h₄, by simp only [Left.add, h₅, List.cons_append, List.nil_append],
        fun t z => (all t z).imp id fun p => up p fun m => by cases m⟩
    | send _ e rest _ _ opened _ _ _ _ _ _ hp owes _ =>
      refine ⟨fun o => absurd o opened, fun _ => ?_⟩
      obtain ⟨left, ks, more, h₁, h₂, h₃, h₄, h₅, all⟩ := ih.2 opened
      simp only at h₁
      subst h₁
      exact ⟨e :: left, ks, more, owes, ⟨hp.1, hp.2.1, hp.2.2, h₂⟩, h₃, h₄, by simp only [Left.add, h₅, List.cons_append, List.nil_append],
        fun t z => (all t z).imp id fun p => up p fun m => by cases m⟩
    | finish _ fee done' opened _ _ _ _ _ _ named paid _ he =>
      refine ⟨fun o => absurd o opened, fun _ => ⟨[], [], _, paid, trivial, named.symm, trivial, rfl, fun t z => .inr (up (ih.1 rfl t z) fun m => ?_)⟩⟩
      split at m
      · rw [List.mem_singleton.1 m]; exact Other.no_leg nb ⟨_, _, rfl, he, by simp [evEnd]⟩
      · cases m

/-- **A child's exits that go on up are paid by its parent**: where a batch leaves the claim of a child's leg, the exits that the leg's transaction names are among those that the batch pays, all of
them and in their order. -/
theorem ups_are_paid (nb : ¬ Broken H Q) {pre inst post : Dg} {x : Left} (h : BookStep H Q pre inst post x) {g : ChildLeg} {b : Said} (m : chain H (g.blocks H V inst b) ∈ x.claims)
    (hl : ChainIn H Q Dg.zero (g.blocks H V inst b)) (ho : OwedIn H Q (b.es.filter fun x => !x.lands)) (hs : Q (settleSalt H b.ds b.es g.number) (owed H (b.es.filter fun x => !x.lands)))
    (ht : ChainIn H Q Dg.zero (H (settleSalt H b.ds b.es g.number) (owed H (b.es.filter fun x => !x.lands)) :: g.touched)) : (b.es.filter fun x => !x.lands).Sublist x.exits := by
  obtain ⟨_, _, op, _, _, _, _, run⟩ := h
  obtain ⟨xs, p, s⟩ := (run_leg_pays nb run).1 op (g.tx H b) _ m ⟨_, _, _, _, _, _, _, _, _, _, rfl, hl⟩
  rwa [names_one nb p ⟨_, _, rfl, ht, hs, ho⟩] at s

/-- An execution with two legs, no writes, and a transaction naming a second
distinct key really has that key on the second leg, in either execution order. -/
theorem other_leg_named {s s' : L2State} {e : Exec P} (h : exec cfg be s e = some s')
    (writes : e.writes = []) {a b : Leg P} (legs : e.legs = [a, b] ∨ e.legs = [b, a])
    {ks : List Key} (names : cfg.names e.tx = some ks) {to : Key} (named : to ∈ ks)
    (other : to ≠ a.key) : b.key = to := by
  have does := (exec_clears h).1
  unfold Exec.does at does
  rw [Bool.and_eq_true, names] at does
  have mem := List.contains_iff_mem.1 (List.all_eq_true.1 does.2 to named)
  rcases legs with eq | eq <;> simp [Exec.touches, writes, eq, other] at mem <;> exact mem.symm

/-- The credit of the other leg in the post-state. Conservation charges exits and
the native fee once, regardless of the order in which the two legs ran. -/
theorem two_leg_credit {s s' : L2State} {e : Exec P} (h : exec cfg be s e = some s')
    (writes : e.writes = []) {a b : Leg P} (legs : e.legs = [a, b] ∨ e.legs = [b, a])
    (ne : a.key ≠ b.key) :
    ∃ v w, get b.key s.accounts = some (.vk v) ∧ get b.key s'.accounts = some (.vk w) ∧
      ∀ asset, net w.port asset + net (ofDeltas a.deltas) asset + net (amounts e.exits) asset +
        (if native = asset then (e.fee : Int) else 0) = net v.port asset := by
  obtain ⟨_, _, l, written, l', ew, ran, bal, _, rfl⟩ := clear_some (exec_clears h).2
  rw [writes] at ew
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ew)
  have mem : b ∈ e.legs := by rcases legs with eq | eq <;> simp [eq]
  obtain ⟨v, _, hv, _, _⟩ := legAllCfg_each _ ran b mem
  obtain ⟨w, hw, _⟩ := legAllCfg_vk _ ran hv
  refine ⟨v, w, hv, hw, fun asset => ?_⟩
  have port := legAllCfg_port _ ran hv hw asset
  have total := balanced_net bal asset
  rcases legs with eq | eq <;>
    simp only [legFlow, eq, List.filter_cons, beq_iff_eq, ite_eq_right ne, ite_true,
      List.filter_nil, List.flatMap_cons, List.flatMap_nil, net_append, net, flow] at port total <;> omega

theorem total_split (es : List Crossing) :
    total' es = total' (es.filter Crossing.lands) + total' (es.filter fun x => !x.lands) := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    cases e : x.lands <;> simp [total', e] at ih ⊢ <;> omega

/-- With two distinct accounts the source leg is checked against the source
account in the initial ledger, even when the recipient leg runs first. -/
theorem two_leg_checked {s s' : L2State} {e : Exec P} (h : exec cfg be s e = some s')
    (writes : e.writes = []) {a b : Leg P} (legs : e.legs = [a, b] ∨ e.legs = [b, a])
    (ne : a.key ≠ b.key) {v : VkAccount} (src : get a.key s.accounts = some (.vk v)) :
    be.leg v.vk (v.states e.tx s.slot a) a.proof = true := by
  obtain ⟨_, _, _, _, _, ew, ran, _⟩ := clear_some (exec_clears h).2
  rw [writes] at ew
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ew)
  rcases legs with eq | eq <;> simp only [eq, legAllCfg] at ran
  · split at ran
    · cases ran
    rename_i _ ea
    obtain ⟨u, gu, ok, _⟩ := legCfg_some ea
    obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans src))
    exact ok
  · split at ran
    · cases ran
    rename_i _ eb
    obtain ⟨_, _, _, _, rfl⟩ := legCfg_some eb
    split at ran
    · cases ran
    rename_i _ ea
    obtain ⟨u, gu, ok, _⟩ := legCfg_some ea
    rw [get_put, ite_eq_right (Ne.symm ne)] at gu
    obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans src))
    exact ok

/-- **Landing exits credit their named account.** The executed child statement
identifies the batch and its transaction. The latter names the recipient in the
book. All landings in the batch go there, so the increase in the recipient's port,
plus what the recipient put into the child and the transaction fee, equals their
total. Exits continuing upward are charged separately. -/
theorem landing_is_paid (bc : BookCfg H Q cfg) {s s' : L2State} {e : Exec P}
    (h : exec cfg be s e = some s') (writes : e.writes = []) {a b : Leg P}
    (legs : e.legs = [a, b] ∨ e.legs = [b, a]) {g : ChildLeg} {batch : Said}
    (fit : LegFits H Nm inst g batch) {v : VkAccount}
    (src : get a.key s.accounts = some (.vk v)) (statement : v.states e.tx s.slot a = g.states H batch)
    (asked : ChainIn H Q Dg.zero (H (settleSalt H batch.ds batch.es g.number)
      (owed H (batch.es.filter fun x => !x.lands)) :: g.touched))
    (exits : e.exits = (batch.es.filter fun x => !x.lands).map fun x => (native, x.n.toNat))
    {x : Crossing} (land : x ∈ batch.es.filter Crossing.lands) :
    be.leg v.vk (g.states H batch) a.proof = true ∧
    a.key = wide g.key ∧ b.key = wide x.to ∧ x.kind = kValue ∧
    (∀ y ∈ batch.es.filter Crossing.lands, y.to = x.to) ∧
    ∃ before after, get (wide x.to) s.accounts = some (.vk before) ∧
      get (wide x.to) s'.accounts = some (.vk after) ∧
      net after.port native + total' batch.ds + e.fee =
        net before.port native + total' (batch.es.filter Crossing.lands) := by
  have st := statement
  simp only [VkAccount.states, ChildLeg.states, legSt, LegStatement.mk.injEq] at statement
  obtain ⟨tx, key, _, _, _, _, delta⟩ := statement
  obtain ⟨to, ne, touched, all⟩ := fit.lands.resolve_left (fun eq => by rw [eq] at land; cases land)
  obtain rfl : x.to = to := all x land
  have names : cfg.names e.tx = some (g.touched.map wide) := by rw [tx]; exact bc.names _ _ asked
  have named : wide x.to ∈ g.touched.map wide := by rcases touched with eq | eq <;> simp [eq]
  have other : wide x.to ≠ a.key := by rw [key]; exact fun eq => ne (wide_inj eq)
  have dest := other_leg_named h writes legs names named other
  have diff : a.key ≠ b.key := by rw [dest]; exact Ne.symm other
  obtain ⟨before, after, hv, hw, bal⟩ := two_leg_credit h writes legs diff
  rw [dest] at hv hw
  have ok := two_leg_checked h writes legs diff src
  rw [st] at ok
  refine ⟨ok, key, dest, fit.value _ (List.mem_append_right _ (List.mem_filter.1 land).1), all, before, after, hv, hw, ?_⟩
  have out := bal native
  have amount : net (ofDeltas a.deltas) native = g.gain.toInt := by rw [delta]; simp [deltasOf, ofDeltas, net]
  have paid : ((batch.es.filter fun x => !x.lands).map fun x => (native, x.n.toNat)) = (batch.es.filter fun x => !x.lands).map fun e => e.pays H :=
    List.map_congr_left fun y m => (Crossing.pays_of (by rw [fit.value y (List.mem_append_right _ (List.mem_filter.1 m).1)]; decide)).symm
  rw [amount, fit.gain, exits, paid, net_exits, ite_eq_left rfl, total_split batch.es] at out
  omega

/-- A different recipient cannot replace the named one in a two-leg execution. -/
#tooth tooth_landing_not_redirected : ∀ {s s' : L2State} {e : Exec P} {a b : Leg P} {ks : List Key} {to : Key},
    exec cfg be s e = some s' → e.writes = [] → (e.legs = [a, b] ∨ e.legs = [b, a]) →
    cfg.names e.tx = some ks → to ∈ ks → to ≠ a.key → ¬ b.key ≠ to := by
  intro s s' e a b ks to run writes legs names named ne wrong
  exact wrong (other_leg_named run writes legs names named ne)

open PanZk.Zkvm.SolanaSquared.Example in
/-- The same two-leg payment, redirected to a third account, still balances
and passes both leg checks. The kernel credits the intended seven lamports,
but refuses the redirected execution because its transaction names the cell. -/
#tooth tooth_landing_exec_refuses_redirect :
    let thief := 5#400
    let s := { start with accounts := (thief, .vk ⟨keyUnrolled, some floor5, 100#400, [], 0⟩) :: start.accounts }
    let pay := fun k : Key => (⟨3#400, [], .builtin (),
      [⟨pool, 1#400, [⟨native, -7#64⟩], (), 0⟩, ⟨k, 95#400, [⟨native, 7#64⟩], (), 0⟩], [], 0⟩ : Exec Unit)
    Example.cfg.names (pay thief).tx = some [Example.cell, pool] ∧
    balanced (flow (pay thief) []) = true ∧
    (clear Example.cfg Example.be s (pay thief)).bind (fun u => get thief u.accounts) =
      some (.vk ⟨keyUnrolled, some floor5, 95#400, [(native, 7)], 1⟩) ∧
    (exec Example.cfg Example.be s (pay Example.cell)).bind (fun u => get Example.cell u.accounts) =
      some (.vk ⟨keyUnrolled, some floor5, 95#400, [(native, 7)], 1⟩) ∧
    (pay thief).does Example.cfg = false ∧
    exec Example.cfg Example.be s (pay thief) = none := by kernel_decide

#assert_std_axioms every_ledger_runs child_goes_by_its_batches vault_moves no_more_out_than_in covered_stays no_ledger_below_has_more
  other_leg_named two_leg_credit total_split two_leg_checked landing_is_paid tooth_landing_not_redirected tooth_landing_exec_refuses_redirect ups_are_paid

end PanZk.Zkvm.SolanaSquared.Book
