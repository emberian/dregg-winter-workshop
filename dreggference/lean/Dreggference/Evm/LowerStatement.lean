-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.LowerPath

/-!
# What an accepted path circuit says about the EVM run

`path_statement`: if a witness satisfies the circuit `lowerPath P` of a path of a lifted tree
with public words `pubIo`, then for every environment whose atoms are the published atom
words and whose storage holds the published read words at the published keys, the tree's run
from any frame state either halts exceptionally or ends as the path's leaf does (returns or
reverts, `Tree.leaf`) with the leaf's data, in a state whose storage is the entry storage with
the published write words written at the published write keys, in order. For a path that
reverts, that state is the frame's state at the `REVERT`, which settlement discards.

Public words are read four at a time, least significant limb first (`pubNat`).

## Execution and state access

A call's effect on the state root has two parts. *State access*: every account and storage
word the call reads is an opening of the pre-state trie (the account leaf for the code hash,
nonce, balance and storage root; each storage slot under that storage root), and the post-state
root is those tries with the written leaves replaced along the same paths. *Execution*: the
relation from the read words and the call to the written words, the returned data, the logs
and the gas used. `path_statement` is the execution part, with the state access at its
boundary: the read keys and words and the written keys and words are public, so the openings
are checked at exactly those keys. A read whose slot is known needs no execution once the view
is lifted (`Weth9.balanceOf_rel` says `balanceOf` returns the slot `keccak(owner ‖ 3)`); a
write, a condition, a key computed from storage, and the gas charged to the sender all need
the relation.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
set_option autoImplicit false

/-! ## The spec of a path -/

/-- The words of a byte string up to its first part that is not a whole word. -/
def Data.toList : Data → List Expr
  | .cons w ws => w :: ws.toList
  | _ => []

/-- How a branch-free path through state reads and calls ends: its leaf, past `eff`, `extcopy`
and `call` nodes (`Tree.leaf` stops at them). `SELFDESTRUCT` finishes the frame with no output,
as `STOP` does (`selfdestruct_ends`); what it does to the world (the balance it moves, the
deletion it schedules) is Jaune's own step in `Tree.run`. -/
def Tree.ends : Tree → Option (Ending × Data × Nat)
  | .charge _ k | .grow _ _ _ k | .growR _ _ _ _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .eff _ _ _ k | .extcopy _ _ _ k
  | .call _ _ _ _ _ _ k => k.ends
  | .ret d n => some (.ret, d, n)
  | .revert d n => some (.revert, d, n)
  | .stop | .selfdestruct _ _ => some (.ret, .nil, 0)
  | _ => none

/-- The storage writes of a path through state reads and calls, in order (`Tree.writes` stops at
them). -/
def Tree.allWrites : Tree → List (Expr × Expr)
  | .charge _ k | .grow _ _ _ k | .growR _ _ _ _ _ _ k | .sload _ k | .log _ _ k | .eff _ _ _ k | .extcopy _ _ _ k
  | .call _ _ _ _ _ _ k => k.allWrites
  | .sstore key v k => (key, v) :: k.allWrites
  | _ => []

/-- The recipient's storage keys a branch-free path touches: its `SLOAD` and `SSTORE` keys, in
path order. -/
def Tree.touched : Tree → List Expr
  | .charge _ k | .grow _ _ _ k | .growR _ _ _ _ _ _ k | .log _ _ k | .eff _ _ _ k | .extcopy _ _ _ k | .call _ _ _ _ _ _ k => k.touched
  | .sload key k => key :: k.touched
  | .sstore key _ k => key :: k.touched
  | _ => []

theorem Tree.mem_touched_of_write : ∀ {t : Tree} {k v : Expr}, (k, v) ∈ t.allWrites → k ∈ t.touched
  | .charge _ t, _, _, h | .grow _ _ _ t, _, _, h | .growR _ _ _ _ _ _ t, _, _, h | .log _ _ t, _, _, h | .eff _ _ _ t, _, _, h | .extcopy _ _ _ t, _, _, h
  | .call _ _ _ _ _ _ t, _, _, h => Tree.mem_touched_of_write (t := t) h
  | .sload _ t, _, _, h => List.mem_cons_of_mem _ (Tree.mem_touched_of_write (t := t) h)
  | .sstore key v' t, k, v, h => by
    simp only [Tree.allWrites, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (Tree.mem_touched_of_write h)
  | .ret _ _, _, _, h | .revert _ _, _, _, h | .stop, _, _, h | .branch _ _ _, _, _, h
  | .guard _ _ _, _, _, h | .invalid, _, _, h | .selfdestruct _ _, _, _, h => by cases h

/-- The store after writes, in order, over `h`. -/
def Store.ofWrites : Store → List (Expr × Expr) → Store
  | h, [] => h
  | h, (k, v) :: ws => Store.ofWrites (.write h k v) ws

theorem Store.ofWrites_eval (env : Env) : ∀ (ws : List (Expr × Expr)) (h : Store) (S : U256 → U256),
    h.eval env = S → (Store.ofWrites h ws).eval env = applyWrites env ws S
  | [], _, _, hS => hS
  | (k, v) :: ws, h, S, hS => by
    apply Store.ofWrites_eval env ws
    funext x
    simp only [Store.eval]
    rw [hS]

/-- The recipient's storage after a branch-free path's writes. -/
def Tree.finalStore (t : Tree) : Store := Store.ofWrites .init t.allWrites

theorem Tree.ends_of_leaf : ∀ {t : Tree} {x : Ending × Data × Nat}, t.leaf = some x →
    t.ends = some x ∧ t.allWrites = t.writes
  | .charge _ k, _, h | .grow _ _ _ k, _, h | .sload _ k, _, h | .log _ _ k, _, h => Tree.ends_of_leaf (t := k) h
  | .sstore key v k, _, h => by
    obtain ⟨h1, h2⟩ := Tree.ends_of_leaf (t := k) h
    exact ⟨h1, by simp only [Tree.allWrites, Tree.writes, h2]⟩
  | .ret _ _, _, h | .revert _ _, _, h | .stop, _, h => ⟨h, rfl⟩
  | .branch _ _ _, _, h | .guard _ _ _, _, h | .eff _ _ _ _, _, h | .extcopy _ _ _ _, _, h
  | .call _ _ _ _ _ _ _, _, h | .invalid, _, h | .selfdestruct _ _, _, h => by cases h

/-- The outputs of a branch-free path: each write's key and value, then the leaf's data words. -/
def outsOf (t : Tree) : List Expr :=
  (t.allWrites.flatMap fun (k, v) => [k, v]) ++ ((t.ends.map (·.2.1.toList)).getD [])

/-- The observations a tree's state-reading instructions and calls bind. -/
def Tree.bound : Tree → List Nat
  | .eff _ _ out k => out ++ k.bound
  | .call _ _ _ _ i _ k => i :: k.bound
  | .extcopy _ _ j k => j :: k.bound
  | .charge _ k | .grow _ _ _ k | .growR _ _ _ _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k
  | .guard _ _ k => k.bound
  | .branch _ nz z => nz.bound ++ z.bound
  | _ => []

/-- The definition a condition makes: `obs i = e` taken, for an observation `i` that no
instruction binds and no earlier guard defines (`dfd`). -/
def defOf? (bound dfd : List Nat) : Expr × Bool → Option (Nat × Expr)
  | (.op2 .eq (.obs i) e, true) => if i ∈ bound ∨ i ∈ dfd then none else some (i, e)
  | _ => none

/-- A path's conditions split into the observations its guards define and the conditions the
circuit checks, each in order. -/
def splitConds (bound : List Nat) : List Nat → List (Expr × Bool) →
    List (Nat × Expr) × List (Expr × Bool)
  | _, [] => ([], [])
  | dfd, c :: cs => match defOf? bound dfd c with
    | some (i, e) => let r := splitConds bound (i :: dfd) cs; ((i, e) :: r.1, r.2)
    | none => let r := splitConds bound dfd cs; (r.1, c :: r.2)

theorem defOf?_holds {bound dfd : List Nat} {c : Expr × Bool} {i : Nat} {e : Expr}
    (h : defOf? bound dfd c = some (i, e)) (env : Env) (he : env.obs i = e.eval env) :
    decide (c.1.eval env ≠ 0) = c.2 := by
  match c, h with
  | (.op2 .eq (.obs i') e', true), h =>
    simp only [defOf?] at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      show decide (U256.eqCheck (env.obs i') (e'.eval env) ≠ 0) = true
      rw [he]
      exact decide_eq_true (U256.eqCheck_ne_zero_iff.mpr rfl)

theorem splitConds_cover (bound : List Nat) (env : Env) : ∀ (dfd : List Nat) (cs : List (Expr × Bool)),
    CondsHold env (splitConds bound dfd cs).2 → DefsHold env (splitConds bound dfd cs).1 →
      CondsHold env cs
  | _, [], _, _ => fun _ h => by cases h
  | dfd, c :: cs, hc, hd => by
    unfold splitConds at hc hd
    cases hdef : defOf? bound dfd c with
    | none =>
      rw [hdef] at hc hd
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc _ List.mem_cons_self
      · exact splitConds_cover bound env dfd cs (fun y hy => hc y (List.mem_cons_of_mem _ hy)) hd x hx
    | some p =>
      obtain ⟨i, e⟩ := p
      rw [hdef] at hc hd
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact defOf?_holds hdef env (hd i e List.mem_cons_self)
      · exact splitConds_cover bound env (i :: dfd) cs hc
          (fun i' e' h => hd i' e' (List.mem_cons_of_mem _ h)) x hx

/-- The record keys of a path: every key it touches in path order, then any other key it reads
at entry. -/
def recordKeys (t : Tree) (planned : List Expr) : List Expr :=
  planned.foldl addP (t.touched.foldl addP [])

/-- The circuit spec of a path with conditions `cs` and branch-free tree `t`: the observations
its guards define, the conditions it checks, its outputs, its records (`recordKeys`, each with
the word after the path's writes), and the atoms and entry reads of all of them, each distinct
node planned once. -/
def specOf (cs : List (Expr × Bool)) (t : Tree) (bs : List Expr := []) (rec : Bool := false)
    (ostg : List (Option Nat) := []) (bstg : List Nat := []) (shape : MemShape := []) : PathSpec :=
  let outs := outsOf t
  let sp := splitConds t.bound [] cs
  let dfd := sp.1.map Prod.fst
  let roots := sp.1.map Prod.snd ++ sp.2.map Prod.fst ++ bs ++ outs ++ t.touched
  let pl := (roots.foldl (fun st e => e.planS shape dfd rec st) (({} : Plan), ([] : List Expr))).1
  let keys := recordKeys t pl.loads
  { plan := { pl with loads := keys },
    defs := sp.1, conds := sp.2, outs := outs, fins := keys.map fun k => .load t.finalStore k,
    bases := bs, ostg := ostg, bstg := bstg, shape := shape }

theorem mem_addP {l : List Expr} {x : Expr} (y : Expr) (h : x ∈ l) : x ∈ addP l y := by
  unfold addP; split
  · exact h
  · exact List.mem_append_left _ h

theorem mem_addP_self (l : List Expr) (y : Expr) : y ∈ addP l y := by
  unfold addP; split
  · next h =>
    obtain ⟨z, hz, he⟩ := List.any_eq_true.mp h
    rw [Expr.beqP_eq, decide_eq_true_eq] at he
    exact he ▸ hz
  · exact List.mem_append_right _ List.mem_cons_self

theorem mem_foldl_addP : ∀ (ys : List Expr) {l : List Expr} {x : Expr},
    (x ∈ l ∨ x ∈ ys) → x ∈ ys.foldl addP l
  | [], _, _, h => h.elim id (fun h => by cases h)
  | y :: ys, l, x, h => by
    rw [List.foldl_cons]
    apply mem_foldl_addP ys
    rcases h with h | h
    · exact Or.inl (mem_addP y h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (mem_addP_self l _)
      · exact Or.inr h

/-- Every key the path touches is a record key. -/
theorem touched_mem_recordKeys (t : Tree) (planned : List Expr) {k : Expr} (h : k ∈ t.touched) :
    k ∈ recordKeys t planned :=
  mem_foldl_addP planned (Or.inl (mem_foldl_addP t.touched (Or.inr h)))

/-- What the checked conditions and the definitions give: every condition of the path. -/
def CondsCover (P : PathSpec) (cs : List (Expr × Bool)) : Prop :=
  ∀ env, CondsHold env P.conds → DefsHold env P.defs → CondsHold env cs

theorem CondsCover.of_eq {P : PathSpec} {cs : List (Expr × Bool)} (h : P.conds = cs) :
    CondsCover P cs := fun _ hc _ => h ▸ hc

theorem specOf_cover (cs : List (Expr × Bool)) (t : Tree) (bs : List Expr := []) (rec : Bool := false)
    (ostg : List (Option Nat) := []) (bstg : List Nat := []) (shape : MemShape := []) :
    CondsCover (specOf cs t bs rec ostg bstg shape) cs :=
  fun env hc hd => splitConds_cover t.bound env [] cs hc hd

/-- The path of `t` along the branch directions `ds`. -/
def pathOf (t : Tree) (ds : List Bool) : List (Expr × Bool) × Tree := (t.walk ds).getD ([], .invalid)

def specAt (t : Tree) (ds : List Bool) : PathSpec := specOf (pathOf t ds).1 (pathOf t ds).2

theorem walk_pathOf {t : Tree} {ds : List Bool} (h : (t.walk ds).isSome = true) :
    t.walk ds = some (pathOf t ds) := by
  unfold pathOf
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  rw [hp]; rfl

theorem mkIns_get {pub : List WWord} : ∀ {i : Nat} {es : List Expr} {e : Expr} {c : List SlabLin},
    (e, c) ∈ mkIns pub i es → ∃ j, es[j]? = some e ∧ c = chunk pub (i + j)
  | _, [], _, _, h => by cases h
  | i, x :: es, e, c, h => by
    simp only [mkIns, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨0, rfl, by simp⟩
    · obtain ⟨j, hj, hc⟩ := mkIns_get h
      exact ⟨j + 1, hj, by rw [hc]; congr 1; omega⟩

theorem mkIns_of_get {pub : List WWord} : ∀ {i : Nat} {es : List Expr} {j : Nat} {e : Expr},
    es[j]? = some e → (e, chunk pub (i + j)) ∈ mkIns pub i es
  | _, [], _, _, h => by cases h
  | i, x :: es, 0, e, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [mkIns]
  | i, x :: es, j + 1, e, h => by
    simp only [List.getElem?_cons_succ] at h
    have := mkIns_of_get (pub := pub) (i := i + 1) h
    simp only [mkIns, List.mem_cons]
    right
    rw [show i + (j + 1) = i + 1 + j by omega]
    exact this

theorem mkLoads_get {pub : List WWord} : ∀ {ks vs : Nat} {ls : List Expr} {k : Expr}
    {kc vc : List SlabLin}, (k, kc, vc) ∈ mkLoads pub ks vs ls →
      ∃ j, ls[j]? = some k ∧ kc = chunk pub (ks + j) ∧ vc = chunk pub (vs + j)
  | _, _, [], _, _, _, h => by cases h
  | ks, vs, x :: ls, k, kc, vc, h => by
    simp only [mkLoads, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨0, rfl, by simp, by simp⟩
    · obtain ⟨j, hj, hk, hv⟩ := mkLoads_get h
      exact ⟨j + 1, hj, by rw [hk]; congr 1; omega, by rw [hv]; congr 1; omega⟩

theorem mkLoads_of_get {pub : List WWord} : ∀ {ks vs : Nat} {ls : List Expr} {j : Nat} {k : Expr},
    ls[j]? = some k → (k, chunk pub (ks + j), chunk pub (vs + j)) ∈ mkLoads pub ks vs ls
  | _, _, [], _, _, h => by cases h
  | ks, vs, x :: ls, 0, k, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [mkLoads]
  | ks, vs, x :: ls, j + 1, k, h => by
    simp only [List.getElem?_cons_succ] at h
    have := mkLoads_of_get (pub := pub) (ks := ks + 1) (vs := vs + 1) h
    simp only [mkLoads, List.mem_cons]
    right
    rw [show ks + (j + 1) = ks + 1 + j by omega, show vs + (j + 1) = vs + 1 + j by omega]
    exact this

/-- Writes given by published words: pairs of (key, value) at consecutive public words. -/
def pubWrites (vs : List (BitVec 64)) (off : Nat) : Nat → List (U256 × U256)
  | 0 => []
  | n + 1 => (Nat.toU256 (pubNat vs off), Nat.toU256 (pubNat vs (off + 1))) :: pubWrites vs (off + 2) n

def applyPairs : List (U256 × U256) → (U256 → U256) → (U256 → U256)
  | [], s => s
  | (k, v) :: ps, s => applyPairs ps (fun x => if x = k then v else s x)

theorem applyWrites_pub (env : Env) (vs : List (BitVec 64)) :
    ∀ (ws : List (Expr × Expr)) (off : Nat) (S : U256 → U256),
      (∀ j, j < 2 * ws.length →
        ∀ e, (ws.flatMap fun (k, v) => [k, v])[j]? = some e → pubNat vs (off + j) = (e.eval env).toNat) →
      applyWrites env ws S = applyPairs (pubWrites vs off ws.length) S
  | [], _, _, _ => rfl
  | (k, v) :: ws, off, S, h => by
    have hk := h 0 (by simp) k rfl
    have hv := h 1 (by simp; omega) v rfl
    simp only [applyWrites, List.length_cons, pubWrites, applyPairs]
    rw [← toU256_toNat (k.eval env), ← toU256_toNat (v.eval env), ← hk, ← hv]
    apply applyWrites_pub env vs ws (off + 2)
    intro j hj e he
    have := h (j + 2) (by simp; omega) e (by simpa using he)
    rw [show off + 2 + j = off + (j + 2) by omega]
    exact this

theorem flatMap_pair_length : ∀ ws : List (Expr × Expr),
    (ws.flatMap fun (k, v) => [k, v]).length = 2 * ws.length
  | [] => rfl
  | (k, v) :: ws => by
    simp only [List.flatMap_cons, List.length_append, flatMap_pair_length ws, List.length_cons,
      List.length_nil]
    omega

/-- Each published call data record word (`ncb + nc + j`) is the call's 32 bytes from the
published base (`ncb + j`) plus the record's offset. What the receiver checks of the words against
the frame's call data, as it checks storage reads against the pre-state. -/
def CdsHold (P : PathSpec) (vs : List (BitVec 64)) (env : Env) : Prop :=
  ∀ j b o, P.plan.cds[j]? = some (b, o) →
    (Bytes.toU256 (env.ctx.calldata.sliceD (pubNat vs (P.ncb + j) + o) 32 0)).toNat =
      pubNat vs (P.ncb + P.nc + j)

/-- A plan without call data records asks nothing of the call data. -/
theorem CdsHold.of_nil {P : PathSpec} (h : P.plan.cds = []) (vs : List (BitVec 64)) (env : Env) :
    CdsHold P vs env := fun j b o hj => by rw [h] at hj; cases hj

/-- Each published memory word (`nmb + nm + j`) whose published address (`nmb + j`) is a multiple
of 32 is the 32 bytes of the record's memory (a segment's entry memory, `Env.mem`, or that memory
after some of the segment's writes) from that address: the circuit reads its records only at such
addresses. What the receiver checks of the words against the frame's memory: the read/write table
over the frame's memory records (`FrameMem.frame_reads`). -/
def MemsHold (P : PathSpec) (vs : List (BitVec 64)) (env : Env) : Prop :=
  ∀ j h be d, P.plan.mems[j]? = some (h, be, d) → pubNat vs (P.nmb + j) % 32 = 0 →
    (memWord env h (pubNat vs (P.nmb + j))).toNat = pubNat vs (P.nmb + P.nm + j)

/-- `MemsHold` for the records of memories at most `T` writes over their root. -/
def MemsHoldTo (P : PathSpec) (vs : List (BitVec 64)) (env : Env) (T : Nat) : Prop :=
  ∀ j h be d, P.plan.mems[j]? = some (h, be, d) → h.depth ≤ T → pubNat vs (P.nmb + j) % 32 = 0 →
    (memWord env h (pubNat vs (P.nmb + j))).toNat = pubNat vs (P.nmb + P.nm + j)

/-- Each published range request answer (`nrb + 2 nr + j`) is Keccak-256 of its memory's bytes (a
segment's entry memory, or that memory after some of the segment's writes) over the published
offset (`nrb + j`) and length (`nrb + nr + j`). What the receiver checks outside the circuit: the
frame's read/write table shows the range's aligned words at the request's time, and a Keccak
sponge over those bytes gives the answer. -/
def ReqsHold (P : PathSpec) (vs : List (BitVec 64)) (env : Env) : Prop :=
  ∀ j h x l, P.plan.reqs[j]? = some (h, x, l) →
    (Bytes.keccak (memBytes env h (pubNat vs (P.nrb + j)) (pubNat vs (P.nrb + P.nr + j)))).toNat =
      pubNat vs (P.nrb + 2 * P.nr + j)

/-- `ReqsHold` for the requests of memories at most `T` writes over their root. -/
def ReqsHoldTo (P : PathSpec) (vs : List (BitVec 64)) (env : Env) (T : Nat) : Prop :=
  ∀ j h x l, P.plan.reqs[j]? = some (h, x, l) → h.depth ≤ T →
    (Bytes.keccak (memBytes env h (pubNat vs (P.nrb + j)) (pubNat vs (P.nrb + P.nr + j)))).toNat =
      pubNat vs (P.nrb + 2 * P.nr + j)

/-- A plan without range requests asks nothing of them. -/
theorem ReqsHold.of_nil {P : PathSpec} (h : P.plan.reqs = []) (vs : List (BitVec 64)) (env : Env) :
    ReqsHold P vs env := fun j hm x l hj => by rw [h] at hj; cases hj

/-- A plan without memory records asks nothing of the memory. -/
theorem MemsHold.of_nil {P : PathSpec} (h : P.plan.mems = []) (vs : List (BitVec 64)) (env : Env) :
    MemsHold P vs env := fun j b be d hj => by rw [h] at hj; cases hj

/-- Each atom occupies exactly four limbs of the public prefix. Shared
by the full path and the prefix that has checked only some memory records. -/
theorem inputs_of_atoms (P : PathSpec) {w : Nat → BitVec 64} (pub : List WWord)
    (hlen : pub.length = P.size) (env : Env)
    (hatoms : ∀ j e, P.plan.base[j]? = some e → pubNat (pub.map (·.val w)) j = (e.eval env).toNat) :
    InputsHold w env (mkIns pub 0 P.plan.base) := by
  have hsize : P.size =
      4 * (P.plan.base.length + 2 * P.plan.loads.length + P.outs.length + P.fins.length +
        2 * P.plan.cds.length + 2 * P.plan.mems.length + 3 * P.plan.reqs.length) := rfl
  have hch : ∀ i, linsVal w (chunk pub i) = pubNat (pub.map (·.val w)) i := linsVal_chunk w pub
  intro e' c hm
  obtain ⟨j, hj, rfl⟩ := mkIns_get hm
  have hjl : j < P.plan.base.length := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨chunk_length _ _ (by rw [hlen, hsize]; omega), ?_⟩
  rw [hch, Nat.zero_add]
  exact hatoms j e' hj

/-- Decode the receiver's indexed comparisons into the lowering's input
relation. Keys, values and offsets are read at the compiler's chunk indices. -/
theorem pathHyp_of_words (P : PathSpec) {w : Nat → BitVec 64} (pub : List WWord)
    (hlen : pub.length = P.size) (env : Env)
    (hdefs : DefsHold env P.defs)
    (hatoms : ∀ j e, P.plan.base[j]? = some e → pubNat (pub.map (·.val w)) j = (e.eval env).toNat)
    (hreads : ∀ j, j < P.nl → (env.store (Nat.toU256 (pubNat (pub.map (·.val w)) (P.nb + j)))).toNat =
      pubNat (pub.map (·.val w)) (P.nb + P.nl + j))
    (hcds : CdsHold P (pub.map (·.val w)) env) (hmems : MemsHold P (pub.map (·.val w)) env)
    (hreqs : ReqsHold P (pub.map (·.val w)) env) :
    PathHyp w env P pub := by
  have hch : ∀ i, linsVal w (chunk pub i) = pubNat (pub.map (·.val w)) i := linsVal_chunk w pub
  refine ⟨inputs_of_atoms P pub hlen env hatoms, fun k kc vc hm => ?_, hdefs, fun b o kc vc hm => ?_, fun x kc vc hm => ?_,
    fun x oc lc ac hm => ?_⟩
  · obtain ⟨j, hj, rfl, rfl⟩ := mkLoads_get hm
    have hjl : j < P.plan.loads.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [hch, hch]
    exact hreads j hjl
  · obtain ⟨j, hj, rfl, rfl⟩ := mem_mkCds hm
    rw [hch, hch]
    exact hcds j b o hj
  · obtain ⟨j, hj, rfl, rfl⟩ := mem_mkMems hm
    obtain ⟨b, be, d⟩ := x
    rw [hch, hch]
    exact fun ha => (hmems j b be d hj ha).symm
  · obtain ⟨j, hj, rfl, rfl, rfl⟩ := mem_mkReqs hm
    obtain ⟨h, x, l⟩ := x
    rw [hch, hch, hch]
    exact (hreqs j h x l hj).symm

/-- From a path circuit's conclusion on words `pub`: for an environment whose atoms and entry
storage are those words, the tree runs as its path does, and the path's conclusion holds (its
published keys are the keys read, its published outputs the writes and returned words). -/
theorem path_run_concl {t : Tree} {ds : List Bool} {cs : List (Expr × Bool)} {t' : Tree}
    (hw : t.walk ds = some (cs, t')) (P : PathSpec) (hcs : CondsCover P cs)
    {w : Nat → BitVec 64} (pub : List WWord) (hlen : pub.length = P.size)
    (hP : ∀ env, PathHyp w env P pub → PathConcl w env P pub) (env : Env)
    (hdefs : DefsHold env P.defs)
    (hatoms : ∀ j e, P.plan.base[j]? = some e → pubNat (pub.map (·.val w)) j = (e.eval env).toNat)
    (hreads : ∀ j, j < P.nl → (env.store (Nat.toU256 (pubNat (pub.map (·.val w)) (P.nb + j)))).toNat =
      pubNat (pub.map (·.val w)) (P.nb + P.nl + j))
    (hcds : CdsHold P (pub.map (·.val w)) env) (hmems : MemsHold P (pub.map (·.val w)) env)
    (hreqs : ReqsHold P (pub.map (·.val w)) env) :
    (∀ e0, t.run env e0 = t'.run env e0) ∧ PathConcl w env P pub := by
  have hyp := pathHyp_of_words P pub hlen env hdefs hatoms hreads hcds hmems hreqs
  have hc := hP env hyp
  have hrun : ∀ e0, t.run env e0 = t'.run env e0 :=
    walk_run env t ds cs t' hw (hcs env hc.conds hdefs)
  exact ⟨hrun, hc⟩

/-- **The staged checks of a path circuit.** As `path_run_concl`, from the published words with the
memory records and range requests only of memories at most `T` writes over their root
(`MemsHoldTo`, `ReqsHoldTo`): every base and
output of stage at most `T` is right. -/
theorem path_staged (P : PathSpec) {w : Nat → BitVec 64} (pub : List WWord) (hlen : pub.length = P.size)
    (hP : ∀ env T, PathHypTo w env P pub T → StagedConcl w env P pub T) (env : Env) (T : Nat)
    (hdefs : DefsHold env P.defs)
    (hatoms : ∀ j e, P.plan.base[j]? = some e → pubNat (pub.map (·.val w)) j = (e.eval env).toNat)
    (hreads : ∀ j, j < P.nl → (env.store (Nat.toU256 (pubNat (pub.map (·.val w)) (P.nb + j)))).toNat =
      pubNat (pub.map (·.val w)) (P.nb + P.nl + j))
    (hcds : CdsHold P (pub.map (·.val w)) env) (hmems : MemsHoldTo P (pub.map (·.val w)) env T)
    (hreqs : ReqsHoldTo P (pub.map (·.val w)) env T) :
    StagedConcl w env P pub T := by
  have hch : ∀ i, linsVal w (chunk pub i) = pubNat (pub.map (·.val w)) i := linsVal_chunk w pub
  refine hP env T ⟨inputs_of_atoms P pub hlen env hatoms, fun k kc vc hm => ?_, hdefs, fun b o kc vc hm => ?_, fun x kc vc hm hd => ?_,
    fun x oc lc ac hm hd => ?_⟩
  · obtain ⟨j, hj, rfl, rfl⟩ := mkLoads_get hm
    have hjl : j < P.plan.loads.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [hch, hch]
    exact hreads j hjl
  · obtain ⟨j, hj, rfl, rfl⟩ := mem_mkCds hm
    rw [hch, hch]
    exact hcds j b o hj
  · obtain ⟨j, hj, rfl, rfl⟩ := mem_mkMems hm
    obtain ⟨b, be, d⟩ := x
    rw [hch, hch]
    exact fun ha => (hmems j b be d hj hd ha).symm
  · obtain ⟨j, hj, rfl, rfl, rfl⟩ := mem_mkReqs hm
    obtain ⟨h, x, l⟩ := x
    rw [hch, hch, hch]
    exact (hreqs j h x l hj hd).symm

/-- **What a path circuit's conclusion says about the run.** The words `pub` of a path circuit
(`lowerPath`, or the same body inside a larger circuit), with values `vs`: if for every
environment agreeing with them the path's conclusion holds (`hP`, which `lowerPath_body_sound`
gives), then for an environment whose atoms and entry storage are those words, the tree's run
halts exceptionally or ends as the path's leaf with the words' writes. `hw`, `hcs`, `houts` and
`hleaf` are facts about the lifted tree, which an instance proves by kernel evaluation;
`hdefs` holds for the environment of a run (see `path_statement`); `hatoms` and `hreads` relate
the words to the call and to the entry storage. -/
theorem path_statement_of {t : Tree} {ds : List Bool} {cs : List (Expr × Bool)} {t' : Tree}
    (hw : t.walk ds = some (cs, t')) (P : PathSpec) (hcs : CondsCover P cs)
    (rd : List Expr) (houts : P.outs = (t'.writes.flatMap fun (k, v) => [k, v]) ++ rd)
    {o : Ending} {d : Data} {n : Nat} (hleaf : t'.leaf = some (o, d, n))
    {w : Nat → BitVec 64} (pub : List WWord) (hlen : pub.length = P.size)
    (hP : ∀ env, PathHyp w env P pub → PathConcl w env P pub) (env : Env)
    (hdefs : DefsHold env P.defs)
    (hatoms : ∀ j e, P.plan.base[j]? = some e → pubNat (pub.map (·.val w)) j = (e.eval env).toNat)
    (hreads : ∀ j, j < P.nl → (env.store (Nat.toU256 (pubNat (pub.map (·.val w)) (P.nb + j)))).toNat =
      pubNat (pub.map (·.val w)) (P.nb + P.nl + j))
    (hcds : CdsHold P (pub.map (·.val w)) env) (hmems : MemsHold P (pub.map (·.val w)) env)
    (hreqs : ReqsHold P (pub.map (·.val w)) env)
    (e : Frame.State) (hst : storeOf env.ctx e = env.store) :
    (∃ v, t.run env e = .halted v) ∨ ∃ e', t.run env e = o.res ((d.bytes env).take n) e' ∧
      storeOf env.ctx e' = applyPairs (pubWrites (pub.map (·.val w)) (P.nb + 2 * P.nl) t'.writes.length)
        env.store := by
  obtain ⟨hrun, hc⟩ := path_run_concl hw P hcs pub hlen hP env hdefs hatoms hreads hcds hmems hreqs
  have hch : ∀ i, linsVal w (chunk pub i) = pubNat (pub.map (·.val w)) i := linsVal_chunk w pub
  rw [hrun]
  rcases run_linear env t' hleaf e with h | ⟨e', h, hs⟩
  · exact Or.inl h
  · right
    refine ⟨e', h, ?_⟩
    rw [hs, hst]
    apply applyWrites_pub
    intro j hj ex hex
    have hget : P.outs[j]? = some ex := by
      rw [houts, List.getElem?_append_left (by rw [flatMap_pair_length]; exact hj)]
      exact hex
    have hmem := mkIns_of_get (pub := pub) (i := P.nb + 2 * P.nl) hget
    rw [← hch]
    exact hc.outs ex _ hmem

/-- **An accepted path circuit pins the run.** `hw`, `houts` and `hleaf` are facts about the
lifted tree and the path's spec, which an instance proves by kernel evaluation (`Weth9Prove`) or
by running the lifter; `hcs` is `specOf_cover` for a spec `specOf` built; `hsat` is the proof's
verification; `hdefs` holds for the environment of a run, whose guard-defined observations are
the values the lifter's `trace` named (`trace` takes them so); `hatoms`, `hreads`, `hcds` and `hmems` are what
the verifier checks of the published words against the call and against the pre-state storage
openings. -/
theorem path_statement {t : Tree} {ds : List Bool} {cs : List (Expr × Bool)} {t' : Tree}
    (hw : t.walk ds = some (cs, t')) (P : PathSpec) (hcs : CondsCover P cs)
    (rd : List Expr) (houts : P.outs = (t'.writes.flatMap fun (k, v) => [k, v]) ++ rd)
    {o : Ending} {d : Data} {n : Nat} (hleaf : t'.leaf = some (o, d, n))
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (SlabM.build (lowerPath P)).Sat pubIo w) (env : Env) (hdefs : DefsHold env P.defs)
    (hatoms : ∀ j e, P.plan.base[j]? = some e → pubNat pubIo j = (e.eval env).toNat)
    (hreads : ∀ j, j < P.nl →
      (env.store (Nat.toU256 (pubNat pubIo (P.nb + j)))).toNat = pubNat pubIo (P.nb + P.nl + j))
    (hcds : CdsHold P pubIo env) (hmems : MemsHold P pubIo env) (hreqs : ReqsHold P pubIo env)
    (e : Frame.State) (hst : storeOf env.ctx e = env.store) :
    (∃ v, t.run env e = .halted v) ∨ ∃ e', t.run env e = o.res ((d.bytes env).take n) e' ∧
      storeOf env.ctx e' = applyPairs (pubWrites pubIo (P.nb + 2 * P.nl) t'.writes.length) env.store := by
  obtain ⟨hpub, hP⟩ := SlabM.run_sound (lowerPath_sound w P) hsat
  generalize ((lowerPath P).run SlabSt.empty).1 = pub at hpub hP
  have hvals : pubIo = pub.words.map (·.val w) := hpub
  subst hvals
  exact path_statement_of hw P hcs rd houts hleaf pub.words pub.len_eq hP env hdefs hatoms hreads hcds hmems
    hreqs e hst

theorem applyWrites_out (env : Env) : ∀ (ws : List (Expr × Expr)) (S : U256 → U256) (x : U256),
    (∀ k v, (k, v) ∈ ws → x ≠ k.eval env) → applyWrites env ws S x = S x
  | [], _, _, _ => rfl
  | (k, v) :: ws, S, x, h => by
    simp only [applyWrites]
    rw [applyWrites_out env ws _ x (fun k' v' hm => h k' v' (List.mem_cons_of_mem _ hm))]
    rw [if_neg (h k v List.mem_cons_self)]

/-- **An accepted path circuit's records are the run's storage access.** For the circuit of a
path's spec (`specOf`), with the hypotheses of `path_statement`: the tree's run halts
exceptionally, or ends as the path's leaf in a state whose storage holds, at each published
record key, the published record write (`nb + j` and `nf + j`), and the entry word at every key
that is no record key. With `hreads` (each record read, word `nb + nl + j`, is the entry word at
its key) this is one record (key, read, write) per touched key, the form of the block's
read/write table (`BlockTable.Rec`).

Who discharges what: as for `path_statement`; `hsat` is the proof's verification, `hatoms` and
`hreads` what the verifier checks of the words against the call and the pre-state openings. -/
theorem path_records {t : Tree} {ds : List Bool} {cs : List (Expr × Bool)} {t' : Tree}
    (hw : t.walk ds = some (cs, t')) {o : Ending} {d : Data} {n : Nat}
    (hleaf : t'.leaf = some (o, d, n)) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (SlabM.build (lowerPath (specOf cs t'))).Sat pubIo w) (env : Env)
    (hdefs : DefsHold env (specOf cs t').defs)
    (hatoms : ∀ j e, (specOf cs t').plan.base[j]? = some e → pubNat pubIo j = (e.eval env).toNat)
    (hreads : ∀ j, j < (specOf cs t').nl →
      (env.store (Nat.toU256 (pubNat pubIo ((specOf cs t').nb + j)))).toNat =
        pubNat pubIo ((specOf cs t').nb + (specOf cs t').nl + j))
    (hcds : CdsHold (specOf cs t') pubIo env) (hmems : MemsHold (specOf cs t') pubIo env)
    (hreqs : ReqsHold (specOf cs t') pubIo env) (e : Frame.State) (hst : storeOf env.ctx e = env.store) :
    (∃ v, t.run env e = .halted v) ∨ ∃ e', t.run env e = o.res ((d.bytes env).take n) e' ∧
      (∀ j, j < (specOf cs t').nl →
        storeOf env.ctx e' (Nat.toU256 (pubNat pubIo ((specOf cs t').nb + j))) =
          Nat.toU256 (pubNat pubIo ((specOf cs t').nf + j))) ∧
      (∀ x, (∀ j, j < (specOf cs t').nl → x ≠ Nat.toU256 (pubNat pubIo ((specOf cs t').nb + j))) →
        storeOf env.ctx e' x = env.store x) := by
  generalize hPdef : specOf cs t' = P at hsat hdefs hatoms hreads hcds hmems hreqs ⊢
  obtain ⟨pl, hloads⟩ : ∃ pl, P.plan.loads = recordKeys t' pl := ⟨_, by rw [← hPdef]; rfl⟩
  have hfins : P.fins = P.plan.loads.map fun k => .load t'.finalStore k := by rw [← hPdef]; rfl
  have hcs : CondsCover P cs := hPdef ▸ specOf_cover cs t'
  obtain ⟨hpub, hP⟩ := SlabM.run_sound (lowerPath_sound w P) hsat
  generalize ((lowerPath P).run SlabSt.empty).1 = pub at hpub hP
  have hvals : pubIo = pub.words.map (·.val w) := hpub
  subst hvals
  obtain ⟨hrun, hc⟩ := path_run_concl hw P hcs pub.words pub.len_eq hP env hdefs hatoms hreads hcds hmems hreqs
  have hch : ∀ i, linsVal w (chunk pub.words i) = pubNat (pub.words.map (·.val w)) i :=
    linsVal_chunk w pub.words
  have hkey : ∀ j k, P.plan.loads[j]? = some k →
      pubNat (pub.words.map (·.val w)) (P.nb + j) = (k.eval env).toNat := fun j k hj => by
    rw [← hch]
    exact hc.keys k _ _ (mkLoads_of_get (vs := P.nb + P.nl) hj)
  rw [hrun]
  rcases run_linear env t' hleaf e with h | ⟨e', h, hs⟩
  · exact Or.inl h
  · right
    obtain ⟨_, hwa⟩ := Tree.ends_of_leaf hleaf
    have hfin : storeOf env.ctx e' = t'.finalStore.eval env := by
      rw [hs, hst, Tree.finalStore, hwa]
      exact (Store.ofWrites_eval env _ .init _ rfl).symm
    refine ⟨e', h, fun j hj => ?_, fun x hx => ?_⟩
    · have hjl : j < P.plan.loads.length := hj
      have hget : P.plan.loads[j]? = some P.plan.loads[j] := List.getElem?_eq_getElem hjl
      have hfget : P.fins[j]? = some (.load t'.finalStore P.plan.loads[j]) := by
        rw [hfins, List.getElem?_map, hget]; rfl
      have hf := hc.fins _ _ (mkIns_of_get (pub := pub.words) (i := P.nf) hfget)
      rw [hch] at hf
      rw [hkey j _ hget, hf, toU256_toNat, toU256_toNat, hfin]
      rfl
    · rw [hfin, Tree.finalStore, Store.ofWrites_eval env _ .init _ rfl]
      apply applyWrites_out
      intro k v hkv
      have hk : k ∈ P.plan.loads := by
        rw [hloads]; exact touched_mem_recordKeys t' _ (Tree.mem_touched_of_write hkv)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hk
      have hjl : j < P.nl := (List.getElem?_eq_some_iff.mp hj).1
      have := hx j hjl
      rwa [hkey j k hj, toU256_toNat] at this

/-! ## Paths through state reads and calls -/

/-- A run that the tree does not describe, that faults or halts exceptionally, or that ends as
`o` with output `out`. -/
def Res.EndsAs (o : Ending) (out : Bytes) (r : Res) : Prop :=
  r = .off ∨ r = .fault ∨ (∃ v, r = .halted v) ∨ ∃ e', r = o.res out e'

theorem resumeCaller_error {rules : ForkRules} {child : Frame} {p : Pending}
    {res : Except Fault Frame.Result} {out : Except Fault Frame.Exit}
    (h : resumeCaller rules child p res = .error out) :
    Res.of out = .fault ∨ ∃ v, Res.of out = .halted v := by
  unfold resumeCaller at h
  split at h
  · cases h; exact Or.inl rfl
  · split at h
    · cases h; exact Or.inl rfl
    · cases h; exact Or.inr ⟨_, rfl⟩
    · cases h

theorem catchHalt_ends {m : Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit)}
    (h : ∀ r, m = .ok r → ∀ x, r = .ok x → ∃ s', x = .finished [] s') :
    (Res.of (Frame.Exit.catchHalt m)).EndsAs .ret [] := by
  match m, h with
  | .error (_, _), _ => exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  | .ok (.error _), _ => exact Or.inr (Or.inl rfl)
  | .ok (.ok x), h =>
    obtain ⟨s', rfl⟩ := h _ rfl x rfl
    exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))

/-- **`SELFDESTRUCT` finishes the frame with no output**, or faults or halts exceptionally, at
every fork and from every state: Jaune's step returns no other exit. -/
theorem selfdestruct_ends (ctx : CallContext) (s : Frame.State) :
    (Res.of (HaltOp.step ctx s .selfdestruct)).EndsAs .ret [] := by
  simp only [HaltOp.step]
  split
  all_goals
    apply catchHalt_ends
    intro r hr x hx
    simp only [bind, Except.bind, pure, Except.pure] at hr
    repeat' (first | split at hr | (cases hr))
    all_goals (cases hx <;> exact ⟨_, rfl⟩)

/-- **A path through state reads and calls ends as its leaf.** A branch-free tree that ends
(`Tree.ends`) runs to an outcome its tree does not describe, a fault, an exceptional halt, or
its leaf's ending with the leaf's data. -/
theorem run_ends (env : Env) : ∀ (t : Tree) {o : Ending} {d : Data} {n : Nat},
    t.ends = some (o, d, n) → ∀ e, (t.run env e).EndsAs o ((d.bytes env).take n) := by
  intro t
  induction t with
  | charge m k ih =>
    intro o d n hl e
    simp only [Tree.run]
    split
    · exact ih hl _
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  | grow m sz rs k ih =>
    intro o d n hl e
    simp only [Tree.run]
    split
    · exact ih hl _
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  | sload key k ih =>
    intro o d n hl e
    simp only [Tree.run]
    split
    · exact ih hl _
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  | sstore key v k ih =>
    intro o d n hl e
    simp only [Tree.run]
    split
    · exact ih hl _
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  | log ts dd k ih =>
    intro o d n hl e
    simp only [Tree.run]
    split
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · exact ih hl _
  | eff op args out k ih =>
    intro o d n hl e
    simp only [Tree.run]
    split
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · split
      · exact ih hl _
      · exact Or.inl rfl
  | extcopy args msize j k ih =>
    intro o d n hl e
    simp only [Tree.run]
    split
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · split
      · exact ih hl _
      · exact Or.inl rfl
  | call op args msize input i nn k ih =>
    intro o d n hl e
    simp only [Tree.run]
    split
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · split
      · exact ih hl _
      · exact Or.inl rfl
    · split
      · next out hres =>
        rcases resumeCaller_error hres with h | ⟨v, h⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨v, h⟩))
      · split
        · exact ih hl _
        · exact Or.inl rfl
  | ret dd nn =>
    intro o d n hl e
    simp only [Tree.ends, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    exact Or.inr (Or.inr (Or.inr ⟨e, rfl⟩))
  | revert dd nn =>
    intro o d n hl e
    simp only [Tree.ends, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    exact Or.inr (Or.inr (Or.inr ⟨e, rfl⟩))
  | stop =>
    intro o d n hl e
    simp only [Tree.ends, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    exact Or.inr (Or.inr (Or.inr ⟨e, rfl⟩))
  | selfdestruct donee msize =>
    intro o d n hl e
    simp only [Tree.ends, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    exact selfdestruct_ends _ _
  | branch _ _ _ _ _ => intro o d n hl; cases hl
  | guard _ _ _ _ => intro o d n hl; cases hl
  | invalid => intro o d n hl; cases hl
  | growR m ww bb len sz rs k ih =>
    intro o d n hl e
    simp only [Tree.run]
    split
    · exact ih hl _
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  | logR _ _ _ _ _ _ => intro o d n hl; cases hl
  | callR _ _ _ _ _ _ _ => intro o d n hl; cases hl
  | retR _ _ _ => intro o d n hl; cases hl
  | revertR _ _ _ => intro o d n hl; cases hl

/-- **The circuit of a path through state reads and calls, against Jaune's run.** For a tree
`trace` lifted from a frame's first instruction, the path of it along `ds` and the circuit of
that path: if a witness satisfies the circuit with public words `pubIo`, then for every
environment of the call whose atoms are the published atom words, whose storage at entry holds
the published words at the published keys and whose guard-defined observations are their
definitions' values, the published outputs are the path's writes and returned words
(`PathConcl`), and either the tree does not describe the frame's run in that environment (an
observation is not what the run's instruction returned: the environment is not the run's) or
Jaune's `Frame.run` of the frame faults, halts exceptionally, or ends as the path's leaf with the
leaf's data.

Who discharges what: `h`, `hw`, `hend`, `hcs` (`specOf_cover`) are facts of the lifted tree,
checked when the tree is built (`emit-evm-path`); `hc` and `hcfg` that the getter reads the
frame's code and the configuration's features hold (`Code.getOp_eq`, `Code.jumpable`); `hs`,
`hm`, `hst` that the frame is at its first instruction with its storage; `hsat` is the proof's
verification; `hdefs`, `hatoms`, `hreads` and `hcds` relate the environment to the published words: the
verifier checks the atoms against the call and the state access (the observed words against
the state, the read words against the pre-state trie, the call data records against the call), and the environment of the run takes the
guard-defined observations as the run's own words. -/
theorem trace_path_statement {cfg : Cfg} {getOp : Nat → Option Jaune.Op} {jumpOk : Nat → Bool}
    {ev : Steps} {fuel : Nat} {t : Tree} (h : trace cfg getOp jumpOk ev fuel .entry = .ok t)
    (env : Env) (hc : Reads env.ctx.code getOp jumpOk) (hcfg : cfg.Holds env.ctx)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hst : env.store = storeOf env.ctx s)
    {ds : List Bool} {cs : List (Expr × Bool)} {t' : Tree} (hw : t.walk ds = some (cs, t'))
    (P : PathSpec) (hcs : CondsCover P cs) {o : Ending} {d : Data} {n : Nat}
    (hend : t'.ends = some (o, d, n))
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (SlabM.build (lowerPath P)).Sat pubIo w) (hdefs : DefsHold env P.defs)
    (hatoms : ∀ j e, P.plan.base[j]? = some e → pubNat pubIo j = (e.eval env).toNat)
    (hreads : ∀ j, j < P.nl →
      (env.store (Nat.toU256 (pubNat pubIo (P.nb + j)))).toNat = pubNat pubIo (P.nb + P.nl + j))
    (hcds : CdsHold P pubIo env) (hmems : MemsHold P pubIo env) (hreqs : ReqsHold P pubIo env) :
    (∀ e c, (e, c) ∈ mkIns (((lowerPath P).run SlabSt.empty).1.words) (P.nb + 2 * P.nl) P.outs →
      linsVal w c = (e.eval env).toNat) ∧
    (t.run env (strip s) = .off ∨
      (Res.of (Frame.run ⟨0, env.ctx, s⟩)).EndsAs o ((d.bytes env).take n)) := by
  obtain ⟨hpub, hP⟩ := SlabM.run_sound (lowerPath_sound w P) hsat
  generalize hpb : ((lowerPath P).run SlabSt.empty).1 = pub at hpub hP
  have hvals : pubIo = pub.words.map (·.val w) := hpub
  subst hvals
  obtain ⟨hrun, hconc⟩ := path_run_concl hw P hcs pub.words pub.len_eq hP env hdefs hatoms hreads hcds hmems hreqs
  refine ⟨hconc.outs, ?_⟩
  have hag := trace_cont (env := env) hcfg hc ev fuel .entry t h s (match_entry env s hs hm hst)
  rcases hag with hoff | heq
  · exact Or.inl hoff
  · right
    have h0 : (SymState.entry).pc = 0 := rfl
    rw [h0] at heq
    rw [heq, hrun]
    exact run_ends env t' hend _

#assert_std_axioms path_run_concl path_statement_of path_statement run_ends trace_path_statement
  selfdestruct_ends path_records

end Dreggference.Evm.Sym
