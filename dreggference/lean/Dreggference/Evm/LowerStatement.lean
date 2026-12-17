-- SPDX-License-Identifier: Apache-2.0 OR MIT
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

/-- The outputs of a branch-free path: each write's key and value, then the leaf's data words. -/
def outsOf (t : Tree) : List Expr :=
  (t.writes.flatMap fun (k, v) => [k, v]) ++ ((t.leaf.map (·.2.1.toList)).getD [])

/-- The circuit spec of a path with conditions `cs` and branch-free tree `t`. -/
def specOf (cs : List (Expr × Bool)) (t : Tree) : PathSpec :=
  let outs := outsOf t
  { plan := (cs.map Prod.fst ++ outs).foldl (fun p e => e.plan p) {}, conds := cs, outs := outs }

/-- The path of `t` along the branch directions `ds`. -/
def pathOf (t : Tree) (ds : List Bool) : List (Expr × Bool) × Tree := (t.walk ds).getD ([], .invalid)

def specAt (t : Tree) (ds : List Bool) : PathSpec := specOf (pathOf t ds).1 (pathOf t ds).2

theorem walk_pathOf {t : Tree} {ds : List Bool} (h : (t.walk ds).isSome = true) :
    t.walk ds = some (pathOf t ds) := by
  unfold pathOf
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  rw [hp]; rfl

deriving instance DecidableEq for Plan
deriving instance DecidableEq for PathSpec

/-- Little-endian limbs as a natural. -/
def natLE : List (BitVec 64) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * natLE xs

/-- Public 256-bit word `i`. -/
def pubNat (vs : List (BitVec 64)) (i : Nat) : Nat := natLE ((vs.drop (4 * i)).take 4)

theorem linsVal_eq_natLE (w : Nat → BitVec 64) : ∀ ls : List SlabLin,
    linsVal w ls = natLE (ls.map (·.eval w))
  | [] => rfl
  | l :: ls => by simp only [linsVal, List.map_cons, natLE, linsVal_eq_natLE w ls]

theorem linsVal_chunk (w : Nat → BitVec 64) (pub : List WWord) (i : Nat) :
    linsVal w (chunk pub i) = pubNat (pub.map (·.val w)) i := by
  rw [linsVal_eq_natLE]
  unfold chunk pubNat
  simp only [List.map_map, List.map_take, List.map_drop]
  congr 3
  apply List.map_congr_left
  intro x _
  exact WWord.eval_lin x w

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

theorem natLE_lt : ∀ xs : List (BitVec 64), natLE xs < 2 ^ (64 * xs.length)
  | [] => by simp [natLE]
  | x :: xs => by
    have ih := natLE_lt xs
    have hx : x.toNat < 18446744073709551616 := x.isLt
    show x.toNat + 2 ^ 64 * natLE xs < 2 ^ (64 * (xs.length + 1))
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    generalize 2 ^ (64 * xs.length) = A at ih ⊢
    rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl]
    omega

/-- A public 256-bit word is below `2 ^ 256`. -/
theorem pubNat_lt (vs : List (BitVec 64)) (i : Nat) : pubNat vs i < 2 ^ 256 := by
  unfold pubNat
  have h := natLE_lt ((vs.drop (4 * i)).take 4)
  have hl : 64 * ((vs.drop (4 * i)).take 4).length ≤ 256 := by simp; omega
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hl)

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

/-- From a path circuit's conclusion on words `pub`: for an environment whose atoms and entry
storage are those words, the tree runs as its path does, and the path's conclusion holds (its
published keys are the keys read, its published outputs the writes and returned words). -/
theorem path_run_concl {t : Tree} {ds : List Bool} {cs : List (Expr × Bool)} {t' : Tree}
    (hw : t.walk ds = some (cs, t')) (P : PathSpec) (hcs : P.conds = cs)
    {w : Nat → BitVec 64} (pub : List WWord) (hlen : pub.length = P.size)
    (hP : ∀ env, PathHyp w env P pub → PathConcl w env P pub) (env : Env)
    (hatoms : ∀ j e, P.plan.base[j]? = some e → pubNat (pub.map (·.val w)) j = (e.eval env).toNat)
    (hreads : ∀ j, j < P.nl → (env.store (Nat.toU256 (pubNat (pub.map (·.val w)) (P.nb + j)))).toNat =
      pubNat (pub.map (·.val w)) (P.nb + P.nl + j)) :
    (∀ e0, t.run env e0 = t'.run env e0) ∧ PathConcl w env P pub := by
  have hsize : P.size = 4 * (P.plan.base.length + 2 * P.plan.loads.length + P.outs.length) := rfl
  have hch : ∀ i, linsVal w (chunk pub i) = pubNat (pub.map (·.val w)) i := linsVal_chunk w pub
  have hyp : PathHyp w env P pub := by
    refine ⟨fun e' c hm => ?_, fun k kc vc hm => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := mkIns_get hm
      have hjl : j < P.plan.base.length := (List.getElem?_eq_some_iff.mp hj).1
      refine ⟨chunk_length _ _ (by rw [hlen, hsize]; omega), ?_⟩
      rw [hch, Nat.zero_add]
      exact hatoms j e' hj
    · obtain ⟨j, hj, rfl, rfl⟩ := mkLoads_get hm
      have hjl : j < P.plan.loads.length := (List.getElem?_eq_some_iff.mp hj).1
      rw [hch, hch]
      exact hreads j hjl
  have hc := hP env hyp
  have hrun : ∀ e0, t.run env e0 = t'.run env e0 :=
    walk_run env t ds cs t' hw (hcs ▸ hc.conds)
  exact ⟨hrun, hc⟩

/-- **What a path circuit's conclusion says about the run.** The words `pub` of a path circuit
(`lowerPath`, or the same body inside a larger circuit), with values `vs`: if for every
environment agreeing with them the path's conclusion holds (`hP`, which `lowerPath_body_sound`
gives), then for an environment whose atoms and entry storage are those words, the tree's run
halts exceptionally or ends as the path's leaf with the words' writes. `hw`, `hcs`, `houts` and
`hleaf` are facts about the lifted tree, which an instance proves by kernel evaluation;
`hatoms` and `hreads` relate the words to the call and to the entry storage. -/
theorem path_statement_of {t : Tree} {ds : List Bool} {cs : List (Expr × Bool)} {t' : Tree}
    (hw : t.walk ds = some (cs, t')) (P : PathSpec) (hcs : P.conds = cs)
    (rd : List Expr) (houts : P.outs = (t'.writes.flatMap fun (k, v) => [k, v]) ++ rd)
    {o : Ending} {d : Data} {n : Nat} (hleaf : t'.leaf = some (o, d, n))
    {w : Nat → BitVec 64} (pub : List WWord) (hlen : pub.length = P.size)
    (hP : ∀ env, PathHyp w env P pub → PathConcl w env P pub) (env : Env)
    (hatoms : ∀ j e, P.plan.base[j]? = some e → pubNat (pub.map (·.val w)) j = (e.eval env).toNat)
    (hreads : ∀ j, j < P.nl → (env.store (Nat.toU256 (pubNat (pub.map (·.val w)) (P.nb + j)))).toNat =
      pubNat (pub.map (·.val w)) (P.nb + P.nl + j))
    (e : Frame.State) (hst : storeOf env.ctx e = env.store) :
    t.run env e = .halted ∨ ∃ e', t.run env e = o.res ((d.bytes env).take n) e' ∧
      storeOf env.ctx e' = applyPairs (pubWrites (pub.map (·.val w)) (P.nb + 2 * P.nl) t'.writes.length)
        env.store := by
  obtain ⟨hrun, hc⟩ := path_run_concl hw P hcs pub hlen hP env hatoms hreads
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

/-- **An accepted path circuit pins the run.** `hw`, `hcs`, `houts`, `hleaf` and `hok` are facts
about the lifted tree and the path's spec, which an instance proves by kernel evaluation
(`Weth9Prove`); `hsat` is the proof's verification; `hatoms` and `hreads` are what the verifier
checks of the published words against the call and against the pre-state storage openings. -/
theorem path_statement {t : Tree} {ds : List Bool} {cs : List (Expr × Bool)} {t' : Tree}
    (hw : t.walk ds = some (cs, t')) (P : PathSpec) (hcs : P.conds = cs)
    (rd : List Expr) (houts : P.outs = (t'.writes.flatMap fun (k, v) => [k, v]) ++ rd)
    {o : Ending} {d : Data} {n : Nat} (hleaf : t'.leaf = some (o, d, n)) (hok : P.Ok = true)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (SlabM.build (lowerPath P)).Sat pubIo w) (env : Env)
    (hatoms : ∀ j e, P.plan.base[j]? = some e → pubNat pubIo j = (e.eval env).toNat)
    (hreads : ∀ j, j < P.nl →
      (env.store (Nat.toU256 (pubNat pubIo (P.nb + j)))).toNat = pubNat pubIo (P.nb + P.nl + j))
    (e : Frame.State) (hst : storeOf env.ctx e = env.store) :
    t.run env e = .halted ∨ ∃ e', t.run env e = o.res ((d.bytes env).take n) e' ∧
      storeOf env.ctx e' = applyPairs (pubWrites pubIo (P.nb + 2 * P.nl) t'.writes.length) env.store := by
  obtain ⟨hpub, hP⟩ := SlabM.run_sound (lowerPath_sound w P hok) hsat
  generalize ((lowerPath P).run SlabSt.empty).1 = pub at hpub hP
  have hvals : pubIo = pub.words.map (·.val w) := hpub
  subst hvals
  exact path_statement_of hw P hcs rd houts hleaf pub.words pub.len_eq hP env hatoms hreads e hst

#assert_std_axioms path_run_concl path_statement_of path_statement

end Dreggference.Evm.Sym
