-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.LowerPath

/-!
# What an accepted path circuit says about the EVM run

`path_statement`: if a witness satisfies the circuit `lowerPath P` of a path of a lifted tree
with public words `pubIo`, then for every environment whose atoms are the published atom
words and whose storage holds the published read words at the published keys, the tree's run
from any frame state either halts exceptionally or finishes, and when it finishes it returns
the path's data and leaves the storage equal to the entry storage with the published write
words written at the published write keys, in order.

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

/-- A branch-free tree that returns data either halts exceptionally or finishes. -/
theorem linear_run_cases (env : Env) : ∀ (t : Tree), t.noBranch = true → t.retData.isSome = true →
    ∀ e, t.run env e = .halted ∨ ∃ out e', t.run env e = .finished out e'
  | .charge n k, hb, hr, e => by
    simp only [Tree.run]
    split
    · exact linear_run_cases env k hb hr _
    · exact Or.inl rfl
  | .sload key k, hb, hr, e => by
    simp only [Tree.run]
    split
    · exact linear_run_cases env k hb hr _
    · exact Or.inl rfl
  | .sstore key v k, hb, hr, e => by
    simp only [Tree.run]
    split
    · exact linear_run_cases env k hb hr _
    · exact Or.inl rfl
  | .log ts d k, hb, hr, e => by
    simp only [Tree.run]
    split
    · exact Or.inl rfl
    · exact linear_run_cases env k hb hr _
  | .ret d n, _, _, e => Or.inr ⟨_, _, rfl⟩
  | .branch _ _ _, hb, _, _ => by cases hb
  | .revert _ _, _, hr, _ => by cases hr
  | .stop, _, hr, _ => by cases hr
  | .invalid, _, hr, _ => by cases hr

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

/-- **An accepted path circuit pins the run.** -/
theorem path_statement {t : Tree} {ds : List Bool} {cs : List (Expr × Bool)} {t' : Tree}
    (hw : t.walk ds = some (cs, t')) (P : PathSpec) (hcs : P.conds = cs)
    (rd : List Expr) (houts : P.outs = (t'.writes.flatMap fun (k, v) => [k, v]) ++ rd)
    (hret : t'.retData.isSome = true) (hok : P.Ok = true)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (SlabM.build (lowerPath P)).Sat pubIo w) (env : Env)
    (hatoms : ∀ j e, P.plan.base[j]? = some e → pubNat pubIo j = (e.eval env).toNat)
    (hreads : ∀ j, j < P.nl →
      (env.store (Nat.toU256 (pubNat pubIo (P.nb + j)))).toNat = pubNat pubIo (P.nb + P.nl + j))
    (e : Frame.State) (hst : storeOf env.ctx e = env.store) :
    t.run env e = .halted ∨ ∃ out e', t.run env e = .finished out e' ∧
      storeOf env.ctx e' = applyPairs (pubWrites pubIo (P.nb + 2 * P.nl) t'.writes.length) env.store ∧
      out = ((t'.retData).map fun (d, n) => (d.bytes env).take n).getD [] := by
  obtain ⟨hpub, hP⟩ := SlabM.run_sound (lowerPath_sound w P hok) hsat
  generalize hpubDef : ((lowerPath P).run SlabSt.empty).1 = pub at hpub hP
  have hvals : pubIo = pub.words.map (·.val w) := hpub
  have hlen : pub.words.length = P.size := pub.len_eq
  have hsize : P.size = 4 * (P.plan.base.length + 2 * P.plan.loads.length + P.outs.length) := rfl
  have hch : ∀ i, linsVal w (chunk pub.words i) = pubNat pubIo i := by
    intro i; rw [linsVal_chunk, ← hvals]
  have hyp : PathHyp w env P pub.words := by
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
  rw [hrun]
  rcases linear_run_cases env t' (walk_noBranch t ds cs t' hw) hret e with h | ⟨out, e', h⟩
  · exact Or.inl h
  · right
    refine ⟨out, e', h, ?_⟩
    obtain ⟨hs, ho⟩ := finished_linear env t' (walk_noBranch t ds cs t' hw) e out e' h
    refine ⟨?_, ho⟩
    rw [hs, hst]
    apply applyWrites_pub
    intro j hj ex hex
    have hget : P.outs[j]? = some ex := by
      rw [houts, List.getElem?_append_left (by rw [flatMap_pair_length]; exact hj)]
      exact hex
    have hmem := mkIns_of_get (pub := pub.words) (i := P.nb + 2 * P.nl) hget
    rw [← hch]
    exact hc.outs ex _ hmem

#assert_std_axioms path_statement

end Dreggference.Evm.Sym
