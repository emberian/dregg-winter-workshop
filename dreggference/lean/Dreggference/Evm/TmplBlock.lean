-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabGadgets
import Dsig.Compiler.SlabKey
import Dsig.Tactics.StdAxioms

/-!
# One flat circuit as `count` instances of a uniform row block

A per-operation circuit of a block (a plain transfer, a system call) is a fixed template: one
flat `SlabCircuit` `c` with no blocks and no lookups. A block's operations of that template are
`count` instances of it, side by side: `tmplCircuit c count` puts instance `r`'s words at
`k + r * c.numWords` (`UniformRowBlock` with references `.affine k c.numWords`), states the
template's AND rows once as the block's template, lists each instance's multiplication rows flat
(a uniform block has no multiplication rows of its own), and publishes each instance's public
words in turn, instance `0` first.

`tmpl_sat`: a witness of `tmplCircuit c count` with public words `pub` gives, for every instance
`r < count`, a witness of `c` with public words `instPub c pub r` (instance `r`'s slice of `pub`).
So every theorem about `c` (`SlabCircuit.Sat c pubIo w → Spec pubIo`) holds of every instance.

A key with coprocessor calls (`SlabKey.Key`: a Keccak-f permutation as a call) repeats the same
way: `tmplKey k count` is `tmplCircuit k.base count` with each call family of one instance made
one family over all lanes (port `(off, _)` of lane `r` at word `off + r * numWords`), and
`tmplKey_sat` gives `k.Sat R` of every lane under the node's relations `R`.
-/

namespace Dreggference.Evm.TmplBlock
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
set_option autoImplicit false

/-- Instance `r`'s word `k` is witness word `k + r * n`. -/
def refs (n : Nat) : List BlockRef := (List.range n).map fun k => .affine k n

/-- The template's AND rows as a block of `count` instances. -/
def block (c : SlabCircuit) (count : Nat) : UniformRowBlock :=
  ⟨count, 0, refs c.numWords, c.andRows, []⟩

/-- A multiplication row read in instance `r`. -/
def instMul (b : UniformRowBlock) (r : Nat) (m : SlabMul64Row) : SlabMul64Row :=
  ⟨b.instLin r m.lhs, b.instLin r m.rhs, b.instLin r m.lo, b.instLin r m.hi⟩

/-- **`count` instances of the flat circuit `c`.** -/
def tmplCircuit (c : SlabCircuit) (count : Nat) : SlabCircuit where
  numWords := count * c.numWords
  pubIoWords := (List.range count).flatMap fun r => c.pubIoWords.map (· + r * c.numWords)
  andRows := []
  mulRows := (List.range count).flatMap fun r => c.mulRows.map (instMul (block c count) r)
  blocks := [block c count]

/-- Instance `r`'s public words: its slice of the circuit's. -/
def instPub (c : SlabCircuit) (pub : List (BitVec 64)) (r : Nat) : List (BitVec 64) :=
  (pub.drop (r * c.pubIoWords.length)).take c.pubIoWords.length

theorem view_lt (c : SlabCircuit) (count r : Nat) (w : Nat → BitVec 64) {k : Nat} (hk : k < c.numWords) :
    (block c count).view r w k = w (k + r * c.numWords) := by
  simp [UniformRowBlock.view, block, refs, hk, BlockRef.value]

theorem instMul_sat (b : UniformRowBlock) (r : Nat) (w : Nat → BitVec 64) (m : SlabMul64Row) :
    (instMul b r m).Sat w ↔ m.Sat (b.view r w) := by
  simp only [SlabMul64Row.Sat, instMul, UniformRowBlock.instLin_eval]

theorem flatMap_drop_take {α β : Type} (f : α → List β) (n : Nat) (hf : ∀ a, (f a).length = n) :
    ∀ (xs : List α) (r : Nat) (hr : r < xs.length),
      ((xs.flatMap f).drop (r * n)).take n = f xs[r]
  | x :: xs, 0, _ => by simp [List.flatMap_cons, ← hf x]
  | x :: xs, r + 1, hr => by
    rw [List.flatMap_cons, show (r + 1) * n = (f x).length + r * n by rw [hf x, Nat.succ_mul, Nat.add_comm],
      List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
      List.getElem_cons_succ]
    exact flatMap_drop_take f n hf xs r (by simpa using hr)

/-- **Every instance of a template circuit satisfies the template.** For a flat circuit `c` (no
blocks, no lookups) whose public words are words of it: a witness of `tmplCircuit c count` with
public words `pub` gives, for every instance `r < count`, a witness of `c` (instance `r`'s view of
the witness) with public words `instPub c pub r`.

Who discharges the hypotheses: `hb`, `hr` and `hp` are facts about the template `c` (for a
`SlabM.build` circuit, `hb` and `hr` by `rfl`, `hp` from the builder's allocation); `hsat` is the
proof's verification. -/
theorem tmpl_sat (c : SlabCircuit) (count : Nat) (hb : c.blocks = []) (hr : c.shoutReads = [])
    (hp : ∀ k ∈ c.pubIoWords, k < c.numWords) {pub : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (tmplCircuit c count).Sat pub w) :
    ∀ r, r < count → c.Sat (instPub c pub r) ((block c count).view r w) := by
  intro r hrc
  obtain ⟨hio, hblocks, _, hmul, _⟩ := (sat_iff_blocks _ pub w).1 hsat
  have hbs := hblocks (block c count) (List.mem_singleton_self _)
  obtain ⟨hand, _⟩ := hbs r hrc
  refine (sat_iff_pubIo c _ _).2 ⟨?_, ?_, fun m hm => ?_, ?_⟩
  · rw [instPub, hio]
    simp only [tmplCircuit]
    rw [List.map_flatMap, flatMap_drop_take _ c.pubIoWords.length (fun _ => by simp) _ r
      (by simpa using hrc)]
    simp only [List.getElem_range, List.map_map]
    apply List.map_congr_left
    intro k hk
    exact (view_lt c count r w (hp k hk)).symm
  · simp only [SlabCircuit.allAndRows, hb, List.flatMap_nil, List.nil_append]
    exact hand
  · exact (instMul_sat _ r w m).1 (hmul _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 hrc,
      List.mem_map.2 ⟨m, hm, rfl⟩⟩))
  · simp [SlabCircuit.allShoutReads, hb, hr]

#assert_std_axioms tmpl_sat

/-! ## Keys with calls -/

open Dsig.Compiler.SlabCall (Family portWord) in
/-- A call family of one instance as the family of `count` lanes of `n` words: port `(off, _)` of
lane `r` at word `off + r * n`. -/
def laneFam (n count : Nat) (f : Dsig.Compiler.SlabCall.Family) : Dsig.Compiler.SlabCall.Family :=
  ⟨count, f.ins.map fun p => (p.1, n), f.outs.map fun p => (p.1, n)⟩

/-- A call block of one instance per family as the block of `count` lanes. -/
def laneForm (n count : Nat) (b : Dsig.Compiler.SlabKey.CallForm) : Dsig.Compiler.SlabKey.CallForm :=
  { b with families := b.families.map (laneFam n count) }

/-- **`count` lanes of a key**: its rows as `tmplCircuit`, each call family over all lanes. -/
def tmplKey (k : Dsig.Compiler.SlabKey.Key) (count : Nat) : Dsig.Compiler.SlabKey.Key :=
  ⟨tmplCircuit k.base count, k.calls.map (laneForm k.base.numWords count)⟩

/-- Every call family of the key is one instance whose ports are words of the key. -/
def OneCalls (k : Dsig.Compiler.SlabKey.Key) : Prop :=
  ∀ b ∈ k.calls, ∀ f ∈ b.families, f.count = 1 ∧ ∀ p ∈ f.ins ++ f.outs, p.1 < k.base.numWords

theorem laneFam_words (n count : Nat) (f : Dsig.Compiler.SlabCall.Family) (r : Nat) (w : Nat → BitVec 64)
    (v : Nat → BitVec 64) (hv : ∀ p ∈ f.ins ++ f.outs, v p.1 = w (p.1 + r * n)) :
    ((laneFam n count f).inWords r).map w = (f.inWords 0).map v ∧
      ((laneFam n count f).outWords r).map w = (f.outWords 0).map v := by
  simp only [laneFam, Dsig.Compiler.SlabCall.Family.inWords, Dsig.Compiler.SlabCall.Family.outWords,
    List.map_map]
  constructor
  · apply List.map_congr_left; intro p hp
    simp only [Function.comp_apply, Dsig.Compiler.SlabCall.portWord, Nat.zero_mul, Nat.add_zero]
    exact (hv p (List.mem_append.2 (.inl hp))).symm
  · apply List.map_congr_left; intro p hp
    simp only [Function.comp_apply, Dsig.Compiler.SlabCall.portWord, Nat.zero_mul, Nat.add_zero]
    exact (hv p (List.mem_append.2 (.inr hp))).symm

/-- **Every lane of a key with calls satisfies the key.** For a key whose rows are flat (no blocks,
no lookups, public words among its words) and whose call families are one instance each
(`OneCalls`): a witness of `tmplKey k count` under the relations `R` with public words `pub`
gives, for every lane `r < count`, a witness of `k` under `R` (lane `r`'s view) with public words
`instPub k.base pub r`.

Who discharges the hypotheses: `hb`, `hr`, `hp` and `hone` are facts about the key, which the
receiver checks of the key it computed (`BlockKeys.flat`); `hsat` is the proof's verification. -/
theorem tmplKey_sat (R : Dsig.Compiler.SlabKey.Rels) (k : Dsig.Compiler.SlabKey.Key) (count : Nat)
    (hb : k.base.blocks = []) (hr : k.base.shoutReads = [])
    (hp : ∀ i ∈ k.base.pubIoWords, i < k.base.numWords) (hone : OneCalls k)
    {pub : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (tmplKey k count).Sat R pub w) :
    ∀ r, r < count → k.Sat R (instPub k.base pub r) ((block k.base count).view r w) := by
  intro r hrc
  refine ⟨tmpl_sat k.base count hb hr hp hsat.1 r hrc, ?_⟩
  intro b hb' f hf r' hr'
  obtain ⟨h1, hports⟩ := hone b hb' f hf
  have h0 : r' = 0 := by omega
  subst h0
  have hcall := hsat.2 (laneForm k.base.numWords count b) (List.mem_map_of_mem hb')
    (laneFam k.base.numWords count f) (List.mem_map_of_mem hf) r hrc
  obtain ⟨e1, e2⟩ := laneFam_words k.base.numWords count f r w ((block k.base count).view r w)
    (fun p hp' => view_lt k.base count r w (hports p hp'))
  rw [e1, e2] at hcall
  exact hcall

#assert_std_axioms tmplKey_sat

end Dreggference.Evm.TmplBlock
