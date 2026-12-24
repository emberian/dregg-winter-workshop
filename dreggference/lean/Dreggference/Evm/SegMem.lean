-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SegChain
import Dreggference.Evm.FrameMem

/-!
# Memory between segment instances: the read/write table discharges every memory record

A frame run as basic-block instances (`SegChain`) publishes every memory access of each instance
as a record of the frame's read/write table, in program order (`SegKey`): its reads of its entry
memory and of that memory after some of its writes (`Plan.mems`, read by `KeyHyp.mems`,
`MemsHold`), and each of its writes (`memRecs`). This module proves that a valid table makes every
read record right.

**One write** (`write_words`, `recWord_eval`, `addrWord_eval`): where the write base is zero or a
multiple of 32 below `2^128`, the write's records are at the aligned words it covers with the
memory's words after it, and every other aligned word is the word beneath.

**One instance** (`instSteps`, `inst_obl`): an instance's accesses as the table's steps: an empty
step at its entry memory, then for each write, oldest first, the reads of the memory before it
(a step each), the write; then the reads of its cut memory (`slotsOf`). Its circuit gives each
write's records once the reads before it are right (`segKey_staged`), so the steps' obligations
(`FrameMem.Obl`) hold from any memory that is its entry memory; every read right gives `MemsHold`.

**The frame** (`chain_mems`): for accepted instances whose snapshots are linked as `Link.mem` says
and whose first snapshot is empty, a valid table over their steps (`FrameMem.frameOps`, the table's
own words read before each write aside) gives every instance's `KeyHyp`.

**Range requests** (`reqsAt`, `KeccakReqs`, `req_answer`): each request of an instance is one more
step, at its memory's time (after the writes its memory is over, `slotsOf`), reading the aligned words
its range overlaps (`spanAddrs` of the published offset and length) with the table's own words. A
valid table makes those words the memory's (`FrameMem.frame_reads`), so the bytes the Keccak
coprocessor hashes (`spanBytes`) are the memory's range (`spanBytes_of`) and each published answer is
Keccak-256 of the range (`ReqsHold`).
-/

namespace Dreggference.Evm.Seg

open Jaune Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
open FrameMem (Step Obl ReadsOk WritesOk lastC)

set_option autoImplicit false

/-! ## One write -/

theorem isZeroBase_eval {c : Expr} (h : isZeroBase c = true) (env : Env) : (c.eval env).toNat = 0 := by
  match c, h with
  | .lit 0, _ => exact toU256_zero_toNat

theorem mem_memBases_mono (c : Expr) (o : Nat) (d : Data) (h : Mem) :
    memBases h ⊆ memBases (.write h c o d) := by
  intro x hx
  simp only [memBases]
  split
  · exact hx
  · exact List.mem_append_left _ hx

theorem mem_memBases_self (c : Expr) (o : Nat) (d : Data) (h : Mem) (hd : d.size ≠ 0)
    (hz : isZeroBase c = false) : c ∈ memBases (.write h c o d) := by
  simp only [memBases]
  split
  · rename_i hc
    rcases hc with hc | hc | hc
    · exact absurd hc hd
    · rw [hz] at hc; cases hc
    · obtain ⟨x, hx, he⟩ := List.any_eq_true.1 hc
      rw [Expr.beqP_eq, decide_eq_true_eq] at he
      exact he ▸ hx
  · exact List.mem_append_right _ (List.mem_singleton_self _)

theorem memWord_write_empty (env : Env) (h : Mem) (c : Expr) (o : Nat) (d : Data) (hd : d.size = 0) (A : Nat) :
    memWord env (.write h c o d) A = memWord env h A := by
  unfold memWord memBytes
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Mem.byte, Data.length_bytes, hd]
  rw [if_neg (by omega)]

/-- **One write leaves every other aligned word.** Where the base is zero or a multiple of 32 below
`2^128` (or the write is empty), the memory after the write is the memory beneath at every aligned
word that is none of the write's record addresses. -/
theorem write_words (env : Env) (h : Mem) (c : Expr) (o : Nat) (d : Data)
    (hc : d.size = 0 ∨ isZeroBase c = true ∨ ((c.eval env).toNat % 32 = 0 ∧ (c.eval env).toNat < 2 ^ 128))
    (A : Nat) (hA : A % 32 = 0) (hne : ∀ D ∈ winDs o d, (c.eval env).toNat + D ≠ A) :
    memWord env (.write h c o d) A = memWord env h A := by
  by_cases hd : d.size = 0
  · exact memWord_write_empty env h c o d hd A
  · have hX : (c.eval env).toNat % 32 = 0 := by
      rcases hc with hc | hc | hc
      · exact absurd hc hd
      · rw [isZeroBase_eval hc]
      · exact hc.1
    rw [memWord_write env h c o d ((c.eval env).toNat + 32 * (o / 32)) (o % 32) A (by omega) (by omega)
      (by omega) hA, winFold_range, if_neg]
    intro ⟨k, hk, he⟩
    exact hne (32 * (o / 32) + 32 * k)
      (by unfold winDs; rw [if_neg hd]; exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩) (by omega)

theorem winDs_mod {o : Nat} {d : Data} {D : Nat} (h : D ∈ winDs o d) : D % 32 = 0 := by
  unfold winDs at h
  split at h
  · cases h
  · obtain ⟨k, _, rfl⟩ := List.mem_map.1 h; omega

theorem wDs_size {sp : MemShape} {c : Expr} {o : Nat} {d : Data} {D : Nat} (h : D ∈ wDs sp c o d) :
    d.size ≠ 0 := by
  unfold wDs winDs at h; split at h
  · cases h
  · assumption

theorem wDs_mod {sp : MemShape} {c : Expr} {o : Nat} {d : Data} {D : Nat} (h : D ∈ wDs sp c o d) :
    D % 32 = 0 := winDs_mod h

/-- The record base of a write is its base less its offset, where the base has that offset. -/
theorem wBase_eval {env : Env} {sp : MemShape} {c : Expr}
    (hc : isZeroBase c = true ∨ ((c.eval env).toNat % 32 = sp.off c ∧ (c.eval env).toNat < 2 ^ 128)) :
    ((wBase sp c).eval env).toNat = (c.eval env).toNat - sp.off c ∧
      ((wBase sp c).eval env).toNat % 32 = 0 ∧ ((wBase sp c).eval env).toNat < 2 ^ 128 ∧
      (isZeroBase c = true → isZeroBase (wBase sp c) = true) := by
  rcases hc with hz | ⟨hs, hlt⟩
  · match c, hz with
    | .lit 0, _ =>
      have h0 : ((Expr.lit 0).eval env).toNat = 0 := toU256_zero_toNat
      simp [wBase, MemShape.off, alignB, h0, isZeroBase]
  · have hv := alignB_val hs
    unfold wBase
    refine ⟨hv, ?_, ?_, ?_⟩
    · rw [hv]; have := Nat.div_add_mod (c.eval env).toNat 32; omega
    · rw [hv]; omega
    · intro hz; match c, hz with
      | .lit 0, _ => simp [MemShape.off, alignB, isZeroBase]

/-- **A write leaves every aligned word but its records'** (`wBase`, `wDs`): where the base is zero,
or below `2^128` with its offset in the shape (or the write is empty), the memory after the write is
the memory beneath at every aligned word that is none of the write's record addresses. -/
theorem write_wwords (env : Env) (sp : MemShape) (h : Mem) (c : Expr) (o : Nat) (d : Data)
    (hc : d.size = 0 ∨ isZeroBase c = true ∨ ((c.eval env).toNat % 32 = sp.off c ∧ (c.eval env).toNat < 2 ^ 128))
    (A : Nat) (hA : A % 32 = 0) (hne : ∀ D ∈ wDs sp c o d, ((wBase sp c).eval env).toNat + D ≠ A) :
    memWord env (.write h c o d) A = memWord env h A := by
  by_cases hd : d.size = 0
  · exact memWord_write_empty env h c o d hd A
  · have hc' : isZeroBase c = true ∨ ((c.eval env).toNat % 32 = sp.off c ∧ (c.eval env).toNat < 2 ^ 128) := by
      rcases hc with hc | hc | hc
      · exact absurd hc hd
      · exact .inl hc
      · exact .inr hc
    obtain ⟨hv, hal, -, -⟩ := wBase_eval hc'
    have hoff : sp.off c ≤ (c.eval env).toNat := by
      rcases hc' with hz | ⟨hs, -⟩
      · match c, hz with
        | .lit 0, _ => simp [MemShape.off]
      · have := Nat.mod_le (c.eval env).toNat 32; omega
    have hs := MemShape.off_lt sp c
    rw [memWord_write env h c o d (((wBase sp c).eval env).toNat + 32 * ((sp.off c + o) / 32)) ((sp.off c + o) % 32)
      A (by omega) (by omega) (by omega) hA, winFold_range, if_neg]
    intro ⟨k, hk, he⟩
    exact hne (32 * ((sp.off c + o) / 32) + 32 * k)
      (by unfold wDs winDs; rw [if_neg hd]; exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩) (by omega)

theorem memBytes_write_off (env : Env) (h : Mem) (c : Expr) (o : Nat) (d : Data) (p : Nat)
    (hdis : ∀ k, k < 32 → ¬ ((c.eval env).toNat + o ≤ p + k ∧ p + k < (c.eval env).toNat + o + d.size)) :
    memWord env (.write h c o d) p = memWord env h p := by
  unfold memWord memBytes
  congr 1
  apply List.map_congr_left
  intro k hk
  simp only [Mem.byte, Data.length_bytes]
  rw [if_neg (hdis k (List.mem_range.1 hk))]

/-- A word read off the writes by form is the memory's word. -/
theorem readOff_eval (env : Env) : ∀ (h : Mem) (c : Expr) (D : Nat) (e : Expr),
    readOff h c D = some e → e.eval env = memWord env h ((c.eval env).toNat + D)
  | .zero, _, _, _, h => by simp [readOff] at h
  | .entry _, _, _, _, h => by simp [readOff] at h
  | .write h' c' o' d', c, D, e, hr => by
    unfold readOff at hr
    split at hr
    · rename_i hb
      rw [Expr.beqP_eq, decide_eq_true_eq] at hb
      subst hb
      split at hr
      · rename_i hdis
        rw [readOff_eval env h' c' D e hr, memBytes_write_off]
        intro k _ h2; omega
      · split at hr
        · rename_i _ hcov
          cases hr
          rw [wordOf_eval, Data.slice_bytes]
          unfold memWord memBytes
          congr 1
          have hl := Data.length_bytes env d'
          apply List.ext_getElem
          · simp; omega
          · intro k h1 h2
            simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
            have hk : k < 32 := by simpa using h2
            simp only [Mem.byte, Data.length_bytes]
            rw [if_pos (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            simp only [Option.getD_some]
            congr 1; omega
        · cases hr
    · cases hr

/-- **A record's word is the cut memory's word at its form.** -/
theorem recWord_eval (env : Env) (h : Mem) (c : Expr) (D : Nat) :
    (recWord h c D).eval env = memWord env h ((c.eval env).toNat + D) := by
  unfold recWord
  cases hr : readOff h c D with
  | some e => exact readOff_eval env h c D e hr
  | none =>
    show Bytes.toU256 (Data.bytes env (.mem h c D 32 .nil)) = _
    simp [Data.bytes, memWord, memBytes]

/-- **A record's address word is its form's value**, for a zero base or one below `2^128`, and a
displacement below `2^127`. -/
theorem addrWord_eval (env : Env) (c : Expr) (D : Nat)
    (hc : isZeroBase c = true ∨ (c.eval env).toNat < 2 ^ 128) (hD : D < 2 ^ 127) :
    ((addrWord c D).eval env).toNat = (c.eval env).toNat + D := by
  unfold addrWord
  split
  · show (Nat.toU256 D).toNat = (Nat.toU256 0).toNat + D
    rw [toNat_lit_small (by omega), toNat_lit_small (by omega)]; omega
  · rename_i hnz
    have hc' : (c.eval env).toNat < 2 ^ 128 := by
      rcases hc with hc | hc
      · match c, hc with
        | .lit 0, _ => exact absurd rfl hnz
      · exact hc
    split
    · rename_i h0; rw [h0]; rfl
    · show (c.eval env + Nat.toU256 D).toNat = _
      exact U256.toNat_add_toU256_of_lt (by omega)

/-! ## A memory's prefixes -/

theorem length_prefixes : ∀ h : Mem, (memPrefixes h).length = h.depth + 1
  | .write h _ _ _ => by simp [memPrefixes, Mem.depth, length_prefixes h]
  | .zero => rfl
  | .entry _ => rfl
  | .copy _ _ _ _ _ => rfl

theorem self_mem_prefixes : ∀ h : Mem, h ∈ memPrefixes h
  | .write _ _ _ _ => List.mem_append_right _ (List.mem_singleton_self _)
  | .zero => List.mem_singleton_self _
  | .entry _ => List.mem_singleton_self _
  | .copy _ _ _ _ _ => List.mem_singleton_self _

theorem depth_le_of_mem : ∀ {h g : Mem}, g ∈ memPrefixes h → g.depth ≤ h.depth
  | .write h c o d, g, hg => by
    rcases List.mem_append.1 hg with hg | hg
    · have := depth_le_of_mem hg; simp only [Mem.depth]; omega
    · rw [List.mem_singleton] at hg; subst hg; exact Nat.le_refl _
  | .zero, g, hg => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; exact Nat.le_refl _
  | .entry _, g, hg => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; exact Nat.le_refl _
  | .copy _ _ _ _ _, g, hg => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; exact Nat.le_refl _

theorem mem_prefixes_trans : ∀ {h g f : Mem}, g ∈ memPrefixes h → f ∈ memPrefixes g → f ∈ memPrefixes h
  | .write h c o d, g, f, hg, hf => by
    rcases List.mem_append.1 hg with hg | hg
    · exact List.mem_append_left _ (mem_prefixes_trans hg hf)
    · rw [List.mem_singleton] at hg; subst hg; exact hf
  | .zero, g, f, hg, hf => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; exact hf
  | .entry _, g, f, hg, hf => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; exact hf
  | .copy _ _ _ _ _, g, f, hg, hf => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; exact hf

/-- A prefix's prefixes are the memory's first ones. -/
theorem prefixes_get : ∀ {h g : Mem}, g ∈ memPrefixes h → ∀ k, k ≤ g.depth →
    (memPrefixes h)[k]? = (memPrefixes g)[k]?
  | .write h c o d, g, hg, k, hk => by
    rcases List.mem_append.1 hg with hg | hg
    · have hd := depth_le_of_mem hg
      rw [memPrefixes, List.getElem?_append_left (by rw [length_prefixes]; omega)]
      exact prefixes_get hg k hk
    · rw [List.mem_singleton] at hg; subst hg; rfl
  | .zero, g, hg, _, _ => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; rfl
  | .entry _, g, hg, _, _ => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; rfl
  | .copy _ _ _ _ _, g, hg, _, _ => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; rfl

theorem prefixes_self : ∀ h : Mem, (memPrefixes h)[h.depth]? = some h
  | .write h c o d => by
    simp only [memPrefixes, Mem.depth]
    rw [List.getElem?_append_right (by rw [length_prefixes]), length_prefixes]; simp
  | .zero => rfl
  | .entry _ => rfl
  | .copy _ _ _ _ _ => rfl

theorem root_of_mem : ∀ {h g : Mem}, g ∈ memPrefixes h → (∀ h' c o d, g ≠ .write h' c o d) → g = memRoot h
  | .write h c o d, g, hg, hw => by
    rcases List.mem_append.1 hg with hg | hg
    · exact root_of_mem (h := h) hg hw
    · rw [List.mem_singleton] at hg; exact absurd hg (hw h c o d)
  | .zero, g, hg, _ => by rw [memPrefixes, List.mem_singleton] at hg; exact hg
  | .entry _, g, hg, _ => by rw [memPrefixes, List.mem_singleton] at hg; exact hg
  | .copy _ _ _ _ _, g, hg, _ => by rw [memPrefixes, List.mem_singleton] at hg; exact hg

theorem mem_memWrites : ∀ {h h0 : Mem} {c : Expr} {o : Nat} {d : Data},
    Mem.write h0 c o d ∈ memPrefixes h → (h0, c, o, d) ∈ memWrites h
  | .write h c' o' d', h0, c, o, d, hg => by
    rcases List.mem_append.1 hg with hg | hg
    · exact List.mem_append_left _ (mem_memWrites hg)
    · rw [List.mem_singleton, Mem.write.injEq] at hg
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hg
      exact List.mem_append_right _ (List.mem_singleton_self _)
  | .zero, _, _, _, _, hg => by rw [memPrefixes, List.mem_singleton] at hg; cases hg
  | .entry _, _, _, _, _, hg => by rw [memPrefixes, List.mem_singleton] at hg; cases hg
  | .copy _ _ _ _ _, _, _, _, _, hg => by rw [memPrefixes, List.mem_singleton] at hg; cases hg

theorem memBases_mono_prefix : ∀ {h g : Mem}, g ∈ memPrefixes h → memBases g ⊆ memBases h
  | .write h c o d, g, hg => by
    rcases List.mem_append.1 hg with hg | hg
    · exact (memBases_mono_prefix hg).trans (mem_memBases_mono c o d h)
    · rw [List.mem_singleton] at hg; subst hg; exact List.Subset.refl _
  | .zero, g, hg => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; exact List.Subset.refl _
  | .entry _, g, hg => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; exact List.Subset.refl _
  | .copy _ _ _ _ _, g, hg => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; exact List.Subset.refl _

theorem minStage_le {l : List (Expr × Nat)} {e : Expr} {k : Nat} (h : (e, k) ∈ l) : minStage l e ≤ k := by
  unfold minStage
  have hm : (e, k) ∈ l.filter (·.1.beqP e) := List.mem_filter.2 ⟨h, by simp [Expr.beqP_eq]⟩
  generalize l.filter (·.1.beqP e) = f at hm
  match f, hm with
  | x :: xs, hm =>
    simp only
    have key : ∀ (ys : List (Expr × Nat)) (m : Nat), ys.foldl (fun m y => min m y.2) m ≤ m ∧
        ∀ y ∈ ys, ys.foldl (fun m y => min m y.2) m ≤ y.2 := by
      intro ys; induction ys with
      | nil => intro m; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
      | cons z ys ih =>
        intro m
        obtain ⟨h1, h2⟩ := ih (min m z.2)
        refine ⟨Nat.le_trans h1 (Nat.min_le_left _ _), fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact Nat.le_trans h1 (Nat.min_le_right _ _)
        · exact h2 y hy
    rcases List.mem_cons.1 hm with rfl | hm
    · exact (key xs _).1
    · exact (key xs _).2 _ hm

/-- The pub words of a cut's memory records: published word `k` of `pubWords 0 depth (memFlat ..)`,
output `2 (storage writes) + |pubWords of the stack| + k` of the plan. -/
def memPub (p : SegPlan) (st : Stuck) (pubIo : List (BitVec 64)) (k : Nat) : U256 :=
  Nat.toU256 (pubNat pubIo (p.spec.nb + 2 * p.spec.nl + 2 * p.path.allWrites.length +
    (pubWords 0 p.depth st.state.stack).length + k))

/-- A record word as the receiver reads it: its route's word (`Route.eval` at base `b`). -/
def memRoute (env : Env) (b : Nat) (p : SegPlan) (st : Stuck) (pubIo : List (BitVec 64)) (e : Expr) : Nat :=
  ((routeOf 0 p.depth (pubWords 0 p.depth (memFlat p.spec.shape st.state.mem)) e).eval env b (memPub p st pubIo)).toNat

theorem route_comap (env : Env) (b : Nat) (pub : Nat → U256) (r : Route) :
    r.eval env b pub = r.eval (env.comap (b + ·)) 0 pub := by
  cases r <;> simp [Route.eval]

theorem memWord_entry_of {env env' : Env} {h : Mem} (hm : env'.mem 0 = h.byte env) (A : Nat) :
    memWord env' (.entry 0) A = memWord env h A := by
  unfold memWord memBytes
  simp only [Mem.byte, hm]

theorem memWord_entry_zero {env : Env} (hm : env.mem 0 = fun _ => 0) (A : Nat) :
    (memWord env (.entry 0) A).toNat = 0 := by
  rw [memWord_entry_of (h := .zero) (env := env) (by rw [hm]; rfl), memWord_zero]

/-! ## One instance -/

/-- A memory's words in an environment, as numbers. -/
def mw (env : Env) (h : Mem) (A : Nat) : Nat := (memWord env h A).toNat

/-- A record word as the receiver reads it, through its route; the route's published word is
`routeOf`'s index `k`, published as output `2 (storage writes) + |pubWords of the stack| + k`. -/
theorem routeOf_eval_one (env : Env) {b depth : Nat} {stack : List Expr} {pub : Nat → U256} {e : Expr}
    (hpub : e ∈ pubWords b depth stack → pub ((pubWords b depth stack).idxOf e) = e.eval env)
    (he : e ∈ stack) :
    (routeOf b depth (pubWords b depth stack) e).eval env b pub = e.eval env := by
  unfold routeOf
  split
  · rfl
  · rename_i hnl
    cases hs : entrySlot b depth e with
    | some i =>
      simp only [Route.eval]
      cases e with
      | obs i' =>
        by_cases hi : b ≤ i' ∧ i' < b + depth
        · rw [entrySlot, if_pos hi, Option.some.injEq] at hs
          subst hs; simp only [Expr.eval]; congr 1; omega
        · rw [entrySlot, if_neg hi] at hs; cases hs
      | _ => simp [entrySlot] at hs
    | none =>
      simp only [Route.eval]
      have hc : computed b depth e = true := by
        unfold computed
        split
        · rename_i n; exact absurd rfl (hnl n)
        · simp [hs]
      exact hpub (mem_pubWords he hc)

/-- **A record word of stage at most `T` is its expression's value**, where the outputs of stage at
most `T` are (`segKey_staged`). -/
theorem memRoute_staged {feats : List Feature} {code : ByteArray} {start : Nat} {ex : Extent} {sp : MemShape} {p : SegPlan} {st : Stuck}
    (hp : segPlan feats code start ex sp = some p) (hc : p.cut = some st) {pubIo : List (BitVec 64)}
    {env : Env} {b T : Nat}
    (hout : ∀ (j s : Nat) (e : Expr), p.spec.ostg[j]?.join = some s → s ≤ T → p.spec.outs[j]? = some e →
      pubNat pubIo (p.spec.nb + 2 * p.spec.nl + j) = (e.eval (env.comap (b + ·))).toNat)
    {e : Expr} (he : e ∈ memFlat p.spec.shape st.state.mem) (hs : minStage (memFlatS p.spec.shape st.state.mem) e ≤ T) :
    memRoute env b p st pubIo e = (e.eval (env.comap (b + ·))).toNat := by
  obtain ⟨-, -, -, -, -, hcut⟩ := segPlan_spec hp
  rw [hc] at hcut
  obtain ⟨-, -, -, -, ⟨-, hsp⟩, -⟩ := hcut
  unfold memRoute
  rw [route_comap]
  congr 1
  refine routeOf_eval_one (env.comap (b + ·)) (fun hm => ?_) he
  have hget : (pubWords 0 p.depth (memFlat p.spec.shape st.state.mem))[(pubWords 0 p.depth (memFlat p.spec.shape st.state.mem)).idxOf e]? =
      some e := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm), List.getElem_idxOf]
  generalize (pubWords 0 p.depth (memFlat p.spec.shape st.state.mem)).idxOf e = k at hget
  have hj := hout (2 * p.path.allWrites.length + (pubWords 0 p.depth st.state.stack).length + k)
    (minStage (memFlatS p.spec.shape st.state.mem) e) e
    (by
      rw [hsp]
      show (segStg p.spec.shape st.state p.depth p.path.allWrites.length)[_]?.join = _
      unfold segStg
      rw [List.getElem?_append_right (by simp), List.length_replicate,
        show 2 * p.path.allWrites.length + (pubWords 0 p.depth st.state.stack).length + k -
          (2 * p.path.allWrites.length + (pubWords 0 p.depth st.state.stack).length) = k by omega,
        List.getElem?_map, hget]
      rfl) hs
    (by
      rw [segPlan_outs_cut hp hc, List.getElem?_append_right (by rw [length_flatMap_pair]; omega),
        length_flatMap_pair, segOuts, List.getElem?_append_right (by omega)]
      rw [show 2 * p.path.allWrites.length + (pubWords 0 p.depth st.state.stack).length + k -
        2 * p.path.allWrites.length - (pubWords 0 p.depth st.state.stack).length = k by omega]
      exact hget)
  unfold memPub
  rw [show p.spec.nb + 2 * p.spec.nl + 2 * p.path.allWrites.length + (pubWords 0 p.depth st.state.stack).length + k =
    p.spec.nb + 2 * p.spec.nl + (2 * p.path.allWrites.length + (pubWords 0 p.depth st.state.stack).length + k) by omega,
    hj, toU256_toNat]

/-- An instance's read steps of the memory `h`: one per memory record of `h`. -/
def readsAt (env : Env) (p : SegPlan) (pubIo : List (BitVec 64)) (h : Mem) : List (Step Nat) :=
  (List.range p.spec.nm).filterMap fun j => match p.spec.plan.mems[j]? with
    | some x => if x.1.beqP h then
        some ⟨[(pubNat pubIo (p.spec.nmb + j), pubNat pubIo (p.spec.nmb + p.spec.nm + j))], [], mw env h, mw env h⟩
      else none
    | none => none

/-! ## Range requests: one table step each -/

/-- The aligned words a range of `l` bytes from `o` overlaps. -/
def spanAddrs (o l : Nat) : List Nat :=
  (List.range (winCount (o % 32) l)).map fun k => 32 * (o / 32) + 32 * k

/-- The `l` bytes from `o` spelled by the words `v A` the table reads at the range's aligned words
(`spanAddrs`): what a Keccak sponge over a request's step absorbs. -/
def spanBytes (v : Nat → Nat) (o l : Nat) : Bytes :=
  Jaune.List.sliceD (((spanAddrs o l).map fun A => (Nat.toU256 (v A)).toBytes).flatten) (o % 32) l 0

theorem flatten_words (env : Env) (h : Mem) (W0 : Nat) : ∀ n,
    (((List.range n).map fun k => W0 + 32 * k).map fun A => (memWord env h A).toBytes).flatten =
      memBytes env h W0 (32 * n)
  | 0 => by simp [memBytes]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.flatten_append, flatten_words env h W0 n,
      show 32 * (n + 1) = 32 * n + 32 by omega, memBytes_add]
    simp [toBytes_memWord]

/-- **The bytes a request's step spells are the memory's range** where the table's words at the
range's aligned words are the memory's words. -/
theorem spanBytes_of (env : Env) (h : Mem) (v : Nat → Nat) (o l : Nat)
    (hv : ∀ A ∈ spanAddrs o l, v A = mw env h A) : spanBytes v o l = memBytes env h o l := by
  unfold spanBytes
  rw [List.map_congr_left (g := fun A => (memWord env h A).toBytes) (fun A hA => by
    rw [hv A hA]; unfold mw; rw [toU256_toNat])]
  unfold spanAddrs
  rw [flatten_words, sliceD_memBytes _ _ _ _ _ _ (by unfold winCount; omega)]
  congr 1; omega

theorem spanAddrs_mod {o l A : Nat} (h : A ∈ spanAddrs o l) : A % 32 = 0 := by
  unfold spanAddrs at h
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 h; omega

/-- An instance's range request steps of the memory `h`: for each request of `h`, a step reading
the aligned words its range overlaps (`spanAddrs` of its published offset and length), each with
the table's word `rv j A`. -/
def reqsAt (env : Env) (p : SegPlan) (pubIo : List (BitVec 64)) (rv : Nat → Nat → Nat) (h : Mem) :
    List (Step Nat) :=
  (List.range p.spec.nr).filterMap fun j => match p.spec.plan.reqs[j]? with
    | some x => if x.1.beqP h then
        some ⟨(spanAddrs (pubNat pubIo (p.spec.nrb + j)) (pubNat pubIo (p.spec.nrb + p.spec.nr + j))).map
          fun A => (A, rv j A), [], mw env h, mw env h⟩
      else none
    | none => none

/-- **What the Keccak sponge shows of an instance's requests**: each published answer is Keccak-256
of the bytes its step reads from the table (`spanBytes` of the words `rv j` at the published offset
and length). A statement of public words and the table's words alone. Who discharges it: the Keccak
coprocessor (chained sponge lanes absorbing the step's words, the absorb count read off the length
word; each distinct hash once per block). -/
def KeccakReqs (p : SegPlan) (pubIo : List (BitVec 64)) (rv : Nat → Nat → Nat) : Prop :=
  ∀ j h x l, p.spec.plan.reqs[j]? = some (h, x, l) →
    (Bytes.keccak (spanBytes (rv j) (pubNat pubIo (p.spec.nrb + j))
      (pubNat pubIo (p.spec.nrb + p.spec.nr + j)))).toNat = pubNat pubIo (p.spec.nrb + 2 * p.spec.nr + j)

theorem reqsAt_const (env : Env) (p : SegPlan) (pubIo : List (BitVec 64)) (rv : Nat → Nat → Nat) (h : Mem) :
    ∀ s ∈ reqsAt env p pubIo rv h, s.writes = [] ∧ s.E = mw env h ∧ s.C = mw env h := by
  intro s hs
  obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hs
  split at hj
  · split at hj
    · cases hj; exact ⟨rfl, rfl, rfl⟩
    · cases hj
  · cases hj

theorem mem_reqsAt (env : Env) (p : SegPlan) (pubIo : List (BitVec 64)) (rv : Nat → Nat → Nat) {j : Nat} {h x l}
    (hj : p.spec.plan.reqs[j]? = some (h, x, l)) :
    (⟨(spanAddrs (pubNat pubIo (p.spec.nrb + j)) (pubNat pubIo (p.spec.nrb + p.spec.nr + j))).map
      fun A => (A, rv j A), [], mw env h, mw env h⟩ : Step Nat) ∈ reqsAt env p pubIo rv h := by
  have hjl : j < p.spec.nr := (List.getElem?_eq_some_iff.1 hj).1
  refine List.mem_filterMap.2 ⟨j, List.mem_range.2 hjl, ?_⟩
  simp only [hj, Mem.beqP_eq, decide_true, if_true]

/-- A request step whose reads are right gives its answer: Keccak-256 of the memory's range. -/
theorem req_answer {env : Env} {p : SegPlan} {pubIo : List (BitVec 64)} {rv : Nat → Nat → Nat}
    (hk : KeccakReqs p pubIo rv) {j : Nat} {h x l} (hj : p.spec.plan.reqs[j]? = some (h, x, l))
    (hr : ReadsOk (⟨(spanAddrs (pubNat pubIo (p.spec.nrb + j)) (pubNat pubIo (p.spec.nrb + p.spec.nr + j))).map
      fun A => (A, rv j A), [], mw env h, mw env h⟩ : Step Nat)) :
    (Bytes.keccak (memBytes env h (pubNat pubIo (p.spec.nrb + j)) (pubNat pubIo (p.spec.nrb + p.spec.nr + j)))).toNat =
      pubNat pubIo (p.spec.nrb + 2 * p.spec.nr + j) := by
  rw [← spanBytes_of env h (rv j) _ _ fun A hA => (hr A (rv j A) (List.mem_map.2 ⟨A, hA, rfl⟩) (spanAddrs_mod hA)).symm]
  exact hk j h x l hj

/-- An instance's step for its write of `d` at `c + o` over `h`: the write's records through the
route map. -/
def writeStep (env : Env) (b : Nat) (p : SegPlan) (st : Stuck) (pubIo : List (BitVec 64))
    (h : Mem) (c : Expr) (o : Nat) (d : Data) : Step Nat :=
  ⟨[], (writeRecs p.spec.shape (h, c, o, d)).map fun r => (memRoute env b p st pubIo r.1, 0, memRoute env b p st pubIo r.2),
    mw (env.comap (b + ·)) h, mw (env.comap (b + ·)) (.write h c o d)⟩

/-- An instance's read steps of the memory `h`: its records' reads, then its range requests' steps. -/
def readsOf (env : Env) (p : SegPlan) (pubIo : List (BitVec 64)) (rv : Nat → Nat → Nat) (h : Mem) :
    List (Step Nat) :=
  readsAt env p pubIo h ++ reqsAt env p pubIo rv h

/-- An instance's steps up to the memory `h`: those of the memory beneath, the write, then the
reads of `h` (`readsOf`). -/
def slotsOf (env : Env) (b : Nat) (p : SegPlan) (st : Stuck) (pubIo : List (BitVec 64)) (rv : Nat → Nat → Nat) :
    Mem → List (Step Nat)
  | .write h c o d => slotsOf env b p st pubIo rv h ++
      writeStep env b p st pubIo h c o d :: readsOf (env.comap (b + ·)) p pubIo rv (.write h c o d)
  | .zero => readsOf (env.comap (b + ·)) p pubIo rv .zero
  | .entry e => readsOf (env.comap (b + ·)) p pubIo rv (.entry e)
  | .copy h c s o l => readsOf (env.comap (b + ·)) p pubIo rv (.copy h c s o l)

/-- **An instance's accesses as the table's steps**: an empty step at its entry memory, then its
reads and writes in program order (`slotsOf` its cut memory), or, where it ends the frame, its
reads of its entry memory. `rv j A` is the word the table reads at the aligned word `A` of the
instance's range request `j` (the table's own word, as the word a write reads before it). -/
def instSteps (env : Env) (b : Nat) (p : SegPlan) (pubIo : List (BitVec 64)) (rv : Nat → Nat → Nat) :
    List (Step Nat) :=
  ⟨[], [], mw (env.comap (b + ·)) (.entry 0), mw (env.comap (b + ·)) (.entry 0)⟩ ::
    match p.cut with
    | some st => slotsOf env b p st pubIo rv st.state.mem
    | none => readsOf (env.comap (b + ·)) p pubIo rv (.entry 0)

/-- The memory an instance leaves: its cut memory, or its entry memory where it ends the frame. -/
def instOut (p : SegPlan) : Mem := match p.cut with
  | some st => st.state.mem
  | none => .entry 0

/-- Steps without writes at one memory `F` meet their obligations from `F` and leave `F`. -/
theorem obl_const {pre : Prop} {F : Nat → Nat} : ∀ (l : List (Step Nat)) (M : Nat → Nat),
    (∀ s ∈ l, s.writes = [] ∧ s.E = F ∧ s.C = F) → (∀ A, A % 32 = 0 → M A = F A) →
    Obl pre M l ∧ ∀ A, A % 32 = 0 → lastC M l A = F A
  | [], _, _, hM => ⟨trivial, hM⟩
  | s :: l, M, hl, hM => by
    obtain ⟨hw, hE, hC⟩ := hl s List.mem_cons_self
    have ih := obl_const (pre := pre ∧ ReadsOk s) l s.C (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      (fun A _ => by rw [hC])
    refine ⟨⟨fun A hA => by rw [hE, hM A hA], fun _ _ => ⟨fun A r v h => ?_, fun A _ _ => by rw [hE, hC]⟩, ih.1⟩, ih.2⟩
    rw [hw] at h; cases h

theorem readsOf_const (env : Env) (p : SegPlan) (pubIo : List (BitVec 64)) (rv : Nat → Nat → Nat) (h : Mem) :
    ∀ s ∈ readsOf env p pubIo rv h, s.writes = [] ∧ s.E = mw env h ∧ s.C = mw env h := by
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hs
    split at hj
    · split at hj
      · cases hj; exact ⟨rfl, rfl, rfl⟩
      · cases hj
    · cases hj
  · exact reqsAt_const env p pubIo rv h s hs

theorem readsAt_const (env : Env) (p : SegPlan) (pubIo : List (BitVec 64)) (h : Mem) :
    ∀ s ∈ readsAt env p pubIo h, s.writes = [] ∧ s.E = mw env h ∧ s.C = mw env h := by
  intro s hs
  obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hs
  split at hj
  · split at hj
    · cases hj; exact ⟨rfl, rfl, rfl⟩
    · cases hj
  · cases hj

theorem mem_readsAt (env : Env) (p : SegPlan) (pubIo : List (BitVec 64)) {j : Nat} {h be d}
    (hj : p.spec.plan.mems[j]? = some (h, be, d)) :
    (⟨[(pubNat pubIo (p.spec.nmb + j), pubNat pubIo (p.spec.nmb + p.spec.nm + j))], [], mw env h, mw env h⟩ :
      Step Nat) ∈ readsAt env p pubIo h := by
  have hjl : j < p.spec.nm := (List.getElem?_eq_some_iff.1 hj).1
  refine List.mem_filterMap.2 ⟨j, List.mem_range.2 hjl, ?_⟩
  simp only [hj, Mem.beqP_eq, decide_true, if_true]

theorem readsOf_sub (env : Env) (b : Nat) (p : SegPlan) (st : Stuck) (pubIo : List (BitVec 64)) (rv : Nat → Nat → Nat) :
    ∀ {h g : Mem}, g ∈ memPrefixes h → ∀ s ∈ readsOf (env.comap (b + ·)) p pubIo rv g, s ∈ slotsOf env b p st pubIo rv h
  | .write h c o d, g, hg, s, hs => by
    rcases List.mem_append.1 hg with hg | hg
    · exact List.mem_append_left _ (readsOf_sub env b p st pubIo rv hg s hs)
    · rw [List.mem_singleton] at hg; subst hg
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hs)
  | .zero, g, hg, s, hs => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; exact hs
  | .entry _, g, hg, s, hs => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; exact hs
  | .copy _ _ _ _ _, g, hg, s, hs => by rw [memPrefixes, List.mem_singleton] at hg; subst hg; exact hs

/-- The records and requests an instance's reads up to `h` make right: those of memories at most as
deep as `h` (the requests' answers through the Keccak sponge's statement `hk`). -/
theorem slots_reads {env : Env} {b : Nat} {p : SegPlan} {st : Stuck} {pubIo : List (BitVec 64)}
    {rv : Nat → Nat → Nat} (hk : KeccakReqs p pubIo rv)
    (hr : recsOk p.spec st.state.mem = true) {h : Mem} (hh : h ∈ memPrefixes st.state.mem)
    (hreads : ∀ s ∈ slotsOf env b p st pubIo rv h, ReadsOk s) :
    MemsHoldTo p.spec pubIo (env.comap (b + ·)) h.depth ∧ ReqsHoldTo p.spec pubIo (env.comap (b + ·)) h.depth := by
  obtain ⟨hr1, hr2⟩ := Eq.mp (Bool.and_eq_true _ _) hr
  refine ⟨fun j h' be d hj hd ha => ?_, fun j h' x l hj hd => ?_⟩
  · have hx := List.all_eq_true.1 hr1 _ (List.mem_of_getElem? hj)
    simp only at hx
    split at hx
    · rename_i g hg
      rw [Mem.beqP_eq, decide_eq_true_eq] at hx
      subst hx
      have hg' : (memPrefixes h)[g.depth]? = some g := by rw [← prefixes_get hh g.depth hd]; exact hg
      have hmem := readsOf_sub env b p st pubIo rv (List.mem_of_getElem? hg') _
        (List.mem_append_left _ (mem_readsAt _ p pubIo hj))
      exact hreads _ hmem _ _ List.mem_cons_self ha
    · cases hx
  · have hx := List.all_eq_true.1 hr2 _ (List.mem_of_getElem? hj)
    simp only at hx
    split at hx
    · rename_i g hg
      rw [Mem.beqP_eq, decide_eq_true_eq] at hx
      subst hx
      have hg' : (memPrefixes h)[g.depth]? = some g := by rw [← prefixes_get hh g.depth hd]; exact hg
      have hmem := readsOf_sub env b p st pubIo rv (List.mem_of_getElem? hg') _
        (List.mem_append_right _ (mem_reqsAt _ p pubIo rv hj))
      exact req_answer hk hj (hreads _ hmem)
    · cases hx

/-- **One write's step meets its obligation**: with the reads of the memories at most as deep as
`h` right, the write's records are at aligned addresses with the memory's words after it, and
every other aligned word is the word beneath. -/
theorem writeStep_ok {feats : List Feature} {code : ByteArray} {start : Nat} {ex : Extent} {sp : MemShape} {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (hsat : (segPath feats code start ex sp).Sat pubIo w)
    {p : SegPlan} (hp : segPlan feats code start ex sp = some p) {st : Stuck} (hc : p.cut = some st)
    (b : Nat) (env : Env) (hrest : KeyRest p.spec pubIo (env.comap (b + ·)))
    {h : Mem} {c : Expr} {o : Nat} {d : Data} (hh : Mem.write h c o d ∈ memPrefixes st.state.mem)
    (hm : MemsHoldTo p.spec pubIo (env.comap (b + ·)) h.depth ∧ ReqsHoldTo p.spec pubIo (env.comap (b + ·)) h.depth) :
    WritesOk (writeStep env b p st pubIo h c o d) := by
  obtain ⟨-, -, ⟨-, hbs, -⟩, -, -, hcut⟩ := segPlan_spec hp
  rw [hc] at hcut
  obtain ⟨-, -, -, -, ⟨hmb, hsp⟩, ⟨hok, -⟩⟩ := hcut
  obtain ⟨p', hp', hall⟩ := segKey_staged hsat
  rw [hp, Option.some.injEq] at hp'
  subst hp'
  obtain ⟨hout, hbase⟩ := hall (env.comap (b + ·)) hrest h.depth hm.1 hm.2
  have hw := mem_memWrites hh
  -- the base: zero, or below 2^128 with its offset in the shape
  have hcb0 : d.size = 0 ∨ isZeroBase c = true ∨
      ((c.eval (env.comap (b + ·))).toNat % 32 = p.spec.shape.off c ∧ (c.eval (env.comap (b + ·))).toNat < 2 ^ 128) := by
    by_cases hd : d.size = 0
    · exact .inl hd
    cases hz : isZeroBase c
    · right; right
      have hcm : c ∈ memBases st.state.mem := memBases_mono_prefix hh (mem_memBases_self c o d h hd hz)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hcm
      refine hbase j (minStage (memBasesS st.state.mem) c) c ?_ ?_ (by rw [hbs, hmb]; exact hj)
      · rw [hsp]; show (baseStg st.state.mem)[j]? = _; unfold baseStg; rw [List.getElem?_map, hj]; rfl
      · refine minStage_le (List.mem_filterMap.2 ⟨(h, c, o, d), hw, ?_⟩)
        simp [hd, hz]
    · exact .inr (.inl rfl)
  have hcb : d.size = 0 ∨ isZeroBase (wBase p.spec.shape c) = true ∨
      ((((wBase p.spec.shape c).eval (env.comap (b + ·))).toNat % 32 = 0 ∧
        ((wBase p.spec.shape c).eval (env.comap (b + ·))).toNat < 2 ^ 128)) := by
    rcases hcb0 with h0 | h0 | h0
    · exact .inl h0
    · exact .inr (.inl ((wBase_eval (env := env.comap (b + ·)) (sp := p.spec.shape) (.inl h0)).2.2.2 h0))
    · obtain ⟨-, h1, h2, -⟩ := wBase_eval (env := env.comap (b + ·)) (.inr h0)
      exact .inr (.inr ⟨h1, h2⟩)
  have hD : ∀ D ∈ wDs p.spec.shape c o d, D + 32 < 2 ^ 127 := by
    unfold cutOk at hok
    rw [Bool.and_eq_true, List.all_eq_true] at hok
    intro D hD
    have := List.all_eq_true.1 (hok.2 _ hw) D hD
    simpa using this
  have hrec : ∀ A r v, (A, r, v) ∈ (writeStep env b p st pubIo h c o d).writes → ∃ D ∈ wDs p.spec.shape c o d,
      A = ((wBase p.spec.shape c).eval (env.comap (b + ·))).toNat + D ∧
      v = (memWord (env.comap (b + ·)) (.write h c o d) A).toNat := by
    intro A r v hm'
    obtain ⟨⟨e1, e2⟩, hr, he⟩ := List.mem_map.1 hm'
    obtain ⟨D, hDm, hrD⟩ := List.mem_map.1 hr
    simp only [Prod.mk.injEq] at hrD he
    obtain ⟨rfl, rfl⟩ := hrD
    obtain ⟨hA, -, hv⟩ := he
    have hf1 : addrWord (wBase p.spec.shape c) D ∈ memFlat p.spec.shape st.state.mem :=
      List.mem_flatMap.2 ⟨_, List.mem_flatMap.2 ⟨_, hw, List.mem_map.2 ⟨D, hDm, rfl⟩⟩, List.mem_cons_self⟩
    have hf2 : recWord (wMem (h, c, o, d)) (wBase p.spec.shape c) D ∈ memFlat p.spec.shape st.state.mem :=
      List.mem_flatMap.2 ⟨_, List.mem_flatMap.2 ⟨_, hw, List.mem_map.2 ⟨D, hDm, rfl⟩⟩,
        List.mem_cons_of_mem _ List.mem_cons_self⟩
    have hs1 : minStage (memFlatS p.spec.shape st.state.mem) (addrWord (wBase p.spec.shape c) D) ≤ h.depth :=
      minStage_le (List.mem_flatMap.2 ⟨_, hw, List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨D, hDm, rfl⟩,
        List.mem_cons_self⟩⟩)
    have hs2 : minStage (memFlatS p.spec.shape st.state.mem) (recWord (wMem (h, c, o, d)) (wBase p.spec.shape c) D) ≤ h.depth :=
      minStage_le (List.mem_flatMap.2 ⟨_, hw, List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨D, hDm, rfl⟩,
        List.mem_cons_of_mem _ List.mem_cons_self⟩⟩)
    rw [memRoute_staged hp hc hout hf1 hs1] at hA
    rw [memRoute_staged hp hc hout hf2 hs2, recWord_eval] at hv
    have hA' : A = ((wBase p.spec.shape c).eval (env.comap (b + ·))).toNat + D := by
      rw [← hA]
      refine addrWord_eval _ _ _ ?_ (by have := hD D hDm; omega)
      rcases hcb with hz | hz | hz
      · exact absurd hz (wDs_size hDm)
      · exact .inl hz
      · exact .inr hz.2
    exact ⟨D, hDm, hA', by rw [← hv, hA']; rfl⟩
  refine ⟨fun A r v hm' => ?_, fun A hA hno => ?_⟩
  · obtain ⟨D, hDm, rfl, rfl⟩ := hrec A r v hm'
    refine ⟨?_, rfl⟩
    have := wDs_mod hDm
    rcases hcb with hz | hz | hz
    · exact absurd hz (wDs_size hDm)
    · rw [isZeroBase_eval hz]; omega
    · omega
  · show (memWord _ _ A).toNat = (memWord _ _ A).toNat
    rw [write_wwords _ p.spec.shape h c o d hcb0 A hA]
    intro D hDm he
    apply hno 0 (memRoute env b p st pubIo (recWord (wMem (h, c, o, d)) (wBase p.spec.shape c) D))
    refine List.mem_map.2 ⟨(addrWord (wBase p.spec.shape c) D, recWord (wMem (h, c, o, d)) (wBase p.spec.shape c) D), List.mem_map.2 ⟨D, hDm, rfl⟩, ?_⟩
    have hf1 : addrWord (wBase p.spec.shape c) D ∈ memFlat p.spec.shape st.state.mem :=
      List.mem_flatMap.2 ⟨_, List.mem_flatMap.2 ⟨_, hw, List.mem_map.2 ⟨D, hDm, rfl⟩⟩, List.mem_cons_self⟩
    have hs1 : minStage (memFlatS p.spec.shape st.state.mem) (addrWord (wBase p.spec.shape c) D) ≤ h.depth :=
      minStage_le (List.mem_flatMap.2 ⟨_, hw, List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨D, hDm, rfl⟩,
        List.mem_cons_self⟩⟩)
    simp only [Prod.mk.injEq, and_true]
    rw [memRoute_staged hp hc hout hf1 hs1, addrWord_eval _ _ _ ?_ (by have := hD D hDm; omega), he]
    rcases hcb with hz | hz | hz
    · exact absurd hz (wDs_size hDm)
    · exact .inl hz
    · exact .inr hz.2

/-- **An instance's steps up to a prefix of its cut memory meet their obligations** from any memory
that is its entry memory, and leave that prefix. -/
theorem slots_obl {feats : List Feature} {code : ByteArray} {start : Nat} {ex : Extent} {sp : MemShape} {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (hsat : (segPath feats code start ex sp).Sat pubIo w)
    {p : SegPlan} (hp : segPlan feats code start ex sp = some p) {st : Stuck} (hc : p.cut = some st)
    (b : Nat) (env : Env) (hrest : KeyRest p.spec pubIo (env.comap (b + ·)))
    {rv : Nat → Nat → Nat} (hk : KeccakReqs p pubIo rv) :
    ∀ (h : Mem), h ∈ memPrefixes st.state.mem → ∀ (pre : Prop) (M : Nat → Nat),
      (∀ A, A % 32 = 0 → M A = mw (env.comap (b + ·)) (.entry 0) A) →
      Obl pre M (slotsOf env b p st pubIo rv h) ∧
        ∀ A, A % 32 = 0 → lastC M (slotsOf env b p st pubIo rv h) A = mw (env.comap (b + ·)) h A
  | .write h c o d, hh, pre, M, hM => by
    have hh0 : h ∈ memPrefixes st.state.mem :=
      mem_prefixes_trans hh (List.mem_append_left _ (self_mem_prefixes h))
    obtain ⟨ih1, ih2⟩ := slots_obl hsat hp hc b env hrest hk h hh0 pre M hM
    have hrd := obl_const (pre := ((pre ∧ ∀ s ∈ slotsOf env b p st pubIo rv h, ReadsOk s) ∧
        ReadsOk (writeStep env b p st pubIo h c o d)))
      (readsOf (env.comap (b + ·)) p pubIo rv (.write h c o d)) (writeStep env b p st pubIo h c o d).C
      (readsOf_const _ p pubIo rv _) (fun _ _ => rfl)
    refine ⟨Obl.append ih1 ⟨fun A hA => (ih2 A hA).symm, fun hpre _ => ?_, hrd.1⟩, fun A hA => ?_⟩
    · obtain ⟨hcut⟩ := segPlan_spec hp
      have hr : recsOk p.spec st.state.mem = true := by
        obtain ⟨-, -, -, -, -, hcut⟩ := segPlan_spec hp
        rw [hc] at hcut; exact hcut.2.2.2.2.2.2
      exact writeStep_ok hsat hp hc b env hrest hh (slots_reads hk hr hh0 hpre.2)
    · show lastC M (slotsOf env b p st pubIo rv h ++ _ :: _) A = _
      rw [FrameMem.lastC_append]
      exact hrd.2 A hA
  | .zero, hh, pre, M, hM => by
    have := root_of_mem hh (fun _ _ _ _ h => by cases h)
    obtain ⟨-, -, -, -, -, hcut⟩ := segPlan_spec hp
    rw [hc] at hcut
    have hroot := hcut.2.2.2.2.2.1
    unfold cutOk at hroot
    rw [Bool.and_eq_true, decide_eq_true_eq] at hroot
    rw [hroot.1] at this; cases this
  | .copy _ _ _ _ _, hh, pre, M, hM => by
    have := root_of_mem hh (fun _ _ _ _ h => by cases h)
    obtain ⟨-, -, -, -, -, hcut⟩ := segPlan_spec hp
    rw [hc] at hcut
    have hroot := hcut.2.2.2.2.2.1
    unfold cutOk at hroot
    rw [Bool.and_eq_true, decide_eq_true_eq] at hroot
    rw [hroot.1] at this; cases this
  | .entry e, hh, pre, M, hM => by
    have := root_of_mem hh (fun _ _ _ _ h => by cases h)
    obtain ⟨-, -, -, -, -, hcut⟩ := segPlan_spec hp
    rw [hc] at hcut
    have hroot := hcut.2.2.2.2.2.1
    unfold cutOk at hroot
    rw [Bool.and_eq_true, decide_eq_true_eq] at hroot
    rw [hroot.1] at this
    cases this
    exact obl_const _ M (readsOf_const _ p pubIo rv _) hM

/-- **One instance's steps meet their obligations** from any memory that is its entry memory, leave
the memory it hands on (`instOut`), and with every read right satisfy `MemsHold`. -/
theorem inst_obl {feats : List Feature} {code : ByteArray} {start : Nat} {ex : Extent} {sp : MemShape} {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (hsat : (segPath feats code start ex sp).Sat pubIo w)
    {p : SegPlan} (hp : segPlan feats code start ex sp = some p)
    (b : Nat) (env : Env) (hrest : KeyRest p.spec pubIo (env.comap (b + ·)))
    {rv : Nat → Nat → Nat} (hk : KeccakReqs p pubIo rv) (pre : Prop) (M : Nat → Nat)
    (hM : ∀ A, A % 32 = 0 → M A = mw (env.comap (b + ·)) (.entry 0) A) :
    Obl pre M (instSteps env b p pubIo rv) ∧
      (∀ A, A % 32 = 0 → lastC M (instSteps env b p pubIo rv) A = mw (env.comap (b + ·)) (instOut p) A) ∧
      ((∀ s ∈ instSteps env b p pubIo rv, ReadsOk s) →
        MemsHold p.spec pubIo (env.comap (b + ·)) ∧ ReqsHold p.spec pubIo (env.comap (b + ·))) := by
  obtain ⟨-, -, -, -, -, hcut⟩ := segPlan_spec hp
  unfold instSteps instOut
  cases hc : p.cut with
  | some st =>
    rw [hc] at hcut
    have hr := hcut.2.2.2.2.2.2
    have hs := slots_obl hsat hp hc b env hrest hk st.state.mem (self_mem_prefixes _) (pre ∧ ReadsOk (⟨[], [], mw (env.comap (b + ·)) (.entry 0), mw (env.comap (b + ·)) (.entry 0)⟩ : Step Nat)) _
      (fun _ _ => rfl)
    refine ⟨⟨fun A hA => (hM A hA).symm, fun _ _ => ⟨fun A r v h => (by cases h), fun _ _ _ => rfl⟩, hs.1⟩,
      hs.2, fun hall => ?_⟩
    obtain ⟨hm, hq⟩ := slots_reads hk hr (self_mem_prefixes _) (fun s hs' => hall s (List.mem_cons_of_mem _ hs'))
    obtain ⟨hr1, hr2⟩ := Eq.mp (Bool.and_eq_true _ _) hr
    have hdep : ∀ g : Mem, (∃ g', (memPrefixes st.state.mem)[g.depth]? = some g') → g.depth ≤ st.state.mem.depth := by
      intro g ⟨g', hg⟩
      have := (List.getElem?_eq_some_iff.1 hg).1
      rw [length_prefixes] at this; omega
    refine ⟨fun j h' be d hj ha => hm j h' be d hj ?_ ha, fun j h' x l hj => hq j h' x l hj ?_⟩
    · have hx := List.all_eq_true.1 hr1 _ (List.mem_of_getElem? hj)
      simp only at hx
      split at hx
      · rename_i g hg; exact hdep _ ⟨g, hg⟩
      · cases hx
    · have hx := List.all_eq_true.1 hr2 _ (List.mem_of_getElem? hj)
      simp only at hx
      split at hx
      · rename_i g hg; exact hdep _ ⟨g, hg⟩
      · cases hx
  | none =>
    rw [hc] at hcut
    have hsn := hcut.2.2
    obtain ⟨hsn1, hsn2⟩ := Eq.mp (Bool.and_eq_true _ _) hsn
    have hs := obl_const (pre := pre ∧ ReadsOk ⟨[], [], mw (env.comap (b + ·)) (.entry 0), mw (env.comap (b + ·)) (.entry 0)⟩)
      (readsOf (env.comap (b + ·)) p pubIo rv (.entry 0)) _ (readsOf_const _ p pubIo rv _) (fun _ _ => rfl)
    refine ⟨⟨fun A hA => (hM A hA).symm, fun _ _ => ⟨fun A r v h => (by cases h), fun _ _ _ => rfl⟩, hs.1⟩,
      hs.2, fun hall => ⟨fun j h' be d hj ha => ?_, fun j h' x l hj => ?_⟩⟩
    · have hx := List.all_eq_true.1 hsn1 _ (List.mem_of_getElem? hj)
      simp only [Mem.beqP_eq, decide_eq_true_eq] at hx
      subst hx
      exact hall _ (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_readsAt _ p pubIo hj))) _ _
        List.mem_cons_self ha
    · have hx := List.all_eq_true.1 hsn2 _ (List.mem_of_getElem? hj)
      simp only [Mem.beqP_eq, decide_eq_true_eq] at hx
      subst hx
      exact req_answer hk hj (hall _ (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_reqsAt _ p pubIo rv hj))))

/-! ## The frame -/

/-- A step with the table's words read before its writes set to zero. -/
def stripStep (s : Step Nat) : Step Nat := { s with writes := s.writes.map fun r => (r.1, 0, r.2.2) }

theorem writesOk_strip {s : Step Nat} (h : WritesOk (stripStep s)) : WritesOk s := by
  refine ⟨fun A r v hm => h.1 A 0 v (List.mem_map.2 ⟨(A, r, v), hm, rfl⟩), fun A hA hno => h.2 A hA ?_⟩
  intro r v hm
  obtain ⟨⟨A', r', v'⟩, hm', he⟩ := List.mem_map.1 hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl⟩ := he
  exact hno r' v' hm'

theorem obl_strip {pre : Prop} : ∀ {M : Nat → Nat} {l : List (Step Nat)}, Obl pre M (l.map stripStep) → Obl pre M l
  | _, [], _ => trivial
  | _, _ :: _, ⟨h1, h2, h3⟩ => ⟨h1, fun hp hr => writesOk_strip (h2 hp hr), obl_strip h3⟩

theorem obl_of_strip {pre : Prop} {l l' : List (Step Nat)} {M : Nat → Nat} (he : l.map stripStep = l'.map stripStep)
    (h : Obl pre M l') : Obl pre M l := by
  refine obl_strip (he ▸ ?_)
  clear he
  induction l' generalizing pre M with
  | nil => trivial
  | cons s l' ih =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, fun hp hr => ⟨?_, ?_⟩, ih h3⟩
    · intro A r v hm
      obtain ⟨⟨A', r', v'⟩, hm', he⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -, rfl⟩ := he
      exact (h2 hp hr).1 A' r' v' hm'
    · intro A hA hno
      refine (h2 hp hr).2 A hA fun r v hm => ?_
      exact hno 0 v (List.mem_map.2 ⟨(A, r, v), hm, rfl⟩)

/-- **The frame's table discharges every instance's memory records.** For accepted instances `ss`
(each a stage and its template's plan) of a frame that runs `code`, whose snapshots are linked as
`SegChain.Link.mem` states (each next snapshot the memory at the cut, `hlink`) and whose first
snapshot is empty (`h0`): if the frame's table steps are the instances' steps (`instSteps`: each
instance's reads and writes in program order, its records as the receiver reads them through the
route map) up to the table's own words read before each write (`hsteps`), and the table is valid
over them (`hv`; other frames' accesses on other keys, `hother`; zero initial entries for the
frame's keys or none, `hinit`), then every instance whose public words pass the receiver's other
checks (`hrest`) satisfies `KeyHyp`.

Who discharges the hypotheses: `hacc` and `hplan` the instances' proofs and the receiver's key
derivation; `hlink` and `h0` the frame's snapshots, as `SegChain` and `segStmt` state them; `hrest`
the links, call data and storage checks of each instance; `hk` the Keccak coprocessor over each
request step's words `rv` (the table's own words at the request's aligned words); `hsteps` the receiver, which builds the
table's records from the instances' public words and route maps, in this order; `hv` the table's
proof (`SlabMemory.MemLayout.holds_of_sat`), `hother` the frame index in the table's keys, `hinit`
the table's zero cells. -/
theorem chain_mems {feats : List Feature} {code : ByteArray} {env : Env}
    (ss : List (Stage × SegPlan))
    (hacc : ∀ x ∈ ss, ∃ w, (segPath feats code x.1.start x.1.ext x.1.shape).Sat x.1.pubIo w)
    (hplan : ∀ x ∈ ss, segPlan feats code x.1.start x.1.ext x.1.shape = some x.2)
    (hlink : ∀ i (h : i + 1 < ss.length), ∃ st, ss[i].2.cut = some st ∧
      env.mem ss[i + 1].1.base = st.state.mem.byte (env.comap (ss[i].1.base + ·)))
    (h0 : ∀ h : 0 < ss.length, env.mem ss[0].1.base = fun _ => 0)
    (hrest : ∀ x ∈ ss, KeyRest x.2.spec x.1.pubIo (env.comap (x.1.base + ·)))
    (rv : Stage × SegPlan → Nat → Nat → Nat) (hk : ∀ x ∈ ss, KeccakReqs x.2 x.1.pubIo (rv x))
    {K : Type} [DecidableEq K] (key : Nat → K) (hkey : Function.Injective key)
    (steps : List (Step Nat))
    (hsteps : steps.map stripStep = (ss.flatMap fun x => instSteps env x.1.base x.2 x.1.pubIo (rv x)).map stripStep)
    {init fin : List (K × Nat)} {t0 : Nat} {other : List (Dsig.Piop.MemCheck.Access K Nat)}
    (hv : Dsig.Piop.MemCheck.Valid init (FrameMem.accs t0 (FrameMem.frameOps key steps) ++ other) fin)
    (hother : ∀ a ∈ other, ∀ A, a.key ≠ key A)
    (hinit : ∀ A, Dsig.Piop.MemCheck.lookup init (key A) = none ∨
      Dsig.Piop.MemCheck.lookup init (key A) = some 0) :
    ∀ x ∈ ss, KeyHyp x.2.spec x.1.pubIo (env.comap (x.1.base + ·)) := by
  -- the obligations over the instances, from a memory that is the first instance's entry memory
  have hobl : ∀ (l : List (Stage × SegPlan)) (pre : Prop) (M : Nat → Nat), (∀ x ∈ l, x ∈ ss) →
      (∀ i (h : i + 1 < l.length), ∃ st, l[i].2.cut = some st ∧
        env.mem l[i + 1].1.base = st.state.mem.byte (env.comap (l[i].1.base + ·))) →
      (∀ h : 0 < l.length, ∀ A, A % 32 = 0 → M A = mw (env.comap (l[0].1.base + ·)) (.entry 0) A) →
      Obl pre M (l.flatMap fun x => instSteps env x.1.base x.2 x.1.pubIo (rv x)) := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _; trivial
    | cons x l ih =>
      intro pre M hsub hl hM
      have hx := hsub x List.mem_cons_self
      obtain ⟨w, hsat⟩ := hacc x hx
      have hi := inst_obl hsat (hplan x hx) x.1.base env (hrest x hx) (hk x hx) pre M (hM (by simp))
      rw [List.flatMap_cons]
      refine Obl.append hi.1 (ih _ _ (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
        (fun i h => hl (i + 1) (by simp; omega)) fun h A hA => ?_)
      obtain ⟨st, hc, hm⟩ := hl 0 (by simp; omega)
      rw [hi.2.1 A hA]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hc hm
      unfold mw instOut
      rw [hc]
      show (memWord _ _ A).toNat = (memWord _ _ A).toNat
      rw [memWord_entry_of (env' := env.comap (l[0].1.base + ·)) (h := st.state.mem)
        (by show env.mem (l[0].1.base + 0) = _; rw [Nat.add_zero, hm])]
  have hall := hobl ss True (fun _ => 0) (fun _ h => h) hlink (fun h A _ => by
    show 0 = (memWord _ _ A).toNat
    rw [memWord_entry_zero (by show env.mem (ss[0].1.base + 0) = _; rw [Nat.add_zero, h0 h])])
  have hreads := FrameMem.frame_reads key hkey 0 steps hv hother hinit (obl_of_strip hsteps hall)
  intro x hx
  obtain ⟨w, hsat⟩ := hacc x hx
  have hmq := (inst_obl hsat (hplan x hx) x.1.base env (hrest x hx) (hk x hx) True _ (fun _ _ => rfl)).2.2 ?_
  · exact (hrest x hx).hyp hmq.1 hmq.2
  · intro s hs
    have hs' : stripStep s ∈ steps.map stripStep := by
      rw [hsteps]; exact List.mem_map.2 ⟨s, List.mem_flatMap.2 ⟨x, hx, hs⟩, rfl⟩
    obtain ⟨t, ht, he⟩ := List.mem_map.1 hs'
    have := hreads t ht
    intro A v hm hA
    have e1 : t.reads = s.reads := by have h' := congrArg (fun x : Step Nat => x.reads) he; exact h'
    have e2 : t.E = s.E := by have h' := congrArg (fun x : Step Nat => x.E) he; exact h'
    rw [← e2]; exact this A v (e1 ▸ hm) hA

#assert_std_axioms write_words memRoute_staged slots_reads writeStep_ok slots_obl inst_obl chain_mems

end Dreggference.Evm.Seg
