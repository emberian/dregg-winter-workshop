-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SegChain
import Dreggference.Evm.FrameMem

/-!
# Memory between segment instances: the read/write table discharges every entry memory record

A frame run as basic-block instances (`SegChain`) reads each instance's entry memory as published
records (`KeyHyp.mems`, `MemsHold`) and hands the memory at each cut to the next instance's
snapshot (`Link.mem`). This module proves that the frame's read/write table discharges the records.

**The template's memory at its cut** (`memWord_cut`, `recWord_eval`, `addrWord_eval`): in every
environment where the write bases are multiples of 32 below `2^128` (`BasesOk`, which the
template's circuit checks: `memConds`, `basesOk_of_conds`), every record word is the cut memory's
word at the record's address, which is a multiple of 32, and at every aligned word that no record
address is, the cut memory is the entry memory (`memRoot`, which `cutOk` makes the entry memory).

**One instance** (`stage_writes`): an accepted instance whose aligned entry records are its
snapshot's words publishes its write records, as the receiver reads them through the route map
(`stageWrites`: literal, handed-in or published word), as the cut memory's words at aligned
addresses, and leaves every other aligned word as its snapshot.

**The frame** (`chain_mems`): for accepted instances whose snapshots are linked as `Link.mem` says
and whose first snapshot is empty, a valid table over their records (each instance's entry reads,
then its writes, in program order: `FrameMem.frameOps`) gives every instance's `KeyHyp.mems`, so
every instance's `KeyHyp` follows from its other parts. The table's initial entries are zero for
the frame's keys (`FrameMem.frame_reads`).
-/

namespace Dreggference.Evm.Seg

open Jaune Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-! ## The template's memory at its cut -/

/-- The value of a word form: its base's value plus its displacement. -/
def formVal (env : Env) (f : Expr × Nat) : Nat := (f.1.eval env).toNat + f.2

/-- The write bases of a memory are multiples of 32 below `2^128`, each that is not zero of a
nonempty write. -/
def BasesOk (env : Env) : Mem → Prop
  | .write h c _ d => BasesOk env h ∧ (d.size ≠ 0 → isZeroBase c = false →
      (c.eval env).toNat % 32 = 0 ∧ (c.eval env).toNat < 2 ^ 128)
  | _ => True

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
  · exact List.mem_append_right _ (List.mem_singleton_self c)

theorem basesOk_of_mem (env : Env) : ∀ (h : Mem),
    (∀ c ∈ memBases h, (c.eval env).toNat % 32 = 0 ∧ (c.eval env).toNat < 2 ^ 128) → BasesOk env h
  | .zero, _ => trivial
  | .entry _, _ => trivial
  | .write h c o d, hb =>
    ⟨basesOk_of_mem env h fun x hx => hb x (mem_memBases_mono c o d h hx),
      fun hd hz => hb c (mem_memBases_self c o d h hd hz)⟩

/-- **The circuit's conditions give the bases.** -/
theorem basesOk_of_conds (env : Env) (h : Mem) (hc : CondsHold env (memConds h)) : BasesOk env h := by
  refine basesOk_of_mem env h fun c hm => ?_
  have h1 := hc (.op2 .and (.lit 31) c, false) (List.mem_flatMap.2 ⟨c, hm, by simp⟩)
  have h2 := hc (.op2 .lt c (.lit (2 ^ 128)), true) (List.mem_flatMap.2 ⟨c, hm, by simp⟩)
  simp only [Expr.eval, Op2.fn] at h1
  have h1' : U256.and (Nat.toU256 31) (c.eval env) = 0 := Classical.not_not.1 (of_decide_eq_false h1)
  rw [show (Expr.op2 .lt c (.lit (2 ^ 128))).eval env = U256.ltCheck (c.eval env) (Nat.toU256 (2 ^ 128)) from rfl,
    ltCheck_ne_zero, lit_toNat, decide_eq_true_eq] at h2
  have e := congrArg U256.toNat h1'
  rw [U256.toNat_and, lit_toNat, show (31 : Nat) % W = 2 ^ 5 - 1 from rfl, Nat.and_comm,
    Nat.and_two_pow_sub_one_eq_mod] at e
  rw [U256.toNat_zero] at e
  rw [show (2 ^ 128 : Nat) % W = 2 ^ 128 from Nat.mod_eq_of_lt (by unfold W; omega)] at h2
  exact ⟨e, h2⟩

theorem mem_addForms {c : Expr} : ∀ {l : List (Expr × Nat)} {ds : List Nat} {f : Expr × Nat},
    f ∈ addForms c l ds → f ∈ l ∨ (f.1 = c ∧ f.2 ∈ ds)
  | l, [], f, h => .inl h
  | l, D :: ds, f, h => by
    unfold addForms at h
    simp only [List.foldl_cons] at h
    rcases mem_addForms (l := if l.any (fun f => f.1.beqP c && f.2 == D) then l else l ++ [(c, D)]) h with h | h
    · split at h
      · exact .inl h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · rw [List.mem_singleton] at h; subst h; exact .inr ⟨rfl, List.mem_cons_self⟩
    · exact .inr ⟨h.1, List.mem_cons_of_mem _ h.2⟩

theorem addForms_mono (c : Expr) : ∀ (l : List (Expr × Nat)) (ds : List Nat), l ⊆ addForms c l ds
  | l, [] => List.Subset.refl _
  | l, D :: ds => by
    unfold addForms
    simp only [List.foldl_cons]
    refine List.Subset.trans ?_ (addForms_mono c _ ds)
    split
    · exact List.Subset.refl _
    · exact List.subset_append_left _ _

theorem mem_addForms_self (c : Expr) : ∀ (l : List (Expr × Nat)) (ds : List Nat) (D : Nat), D ∈ ds →
    ∃ f ∈ addForms c l ds, f.1 = c ∧ f.2 = D
  | l, [], D, h => by cases h
  | l, D' :: ds, D, h => by
    unfold addForms
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · split
      · rename_i hany
        obtain ⟨f, hf, he⟩ := List.any_eq_true.1 hany
        simp only [Bool.and_eq_true, Expr.beqP_eq, decide_eq_true_eq, beq_iff_eq] at he
        exact ⟨f, addForms_mono c _ ds hf, he⟩
      · exact ⟨(c, D), addForms_mono c _ ds (List.mem_append_right _ (List.mem_singleton_self _)), rfl, rfl⟩
    · exact mem_addForms_self c _ ds D h

/-- Every form of a memory's writes: a zero base or one the bases fix, an aligned displacement. -/
theorem memForms_ok (env : Env) : ∀ (h : Mem), BasesOk env h → ∀ f ∈ memForms h,
    (isZeroBase f.1 = true ∨ ((f.1.eval env).toNat % 32 = 0 ∧ (f.1.eval env).toNat < 2 ^ 128)) ∧ f.2 % 32 = 0
  | .zero, _, _, h => by cases h
  | .entry _, _, _, h => by cases h
  | .write h c o d, hb, f, hf => by
    rcases mem_addForms hf with hf | ⟨h1, h2⟩
    · exact memForms_ok env h hb.1 f hf
    · unfold winDs at h2
      split at h2
      · cases h2
      · rename_i hd
        obtain ⟨k, _, hk⟩ := List.mem_map.1 h2
        refine ⟨?_, by rw [← hk]; omega⟩
        rw [h1]
        cases hz : isZeroBase c
        · exact .inr (hb.2 hd hz)
        · exact .inl rfl

theorem memWord_write_empty (env : Env) (h : Mem) (c : Expr) (o : Nat) (d : Data) (hd : d.size = 0) (A : Nat) :
    memWord env (.write h c o d) A = memWord env h A := by
  unfold memWord memBytes
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Mem.byte, Data.length_bytes, hd]
  rw [if_neg (by omega)]

/-- **The cut memory is the entry memory away from the records.** At every aligned word that is
no form's value, the memory is the memory its writes are over. -/
theorem memWord_cut (env : Env) : ∀ (h : Mem), BasesOk env h → ∀ A, A % 32 = 0 →
    (∀ f ∈ memForms h, formVal env f ≠ A) → memWord env h A = memWord env (memRoot h) A
  | .zero, _, _, _, _ => rfl
  | .entry _, _, _, _, _ => rfl
  | .write h c o d, hb, A, hA, hne => by
    have hne' : ∀ f ∈ memForms h, formVal env f ≠ A :=
      fun f hf => hne f (addForms_mono c _ _ hf)
    simp only [memRoot]
    rw [← memWord_cut env h hb.1 A hA hne']
    by_cases hd : d.size = 0
    · exact memWord_write_empty env h c o d hd A
    · have hX : (c.eval env).toNat % 32 = 0 := by
        cases hz : isZeroBase c
        · exact (hb.2 hd hz).1
        · rw [isZeroBase_eval hz]
      rw [memWord_write env h c o d ((c.eval env).toNat + 32 * (o / 32)) (o % 32) A (by omega) (by omega)
        (by omega) hA, winFold_range, if_neg]
      intro ⟨k, hk, he⟩
      obtain ⟨f, hf, h1, h2⟩ := mem_addForms_self c (memForms h) (winDs o d) (32 * (o / 32) + 32 * k)
        (by unfold winDs; rw [if_neg hd]; exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
      exact hne f hf (by unfold formVal; rw [h1, h2]; omega)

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

/-! ## One instance -/

/-- The pub words of a cut's memory records: published word `k` of `pubWords 0 depth (memFlat ..)`,
output `2 (storage writes) + |pubWords of the stack| + k` of the plan. -/
def memPub (p : SegPlan) (st : Stuck) (pubIo : List (BitVec 64)) (k : Nat) : U256 :=
  Nat.toU256 (pubNat pubIo (p.spec.nb + 2 * p.spec.nl + 2 * p.path.allWrites.length +
    (pubWords 0 p.depth st.state.stack).length + k))

/-- A record word as the receiver reads it: its route's word (`Route.eval` at base `b`). -/
def memRoute (env : Env) (b : Nat) (p : SegPlan) (st : Stuck) (pubIo : List (BitVec 64)) (e : Expr) : Nat :=
  ((routeOf 0 p.depth (pubWords 0 p.depth (memFlat st.state.mem)) e).eval env b (memPub p st pubIo)).toNat

/-- **An instance's entry reads**: its published entry memory records (address, word). -/
def stageReads (p : SegPlan) (pubIo : List (BitVec 64)) : List (Nat × Nat) :=
  (List.range p.spec.nm).map fun j => (pubNat pubIo (p.spec.nmb + j), pubNat pubIo (p.spec.nmb + p.spec.nm + j))

/-- **An instance's cut writes**: each memory record's address and word through the route map
(none where the block ends the frame). -/
def stageWrites (env : Env) (b : Nat) (p : SegPlan) (pubIo : List (BitVec 64)) : List (Nat × Nat) :=
  match p.cut with
  | none => []
  | some st => (memRecs st.state.mem).map fun r => (memRoute env b p st pubIo r.1, memRoute env b p st pubIo r.2)

theorem route_comap (env : Env) (b : Nat) (pub : Nat → U256) (r : Route) :
    r.eval env b pub = r.eval (env.comap (b + ·)) 0 pub := by
  cases r <;> simp [Route.eval]

theorem memRoute_eval {feats : List Feature} {code : ByteArray} {start : Nat} {p : SegPlan} {st : Stuck}
    (hp : segPlan feats code start = some p) (hc : p.cut = some st) {pubIo : List (BitVec 64)}
    {env : Env} {b : Nat}
    (hout : ∀ j e, p.spec.outs[j]? = some e →
      pubNat pubIo (p.spec.nb + 2 * p.spec.nl + j) = (e.eval (env.comap (b + ·))).toNat)
    {e : Expr} (he : e ∈ memFlat st.state.mem) :
    memRoute env b p st pubIo e = (e.eval (env.comap (b + ·))).toNat := by
  unfold memRoute
  rw [route_comap]
  congr 1
  refine routeOf_eval (env.comap (b + ·)) (fun k e' hk => ?_) he
  unfold memPub
  have hk' := hout (2 * p.path.allWrites.length + (pubWords 0 p.depth st.state.stack).length + k) e' (by
    rw [segPlan_outs_cut hp hc, List.getElem?_append_right (by rw [length_flatMap_pair]; omega),
      length_flatMap_pair, segOuts, List.getElem?_append_right (by omega)]
    rw [show 2 * p.path.allWrites.length + (pubWords 0 p.depth st.state.stack).length + k -
      2 * p.path.allWrites.length - (pubWords 0 p.depth st.state.stack).length = k by omega]
    exact hk)
  rw [show p.spec.nb + 2 * p.spec.nl + 2 * p.path.allWrites.length + (pubWords 0 p.depth st.state.stack).length + k =
    p.spec.nb + 2 * p.spec.nl + (2 * p.path.allWrites.length + (pubWords 0 p.depth st.state.stack).length + k) by omega,
    hk', toU256_toNat]

/-- The entry records as `MemsHold` asks: aligned reads right give `MemsHold` (the records read
the template's own snapshot, `snapOk`). -/
theorem memsHold_of_reads {p : SegPlan} {pubIo : List (BitVec 64)} {env : Env} (hs : snapOk p.spec = true)
    (h : ∀ A v, (A, v) ∈ stageReads p pubIo → A % 32 = 0 → (memWord env (.entry 0) A).toNat = v) :
    MemsHold p.spec pubIo env := by
  intro j b be d hj ha
  have hjl : j < p.spec.nm := (List.getElem?_eq_some_iff.1 hj).1
  have hb : b = 0 := by
    have := List.all_eq_true.1 hs (b, be, d) (List.mem_of_getElem? hj)
    simpa using this
  subst hb
  exact h _ _ (List.mem_map.2 ⟨j, List.mem_range.2 hjl, rfl⟩) ha

/-- **One instance's memory.** An accepted instance at base `b` of the block at `start`, whose
public words pass the receiver's other checks (`hrest`) and whose aligned entry records are its
snapshot's words (`hreads`), satisfies `KeyHyp`; and where the block reaches its cut `st`, each of
its write records (as the receiver reads it, `stageWrites`) is at an aligned address and is the cut
memory's word there, and at every other aligned word the cut memory is its snapshot.

Who discharges the hypotheses: `hsat` the instance's proof; `hcode`, `hf` as for `segKey_sound`;
`hrest` the receiver's links, call data and storage checks (`KeyHyp` but for `mems`); `hreads`
the frame's table (`chain_mems`). -/
theorem stage_writes {feats : List Feature} {code : ByteArray} {start : Nat}
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (segKey feats code start).Sat pubIo w)
    {p : SegPlan} (hp : segPlan feats code start = some p) (b : Nat) (env : Env)
    (hcode : env.ctx.code = code) (hf : ∀ f ∈ feats, f.get env.ctx.block.rules.opcodes = true)
    (hrest : MemsHold p.spec pubIo (env.comap (b + ·)) → KeyHyp p.spec pubIo (env.comap (b + ·)))
    (hreads : ∀ A v, (A, v) ∈ stageReads p pubIo → A % 32 = 0 →
      (memWord (env.comap (b + ·)) (.entry 0) A).toNat = v) :
    KeyHyp p.spec pubIo (env.comap (b + ·)) ∧
    ∀ st, p.cut = some st →
      (∀ A v, (A, v) ∈ stageWrites env b p pubIo →
        A % 32 = 0 ∧ (memWord (env.comap (b + ·)) st.state.mem A).toNat = v) ∧
      (∀ A, A % 32 = 0 → (∀ v, (A, v) ∉ stageWrites env b p pubIo) →
        memWord (env.comap (b + ·)) st.state.mem A = memWord (env.comap (b + ·)) (.entry 0) A) := by
  obtain ⟨-, -, -, -, hs, hcut⟩ := segPlan_spec hp
  have hyp := hrest (memsHold_of_reads hs hreads)
  refine ⟨hyp, fun st hc => ?_⟩
  obtain ⟨p', hp', -, hall⟩ := segKey_sound hsat
  rw [hp, Option.some.injEq] at hp'
  subst hp'
  have hcode' : (env.comap (b + ·)).ctx.code = code := hcode
  obtain ⟨hout, -, hcc⟩ := hall (env.comap (b + ·)) hcode' hf hyp
  rw [hc] at hcc hcut
  have hbases := basesOk_of_conds _ _ hcc.2.2.1
  have hok := hcut.2.2.2.2.2
  unfold cutOk at hok
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  have hforms := memForms_ok (env.comap (b + ·)) st.state.mem hbases
  -- each record's address and word through the route map
  have hrec : ∀ A v, (A, v) ∈ stageWrites env b p pubIo → ∃ f ∈ memForms st.state.mem,
      A = formVal (env.comap (b + ·)) f ∧ v = (memWord (env.comap (b + ·)) st.state.mem A).toNat := by
    intro A v hm
    unfold stageWrites at hm
    rw [hc] at hm
    obtain ⟨r, hr, he⟩ := List.mem_map.1 hm
    obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨hA, hv⟩ := he
    have hm1 : addrWord f.1 f.2 ∈ memFlat st.state.mem :=
      List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨f, hf', rfl⟩, List.mem_cons_self⟩
    have hm2 : recWord st.state.mem f.1 f.2 ∈ memFlat st.state.mem :=
      List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨f, hf', rfl⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩
    rw [memRoute_eval hp hc hout hm1] at hA
    rw [memRoute_eval hp hc hout hm2, recWord_eval] at hv
    have hfo := hforms f hf'
    have hD : f.2 + 32 < 2 ^ 127 := by simpa using hok.2 f hf'
    rw [addrWord_eval _ _ _ (hfo.1.imp_right (·.2)) (by omega)] at hA
    refine ⟨f, hf', hA.symm, ?_⟩
    rw [← hv, ← hA]
  refine ⟨fun A v hm => ?_, fun A hA hno => ?_⟩
  · obtain ⟨f, hf', rfl, rfl⟩ := hrec A v hm
    refine ⟨?_, rfl⟩
    have hfo := hforms f hf'
    unfold formVal
    rcases hfo.1 with hz | hz
    · rw [isZeroBase_eval hz]; omega
    · omega
  · rw [memWord_cut _ st.state.mem hbases A hA, hok.1]
    intro f hf' he
    have hfo := hforms f hf'
    have hD : f.2 + 32 < 2 ^ 127 := by simpa using hok.2 f hf'
    apply hno ((memWord (env.comap (b + ·)) st.state.mem A).toNat)
    unfold stageWrites
    rw [hc]
    refine List.mem_map.2 ⟨(addrWord f.1 f.2, recWord st.state.mem f.1 f.2), List.mem_map.2 ⟨f, hf', rfl⟩, ?_⟩
    have hm1 : addrWord f.1 f.2 ∈ memFlat st.state.mem :=
      List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨f, hf', rfl⟩, List.mem_cons_self⟩
    have hm2 : recWord st.state.mem f.1 f.2 ∈ memFlat st.state.mem :=
      List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨f, hf', rfl⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩
    simp only
    rw [memRoute_eval hp hc hout hm1, memRoute_eval hp hc hout hm2, recWord_eval,
      addrWord_eval _ _ _ (hfo.1.imp_right (·.2)) (by omega)]
    unfold formVal at he
    rw [he]

/-! ## The frame -/

theorem memWord_entry_of {env env' : Env} {h : Mem} (hm : env'.mem 0 = h.byte env) (A : Nat) :
    memWord env' (.entry 0) A = memWord env h A := by
  unfold memWord memBytes
  simp only [Mem.byte, hm]

theorem memWord_entry_zero {env : Env} (hm : env.mem 0 = fun _ => 0) (A : Nat) :
    (memWord env (.entry 0) A).toNat = 0 := by
  rw [memWord_entry_of (h := .zero) (env := env) (by rw [hm]; rfl), memWord_zero]

/-- **The frame's table discharges every instance's entry memory records.** For accepted instances
`ss` (each a stage and its template's plan) of a frame that runs `code`, whose snapshots are linked
as `SegChain.Link.mem` states (each next snapshot the memory at the cut, `hlink`) and whose first
snapshot is empty (`h0`): if the frame's records `segs` are each instance's entry reads and its
write records as the receiver reads them (`stageReads`, `stageWrites`; `hsegs`), with the words the
table reads before each write, and the table is valid over them (`hv`; other frames' accesses on
other keys, `hother`; zero initial entries for the frame's keys or none, `hinit`), then every
instance whose public words pass the receiver's other checks (`hrest`) satisfies `KeyHyp`.

Who discharges the hypotheses: `hacc` and `hplan` the instances' proofs and the receiver's key
derivation; `hlink` and `h0` the frame's snapshots, as `SegChain` and `segStmt` state them; `hrest`
the links, call data and storage checks of each instance; `hsegs` the receiver, which builds the
table's records from the instances' public words and route maps; `hv` the table's proof
(`SlabMemory.MemLayout.holds_of_sat`), `hother` the frame index in the table's keys, `hinit` the
table's zero cells. -/
theorem chain_mems {feats : List Feature} {code : ByteArray} {env : Env}
    (hcode : env.ctx.code = code) (hf : ∀ f ∈ feats, f.get env.ctx.block.rules.opcodes = true)
    (ss : List (Stage × SegPlan))
    (hacc : ∀ x ∈ ss, ∃ w, (segKey feats code x.1.start).Sat x.1.pubIo w)
    (hplan : ∀ x ∈ ss, segPlan feats code x.1.start = some x.2)
    (hlink : ∀ i (h : i + 1 < ss.length), ∃ st, ss[i].2.cut = some st ∧
      env.mem ss[i + 1].1.base = st.state.mem.byte (env.comap (ss[i].1.base + ·)))
    (h0 : ∀ h : 0 < ss.length, env.mem ss[0].1.base = fun _ => 0)
    (hrest : ∀ x ∈ ss, MemsHold x.2.spec x.1.pubIo (env.comap (x.1.base + ·)) →
      KeyHyp x.2.spec x.1.pubIo (env.comap (x.1.base + ·)))
    {K : Type} [DecidableEq K] (key : Nat → K) (hkey : Function.Injective key)
    (segs : List (FrameMem.SegRecs Nat)) (hlen : segs.length = ss.length)
    (hsegs : ∀ i (h : i < segs.length), segs[i].1 = stageReads (ss[i]'(by omega)).2 (ss[i]'(by omega)).1.pubIo ∧
      segs[i].2.map (fun r => (r.1, r.2.2)) =
        stageWrites env (ss[i]'(by omega)).1.base (ss[i]'(by omega)).2 (ss[i]'(by omega)).1.pubIo)
    {init fin : List (K × Nat)} {t0 : Nat} {other : List (Dsig.Piop.MemCheck.Access K Nat)}
    (hv : Dsig.Piop.MemCheck.Valid init (FrameMem.accs t0 (FrameMem.frameOps key segs) ++ other) fin)
    (hother : ∀ a ∈ other, ∀ A, a.key ≠ key A)
    (hinit : ∀ A, Dsig.Piop.MemCheck.lookup init (key A) = none ∨
      Dsig.Piop.MemCheck.lookup init (key A) = some 0) :
    ∀ x ∈ ss, KeyHyp x.2.spec x.1.pubIo (env.comap (x.1.base + ·)) := by
  let E : Nat → Nat → Nat := fun i A =>
    if h : i < ss.length then (memWord (env.comap (ss[i].1.base + ·)) (.entry 0) A).toNat else 0
  let C : Nat → Nat → Nat := fun i A =>
    if h : i < ss.length then
      match ss[i].2.cut with
      | some st => (memWord (env.comap (ss[i].1.base + ·)) st.state.mem A).toNat
      | none => E i A
    else 0
  have hE0 : ∀ A, A % 32 = 0 → E 0 A = 0 := by
    intro A _
    simp only [E]
    split
    · rename_i h
      exact memWord_entry_zero (by show env.mem (ss[0].1.base + 0) = _; rw [Nat.add_zero, h0 h]) A
    · rfl
  have hand : ∀ i, i + 1 < segs.length → ∀ A, A % 32 = 0 → E (i + 1) A = C i A := by
    intro i hi A _
    obtain ⟨st, hc, hm⟩ := hlink i (by omega)
    simp only [E, C, dif_pos (show i + 1 < ss.length by omega), dif_pos (show i < ss.length by omega), hc]
    rw [memWord_entry_of (by show env.mem (ss[i + 1].1.base + 0) = _; rw [Nat.add_zero, hm])]
  have hseg : ∀ i (hi : i < segs.length),
      (∀ A v, (A, v) ∈ segs[i].1 → A % 32 = 0 → E i A = v) →
      (∀ A r v, (A, r, v) ∈ segs[i].2 → A % 32 = 0 ∧ C i A = v) ∧
      (∀ A, A % 32 = 0 → (∀ r v, (A, r, v) ∉ segs[i].2) → C i A = E i A) := by
    intro i hi hrd
    have hi' : i < ss.length := by omega
    have hx : ss[i] ∈ ss := List.getElem_mem hi'
    obtain ⟨w, hsat⟩ := hacc _ hx
    obtain ⟨hr1, hw1⟩ := hsegs i hi
    have hreads : ∀ A v, (A, v) ∈ stageReads ss[i].2 ss[i].1.pubIo → A % 32 = 0 →
        (memWord (env.comap (ss[i].1.base + ·)) (.entry 0) A).toNat = v := by
      intro A v hm hA
      have := hrd A v (by rw [hr1]; exact hm) hA
      simpa [E, dif_pos hi'] using this
    have hsw := (stage_writes hsat (hplan _ hx) ss[i].1.base env hcode hf (hrest _ hx) hreads).2
    have hmemW : ∀ A r v, (A, r, v) ∈ segs[i].2 →
        (A, v) ∈ stageWrites env ss[i].1.base ss[i].2 ss[i].1.pubIo := by
      intro A r v hm
      rw [← hw1]; exact List.mem_map.2 ⟨(A, r, v), hm, rfl⟩
    cases hc : ss[i].2.cut with
    | none =>
      have hnil : stageWrites env ss[i].1.base ss[i].2 ss[i].1.pubIo = [] := by
        unfold stageWrites; rw [hc]
      refine ⟨fun A r v hm => ?_, fun A _ _ => ?_⟩
      · have := hmemW A r v hm; rw [hnil] at this; cases this
      · simp only [C, dif_pos hi', hc]
    | some st =>
      obtain ⟨hw, hcov⟩ := hsw st hc
      refine ⟨fun A r v hm => ?_, fun A hA hno => ?_⟩
      · obtain ⟨hA, hv⟩ := hw A v (hmemW A r v hm)
        refine ⟨hA, ?_⟩
        simp only [C, dif_pos hi', hc]
        exact hv
      · have hno' : ∀ v, (A, v) ∉ stageWrites env ss[i].1.base ss[i].2 ss[i].1.pubIo := by
          intro v hm
          rw [← hw1] at hm
          obtain ⟨⟨A', r, v'⟩, hm', he⟩ := List.mem_map.1 hm
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact hno r v' hm'
        simp only [C, E, dif_pos hi', hc]
        rw [hcov A hA hno']
  have hreads := FrameMem.frame_reads key hkey 0 segs E C hv hother hinit hE0 hand hseg
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hi' : i < segs.length := by omega
  obtain ⟨w, hsat⟩ := hacc _ hx
  obtain ⟨hr1, -⟩ := hsegs i hi'
  refine (stage_writes hsat (hplan _ hx) ss[i].1.base env hcode hf (hrest _ hx) fun A v hm hA => ?_).1
  have := hreads i hi' A v (by rw [hr1]; exact hm) hA
  simpa [E, dif_pos hi] using this

#assert_std_axioms memWord_cut readOff_eval recWord_eval addrWord_eval basesOk_of_conds stage_writes chain_mems

end Dreggference.Evm.Seg
