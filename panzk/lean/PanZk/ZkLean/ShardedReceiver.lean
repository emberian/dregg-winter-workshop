-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ZkLeanPortBinding
import PanZk.ZkLean.ZkLeanPortCut

/-!
# The sharded theorem receiver

`ZoleanCertDag::verify_closed` checks theorem-mode runs with open imports, discharging
them in order. The same export can be cited many times. In particular, equal multisets
of imports and exports would be the wrong condition.

We work at the same BookSem boundary as `receiver_sound`. Entries and goal expressions
are witnesses for the digests. An intermediate proposition must itself be closed
so that substituting the proofs of its imports preserves the proposition. A kernel
environment has closed declarations (`KernelData.AllShut`). No port is assumed to
carry a proof. The R_8 variables are cut out using earlier shards' actual derivations.
-/

namespace PanZk.ZkLean.HolographicEnv
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound
open PanZk.ZkLean.PortCut (Shut Proved)
open Ports

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Shards

def propSchema : W := 0x50524F505631#64

def exports (ps : List Port) : List Digest48 :=
  (ps.filter (fun p => !p.importing)).map Port.commit

/-- The checks on the port list in TheoremDag::discharge_with. The previous map
remains fixed while this shard is being verified. -/
def checkPorts (old : List Digest48) (ps : List Port) : Bool :=
  ps.all (fun p => decide (p.schema = propSchema) &&
    if p.importing then decide (p.commit ∈ old) else decide (p.commit ∉ old)) &&
    decide (exports ps).Nodup

/-- The last shard may have no exports. -/
def linked (old : List Digest48) : List (List Port) → Bool
  | [] => false
  | ps :: rest => checkPorts old ps &&
      if rest.isEmpty then true else !(exports ps).isEmpty && linked (exports ps ++ old) rest

variable {env : Env} {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {b : W}
  {old : List Digest48} {ps : List Port}

theorem earlier (check : checkPorts old ps = true) {p : Port} (hp : p ∈ ps) (dir : p.importing = true) :
    p.commit ∈ old := by
  simp only [checkPorts, Bool.and_eq_true, List.all_eq_true] at check
  simpa only [dir, ↓reduceIte, decide_eq_true_eq] using (check.1 p hp).2

/-- A key in the checked map is backed by a proved statement and its actual
salted opening. Only the four full commitment words are needed in this invariant. -/
def Backed (H : Sponge64) (Q : Block64 → Prop) (env : Env) (c : Digest48) : Prop :=
  ∃ (A : Expr) (schema : W) (h salt : Hash256), Proved env A ∧ HashOf H Q A h ∧
    (∀ x ∈ drglinkBusCommit48Blocks H schema h salt, Q x) ∧
    (drglinkBusCommit48 H schema h salt).lo = c.lo

theorem Backed.proved {c : Digest48} (hc : Backed H Q env c) (inj : SpongeInjOn H Q)
    {A : Expr} {h salt : Hash256} {schema : W} (ha : HashOf H Q A h)
    (q : ∀ x ∈ drglinkBusCommit48Blocks H schema h salt, Q x)
    (eq : (drglinkBusCommit48 H schema h salt).lo = c.lo) : Proved env A := by
  obtain ⟨B,s,g,t,pf,hb,qb,eb⟩ := hc
  have hq := q _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hq' := qb _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have he : h = g := (inj.hashPair_inj hq hq' (eq.trans eb.symm)).2
  subst g
  exact ha.inj inj hb ▸ pf

/-- Realize a finite partial function by a kernel context. There is one declaration
per used variable, regardless of how often the corresponding port is cited. -/
private theorem context (closed : KernelData.AllShut env.consts) (R : Nat → Expr → Prop)
    (valid : ∀ x A, R x A → importFVarBase.toNat ≤ x ∧ Proved env A)
    (unique : ∀ x A B, R x A → R x B → A = B) (xs : List Nat) :
    ∃ Γ : LCtx, KernelModel.CtxOk Γ ∧
      (∀ d ∈ Γ, ∃ x A, d = .cdecl x A ∧ R x A ∧ x ∈ xs) ∧
      ∀ x ∈ xs, ∀ A, R x A → Γ.find? x = some (.cdecl x A) := by
  classical
  induction xs with
  | nil => exact ⟨[],trivial,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨Γ,ok,all,find⟩ := ih
    have keep : ∀ d ∈ Γ, ∃ y A, d = .cdecl y A ∧ R y A ∧ y ∈ x :: xs := by
      intro d hd
      obtain ⟨y,A,rfl,h,hy⟩ := all _ hd
      exact ⟨_,_,rfl,h,List.mem_cons_of_mem _ hy⟩
    by_cases add : x ∉ xs ∧ ∃ A, R x A
    · obtain ⟨new,A,ha⟩ := add
      obtain ⟨pf,hpf⟩ := (valid _ _ ha).2
      have sc := (PortCut.wellScoped closed hpf trivial).2.2
      have fresh : Γ.fresh x = true := by
        refine List.all_eq_true.mpr fun d hd => ?_
        obtain ⟨y,B,rfl,_,hy⟩ := all _ hd
        exact bne_iff_ne.mpr (show y ≠ x from fun h => new (h ▸ hy))
      refine ⟨.cdecl x A :: Γ,⟨ok,fresh,sc.mono (by simp [KernelModel.ids]) (Nat.le_refl _)⟩,?_,?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ⟨_,_,rfl,ha,List.mem_cons_self⟩
        · exact keep _ hd
      · intro y hy B hb
        by_cases e : x = y
        · subst y
          rw [unique x A B ha hb]
          simp [LCtx.find?,LDecl.id]
        · rw [LCtx.find?, List.find?_cons_of_neg (by simp [LDecl.id,e])]
          exact find _ ((List.mem_cons.mp hy).resolve_left (Ne.symm e)) _ hb
    · refine ⟨Γ,ok,keep,fun y hy B hb => find y ?_ B hb⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Classical.byContradiction fun hn => add ⟨hn,_,hb⟩
      · exact hy

def Opening (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (b slot : W) (A : Expr) : Prop :=
  ∃ (s : W) (h : Hash256), PortLeaf H Q (Ran H Q mem) mem b
    (domDrgLinkB, 1#64 ||| slot <<< 1, s, h.1, h.2.1, h.2.2.1, h.2.2.2, 0#64) ∧ HashOf H Q A h

abbrev payload (mem : Heap) (b : W) (i : Nat) := readHash4 mem (atSlot mem b i + 2#64)

private theorem high_slot {slot : W} (h : ((1#64 ||| slot <<< 1) >>> 1) >>> 32 = 0#64) :
    importFVarBase.toNat ≤ (importFVarBase + slot).toNat := by
  rw [BitVec.ushiftRight_or_distrib, show (1#64 >>> 1) = 0#64 by decide, BitVec.zero_or] at h
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, BitVec.toNat_zero] at hn
  rw [BitVec.toNat_add, show importFVarBase.toNat = 2^31 by decide]
  have := slot.isLt
  omega

private theorem inputs (closed : KernelData.AllShut env.consts) (inj : SpongeInjOn H Q)
    (nz : ¬ ZeroPreimageAmong H Q) (check : checkPorts old ps = true)
    (prev : ∀ c ∈ old, Backed H Q env c)
    {r : W} (tree : Called (Ran H Q mem) 24#64 (portDepth mem b <<< 8) b r)
    (root : readHash4 mem r = readHash4 mem (b + 8#64))
    {gh : Hash256} (ok : ∀ j, j < (nPort mem b).toNat →
      BusPortOk H Q mem (BitVec.ofNat 64 j) (atSlot mem b j) gh)
    (same : ∀ k, (∃ p ∈ ps, key p = k) ↔ ∃ j, j < (nPort mem b).toNat ∧ privateKey H mem (atSlot mem b j) = k) :
    ∃ Γ, Imports H Q mem b Γ ∧ KernelModel.CtxOk Γ ∧
      ∀ d ∈ Γ, ∃ x A, d = .cdecl x A ∧ Proved env A := by
  let R := fun x A => ∃ slot : W, (importFVarBase + slot).toNat = x ∧ Opening H Q mem b slot A
  have read : ∀ slot A, Opening H Q mem b slot A →
      importFVarBase.toNat ≤ (importFVarBase + slot).toNat ∧ Proved env A ∧
      HashOf H Q A (payload mem b ((1#64 ||| slot <<< 1) >>> 1).toNat) := by
    rintro slot A ⟨s,h,leaf,ha⟩
    obtain ⟨j,hj,eq⟩ := port_of_open inj nz tree root leaf
    obtain ⟨_,tag,_,w,x,y,z,_⟩ := block64_eq eq
    let p := atSlot mem b j
    have hh : h = payload mem b j := hash256_of_words w x y z
    rw [hh] at ha
    have slotEq : (1#64 ||| slot <<< 1) >>> 1 = BitVec.ofNat 64 j := by rw [show 1#64 ||| slot <<< 1 = (mem p).1 from tag]; exact (ok j hj).1
    have jlt : j < 2 ^ 32 := by
      unfold nPort at hj
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hj
      have := (mem (b + 10#64)).2.isLt
      omega
    have je : ((1#64 ||| slot <<< 1) >>> 1).toNat = j := by
      rw [slotEq, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have imp : (mem p).1 &&& 1#64 = 1#64 := by
      rw [← show 1#64 ||| slot <<< 1 = (mem p).1 from tag]
      rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_or]; rfl
    obtain ⟨u,hu,he⟩ := (same _).mpr ⟨j,hj,rfl⟩
    have dir : u.importing = true := by
      have bit : (if u.importing then 1#64 else 0#64) = (mem p).1 &&& 1#64 := congrArg Prod.fst he
      rw [imp] at bit
      split at bit
      · assumption
      · contradiction
    have low : (portCommit H mem p).lo = u.commit.lo := (congrArg (fun k : Key => k.2.2) he).symm
    have pr := prev _ (earlier check hu dir)
    rw [je]
    refine ⟨high_slot (by rw [slotEq]; exact hi32_of_lt (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; exact jlt)), ?_, ha⟩
    exact pr.proved inj ha (ok j hj).2.2.2.2 low
  have valid : ∀ x A, R x A → importFVarBase.toNat ≤ x ∧ Proved env A := by
    rintro _ A ⟨i,rfl,h⟩
    exact ⟨(read i A h).1,(read i A h).2.1⟩
  have unique : ∀ x A B, R x A → R x B → A = B := by
    rintro _ A B ⟨i,rfl,h⟩ ⟨j,eq,g⟩
    have e : j = i := by
      have hh : importFVarBase + j = importFVarBase + i := BitVec.eq_of_toNat_eq eq
      exact (BitVec.add_right_inj _).mp hh
    subst j
    exact (read i A h).2.2.inj inj (read i B g).2.2
  -- A finite carrier for the existence proof only. No verifier enumerates it.
  obtain ⟨Γ,ctx,all,find⟩ := context closed R valid unique (List.range (2^64))
  refine ⟨Γ,⟨?_,fun slot schema h A leaf ha => find _ (List.mem_range.mpr (BitVec.isLt _)) A
    ⟨slot,rfl,schema,h,leaf,ha⟩⟩,ctx,?_⟩
  · intro d hd
    obtain ⟨x,A,rfl,h,_⟩ := all d hd
    exact (valid _ _ h).1
  · intro d hd
    obtain ⟨x,A,rfl,h,_⟩ := all d hd
    exact ⟨_,_,rfl,(valid _ _ h).2⟩


structure Shard where
  mem : Heap
  record : SRec
  ports : List Port
  goal : Expr

def root (H : Sponge64) (er : Digest48) (d : Nat) (ps : List Port) (gh : Digest48) : Hash256 :=
  zlSettledAcc H er.lo er.w4 er.w5 (BitVec.ofNat 64 d) (fold H ps 0 zeroAcc) gh.lo gh.w4 gh.w5 0#64

def queries (H : Sponge64) (env₀ : Env) (entries : List EnvEntry) (s : Shard) : List Block64 :=
  let d := tableDepth entries.length
  let er := holographicEnvRoot H env₀ entries
  let gh := holographicGoalHash H env₀ s.goal
  envStatementBlocks H env₀ d entries (BitVec.ofNat 64 entries.length) ++
    exprHashBlocks H env₀ s.goal ++ blocks H s.ports 0 zeroAcc ++
    zlSettledBlocks H er.lo er.w4 er.w5 (BitVec.ofNat 64 d) (fold H s.ports 0 zeroAcc) gh.lo gh.w4 gh.w5 0#64

private theorem discharge {env₀ : Env} {entries : List EnvEntry} (s : Shard)
    (closed : KernelData.AllShut env.consts) (inj : SpongeInjOn H Q)
    (nz : ¬ ZeroPreimageAmong H Q)
    (check : checkPorts old s.ports = true) (prev : ∀ c ∈ old, Backed H Q env c)
    (entriesOk' : entriesOk env entries = true) (goal : KernelData.shut s.goal = true)
    (bounded : exprBounded64 s.goal) (q : ∀ x ∈ queries H env₀ entries s, Q x)
    (run : RootSpec H Q (Ran H Q s.mem) s.mem s.record.arg0 s.record.arg1 s.record.ret)
    (out : readHash4 s.mem s.record.ret = root H (holographicEnvRoot H env₀ entries)
      (tableDepth entries.length) s.ports (holographicGoalHash H env₀ s.goal)) :
    Proved env s.goal ∧ ∀ c ∈ exports s.ports, Backed H Q env c := by
  obtain ⟨says,depth⟩ := entriesOk_says entriesOk'
  obtain ⟨acc,zero,nonzero,settled,sq⟩ := run.settledAcc
  unfold root at out
  have pins := settled_inj inj sq (fun _ h => q _ (List.mem_append_right _ h)) (settled.symm.trans out)
  have he := (envStatement_built H env₀ depth says (BitVec.ofNat 64 entries.length)).mono
    (P' := Q) fun _ h => q _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
  rw [show envStatementRoot H env₀ (tableDepth entries.length) entries (BitVec.ofNat 64 entries.length) =
    readHash4 s.mem s.record.arg0 from pins.1.1.symm] at he
  obtain ⟨facts,natOk,_⟩ := runFacts_of_root he run inj nz
  have gh : HashOf H Q s.goal (readHash4 s.mem (s.record.arg0 + 4#64)) := by
    rw [show readHash4 s.mem (s.record.arg0 + 4#64) = exprHash H env₀ s.goal from pins.2.2.1]
    exact hashOf_exprHash H Q env₀ _ bounded fun _ h =>
      q _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  have qb : ∀ x ∈ blocks H s.ports 0 zeroAcc, Q x := fun _ h =>
    q _ (List.mem_append_left _ (List.mem_append_right _ h))
  by_cases hz : nPort s.mem (hdrBundle s.mem s.record.arg0) = 0#64
  · obtain ⟨pf,A,ha,t⟩ := goal_of_root facts natOk run hz
    have pin := (zero hz).symm.trans pins.2.1
    obtain ⟨xs,l,hx⟩ := publicLog _ _ .nil qb
    have nil : [] = xs := Log.unique inj nz .nil l pin
    refine ⟨⟨pf,ha.inj inj gh ▸ t⟩,fun c hc => ?_⟩
    obtain ⟨p,hp,_⟩ := List.mem_map.mp hc
    have h := (hx _).mpr (.inr ⟨p,(List.mem_filter.mp hp).1,rfl⟩)
    rw [← nil] at h
    contradiction
  obtain ⟨st,r,call,accEq,arr,goalPtr,seed⟩ := nonzero hz
  obtain ⟨ok,same⟩ := ports_of_call inj nz call arr seed qb (accEq.symm.trans pins.2.1)
  rw [goalPtr] at ok
  obtain ⟨rt,tree,treeEq⟩ := run.ports hz
  obtain ⟨Γ,imp,ctx,parents⟩ := inputs closed inj nz check prev tree treeEq ok same
  have hΓ : NatOpSound.CtxWell ⟨env, []⟩ Γ := by
    have go : ∀ Δ : LCtx, (∀ d ∈ Δ, ∃ x T, d = .cdecl x T ∧ Proved env T) → NatOpSound.CtxWell ⟨env, []⟩ Δ := by
      intro Δ
      induction Δ with
      | nil => intro _; exact .nil
      | cons d Δ ih =>
        intro hp
        obtain ⟨x, T, rfl, pf, hpf⟩ := hp d List.mem_cons_self
        exact .cdecl (ih fun e he => hp e (List.mem_cons_of_mem _ he)) (PortCut.weaken closed hpf Δ) (.inl rfl)
    exact go Γ parents
  obtain ⟨pf,A,ha,t⟩ := goal_under_ports imp hΓ facts natOk run
  have proof := PortCut.cut closed ctx parents (a := pf) (A := s.goal) (ha.inj inj gh ▸ t) (KernelData.sc_shut goal)
  refine ⟨proof,fun c hc => ?_⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
  obtain ⟨member,dir⟩ := List.mem_filter.mp hp
  obtain ⟨j,hj,hk⟩ := (same _).mp ⟨p,member,rfl⟩
  have exp := congrArg Prod.fst hk
  simp only [Bool.not_eq_true'] at dir
  simp only [privateKey,key,dir,Bool.false_eq_true,↓reduceIte] at exp
  have pay := (ok j hj).2.1 exp
  rw [← pay] at gh
  exact ⟨s.goal,_,_,_,proof,gh,(ok j hj).2.2.2.2,congrArg (fun k : Key => k.2.2) hk⟩

/-- One finite set of run queries for the entire DAG, including cross-shard comparisons. -/
private theorem collect (ss : List Shard)
    (runs : ∀ s ∈ ss, BookSem zkLeanSemBook s.mem (SemSponge H) s.record) :
    ∃ bs : List Block64, (∀ x ∈ bs, ∃ s ∈ ss, TraceQueriedSponge zkLeanSemBook s.mem H x s.record) ∧
      ∀ s ∈ ss, Ran H (· ∈ bs) s.mem s.record := by
  have widen : ∀ {s : Shard} {xs ys : List Block64}, (∀ x ∈ xs, x ∈ ys) →
      Ran H (· ∈ xs) s.mem s.record → Ran H (· ∈ ys) s.mem s.record := by
    intro s xs ys sub h
    refine bookSem_mono_sponge ?_ h
    intro w hw
    rcases w with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | ⟨i4, _ | ⟨i5, _ | ⟨i6, _ | ⟨i7, _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try exact hw.elim
    cases rest with
    | cons _ _ => exact hw.elim
    | nil => exact ⟨sub _ hw.1,hw.2⟩
  induction ss with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons s ss ih =>
    obtain ⟨a,qa,ra⟩ := bookSem_extract_spongeQueries (runs s List.mem_cons_self)
    obtain ⟨b,qb,rb⟩ := ih fun u hu => runs u (List.mem_cons_of_mem _ hu)
    refine ⟨a ++ b,?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact ⟨s,List.mem_cons_self,qa x h⟩
      · obtain ⟨u,hu,q⟩ := qb x h
        exact ⟨u,List.mem_cons_of_mem _ hu,q⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact widen (s := u) (fun _ h => List.mem_append_left _ h) ra
      · exact widen (s := u) (fun _ h => List.mem_append_right _ h) (rb u hu)

private theorem chain (prior : List Shard) (last : Shard)
    (steps : ∀ s ∈ prior ++ [last], ∀ known, checkPorts known s.ports = true →
      (∀ c ∈ known, Backed H Q env c) → Proved env s.goal ∧ ∀ c ∈ exports s.ports, Backed H Q env c)
    (prev : ∀ c ∈ old, Backed H Q env c)
    (link : linked old ((prior ++ [last]).map Shard.ports) = true) : Proved env last.goal := by
  induction prior generalizing old with
  | nil =>
    simp only [List.nil_append,List.map_cons,List.map_nil,linked,List.isEmpty,↓reduceIte,Bool.and_true] at link
    exact (steps _ List.mem_cons_self old link prev).1
  | cons s ss ih =>
    rw [List.cons_append, List.map_cons, linked, Bool.and_eq_true] at link
    have ne : ((ss ++ [last]).map Shard.ports).isEmpty = false := by cases ss <;> rfl
    have rest := link.2
    rw [if_neg (by rw [ne]; decide), Bool.and_eq_true] at rest
    have more := (steps s List.mem_cons_self old link.1 prev).2
    exact ih (fun u hu => steps u (List.mem_cons_of_mem _ hu))
      (fun c hc => (List.mem_append.mp hc).elim (more c) (prev c)) rest.2

end Shards

open Shards

/-- Each verified theorem run pins its own goal hash and ordered port fold under
one environment. Given the DAG check, the last goal has a closed kernel proof
or there is a hash event in the displayed finite union of queries. -/
theorem sharded_receiver_sound {H : Sponge64} (env env₀ : Env) (entries : List EnvEntry)
    (closed : KernelData.AllShut env.consts) (checked : entriesOk env entries = true)
    (prior : List Shard) (last : Shard)
    (runs : ∀ s ∈ prior ++ [last], BookSem zkLeanSemBook s.mem (SemSponge H) s.record)
    (verified : ∀ s ∈ prior ++ [last], s.record.region = 0#64 ∧ s.record.arg0 = 2#64 ∧
      s.record.arg1 = 0#64 ∧ s.record.status = 0#64 ∧ exprBounded64 s.goal ∧ KernelData.shut s.goal = true ∧
      readHash4 s.mem s.record.ret = root H (holographicEnvRoot H env₀ entries)
        (tableDepth entries.length) s.ports (holographicGoalHash H env₀ s.goal))
    (link : linked [] ((prior ++ [last]).map Shard.ports) = true) :
    ∃ bs : List Block64, (∀ x ∈ bs, ∃ s ∈ prior ++ [last], TraceQueriedSponge zkLeanSemBook s.mem H x s.record) ∧
      (HashEvent H (fun x => x ∈ bs ∨ x ∈ (prior ++ [last]).flatMap (queries H env₀ entries)) ∨
        ∃ pf, LowTyped ⟨env, []⟩ [] pf last.goal) := by
  obtain ⟨bs,hbs,sem⟩ := collect _ runs
  let stmt := (prior ++ [last]).flatMap (queries H env₀ entries)
  let Q := fun x => x ∈ bs ∨ x ∈ stmt
  refine ⟨bs,hbs,?_⟩
  rcases collisionAmong_or_injOn H Q with col | inj
  · exact .inl (.inl col)
  by_cases nz : ZeroPreimageAmong H Q
  · exact .inl (.inr nz)
  refine .inr (chain (H := H) (Q := Q) prior last ?_ (by simp) link)
  intro s hs known check prev
  obtain ⟨reg,_,_,ok,bound,shut,pin⟩ := verified s hs
  exact discharge s closed inj nz check prev checked shut bound
    (fun x hx => .inr (List.mem_flatMap.mpr ⟨s,hs,hx⟩)) (root_of_scoped (sem s hs) reg ok stmt) pin


namespace Shards

/-- An import absent from the previous map rejects the shard, even if that
very shard also exports the missing commitment. -/
theorem mismatch_refused {old : List Digest48} {ps : List Port} {p : Port}
    (hp : p ∈ ps) (dir : p.importing = true) (ne : p.commit ∉ old) :
    checkPorts old ps = false := by
  cases e : checkPorts old ps
  · rfl
  · exact (ne (earlier e hp dir)).elim

namespace Control

/-- A small deterministic sponge for the finite fixture only. -/
def H : Sponge64 := fun (a,b,c,d,e,f,g,h) => (a + g + 1#64,b + h,c + e,d + f)
def A : Expr := .sort (.succ .zero)
def hash := exprHash H Env.empty A
def port (dir : Bool) : Port := ⟨dir,propSchema,drglinkBusCommit48 H propSchema hash zeroHash256⟩
def log : List Block64 :=
  exprHashBlocks H Env.empty A ++ drglinkBusCommit48Blocks H propSchema hash zeroHash256 ++
    blocks H [port false] 0 zeroAcc ++ blocks H [port true] 0 zeroAcc

set_option maxHeartbeats 800000 in
theorem no_event : ¬ HashEvent H (fun x => x ∈ log ∨ x ∈ []) := by
  let record := fun h => log.find? fun x => decide (H x = h)
  exact blockLogChecks_sound (record := record) (by decide +kernel)

/-- A producer proves `Prop : Type`. The child uses the import variable as its
entire proof. The finite log covers the expression, commitment and both folds.
This is a kernel and linker control, independent of the VM execution fixture. -/
theorem nonvacuous :
    linked [] [[port false],[port true]] = true ∧
    ¬ HashEvent H (fun x => x ∈ log ∨ x ∈ []) ∧
    Backed H (· ∈ log) Env.empty (port false).commit ∧
    LowTyped ⟨Env.empty, []⟩ [.cdecl importFVarBase.toNat A] (.fvar importFVarBase.toNat) A ∧
    Proved Env.empty A := by
  have pf : Proved Env.empty A := ⟨.sort .zero, .sort (by unfold LowSort; decide) rfl⟩
  have var : LowTyped ⟨Env.empty, []⟩ [.cdecl importFVarBase.toNat A] (.fvar importFVarBase.toNat) A :=
    .fvar (d := .cdecl importFVarBase.toNat A) (by decide)
  refine ⟨by decide, no_event, ⟨A, propSchema, hash, zeroHash256, pf, ?_, ?_, rfl⟩, var, ?_⟩
  · exact hashOf_exprHash H _ Env.empty A (by trivial) fun _ h =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  · exact fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  · refine PortCut.cut (Γ := [.cdecl importFVarBase.toNat A]) (by decide) ⟨trivial,rfl,trivial⟩ ?_ var trivial
    intro d hd
    rw [List.mem_singleton.mp hd]
    exact ⟨_,_,rfl,pf⟩

/-- Reuse is allowed. Wrong high words, wrong schema, a forward reference
and a duplicate export all fail before discharge. -/
theorem refusal :
    let p := port false
    let q := port true
    linked [] [[p],[q,q]] = true ∧
    linked [] [[p],[{q with commit := {q.commit with w5 := q.commit.w5 + 1#64}}]] = false ∧
    linked [] [[p],[{q with schema := 0#64}]] = false ∧
    linked [] [[q,p],[q]] = false ∧
    linked [] [[p],[p]] = false ∧
    linked [] [[p,p],[q]] = false ∧ linked [] [] = false := by decide +kernel

end Control
end Shards
end PanZk.ZkLean.HolographicEnv

#assert_std_axioms
  PanZk.ZkLean.HolographicEnv.sharded_receiver_sound
  PanZk.ZkLean.HolographicEnv.Shards.mismatch_refused
  PanZk.ZkLean.HolographicEnv.Shards.Control.nonvacuous
  PanZk.ZkLean.HolographicEnv.Shards.Control.refusal
