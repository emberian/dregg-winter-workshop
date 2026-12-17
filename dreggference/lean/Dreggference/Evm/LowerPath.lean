-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.LowerKeccak
import Dreggference.Evm.SymPath

/-!
# One path of a lifted contract as a word circuit

`lowerPath` builds the circuit of one path of a lifted tree. Its public words are, four per
256-bit word and in this order: the path's atoms (call data and context words), the keys of
the storage words it reads at entry, those storage words, and its outputs (each write's key and
value in order, then the returned words). The circuit computes every Keccak-256 the path needs,
checks that each storage key it publishes is the key the path reads, checks every branch
condition the path takes, and checks that each published output is what the path computes.

`lowerPath_sound`: for every environment whose atoms are the published atom words and whose
storage holds the published storage words at the published keys, the path's conditions hold
and the published outputs are the path's writes and returned words. The keys are part of the
statement, so whoever holds the storage (a Merkle-Patricia opening, a node's state) checks the
read words at exactly those keys.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
set_option autoImplicit false

/-! ## Planning: the atoms, Keccak terms and entry reads of a path -/

structure Plan where
  base : List Expr := []
  keccaks : List Data := []
  loads : List Expr := []

def addU {α : Type} [DecidableEq α] (l : List α) (x : α) : List α := if x ∈ l then l else l ++ [x]

mutual
def Expr.plan : Expr → Plan → Plan
  | .lit _, p => p
  | .arg o, p => { p with base := addU p.base (.arg o) }
  | .env e, p => { p with base := addU p.base (.env e) }
  | .obs i, p => { p with base := addU p.base (.obs i) }
  | .op1 _ a, p => a.plan p
  | .op2 _ a b, p => b.plan (a.plan p)
  | .op3 _ a b c, p => c.plan (b.plan (a.plan p))
  | .keccak ws, p => let p := ws.plan p; { p with keccaks := addU p.keccaks ws }
  | .load h x, p => h.planLoad x (x.plan p)
  | .word d, p => d.plan p
  | .rdsize _, p => p
def Data.plan : Data → Plan → Plan
  | .nil, p => p
  | .cons w ws, p => ws.plan (w.plan p)
  | .part e _ _ ws, p => ws.plan (e.plan p)
  | .cd _ _ ws, p | .lit _ ws, p | .rd _ _ _ ws, p | .zeros _ ws, p => ws.plan p
def Store.planLoad : Store → Expr → Plan → Plan
  | .init, x, p => { p with loads := addU p.loads x }
  | .write h k v, x, p => h.planLoad x (v.plan (k.plan p))
end

/-! ## Public chunks -/

/-- The limbs of public chunk `i` (words `4 i ..< 4 i + 4`). -/
def chunk (pub : List WWord) (i : Nat) : List SlabLin := ((pub.drop (4 * i)).take 4).map (·.lin)

theorem chunk_length (pub : List WWord) (i : Nat) (h : 4 * i + 4 ≤ pub.length) :
    (chunk pub i).length = 4 := by
  simp [chunk]; omega

/-- Expressions paired with consecutive chunks from `start`. -/
def mkIns (pub : List WWord) : Nat → List Expr → Inputs
  | _, [] => []
  | i, e :: es => (e, chunk pub i) :: mkIns pub (i + 1) es

theorem mem_mkIns {pub : List WWord} : ∀ {i : Nat} {es : List Expr} {e : Expr} {c : List SlabLin},
    (e, c) ∈ mkIns pub i es → ∃ j, j < es.length ∧ c = chunk pub (i + j) ∧ e ∈ es
  | _, [], _, _, h => by cases h
  | i, x :: es, e, c, h => by
    simp only [mkIns, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨0, by simp, by simp, List.mem_cons_self⟩
    · obtain ⟨j, hj, hc, he⟩ := mem_mkIns h
      exact ⟨j + 1, by simp; omega, by rw [hc]; congr 1; omega, List.mem_cons_of_mem _ he⟩

/-- Storage read entries: key expression, key chunk, value chunk. -/
def mkLoads (pub : List WWord) (ks vs : Nat) : List Expr → List (Expr × List SlabLin × List SlabLin)
  | [] => []
  | k :: rest => (k, chunk pub ks, chunk pub vs) :: mkLoads pub (ks + 1) (vs + 1) rest

def loadIns (ls : List (Expr × List SlabLin × List SlabLin)) : Inputs :=
  ls.map fun (k, _, vc) => (Expr.load .init k, vc)

/-! ## Checks -/

def assertLins (xs ys : List SlabLin) : SlabM Unit := emitRows (List.zipWith SlabAndRow.eqLin xs ys)

@[simp] theorem assertLins_pubIoRev (xs ys : List SlabLin) (s : SlabSt) :
    ((assertLins xs ys).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertLins_sound (w : Nat → BitVec 64) (xs ys : List SlabLin) (hl : xs.length = ys.length) :
    SlabSound w (assertLins xs ys) (fun _ => linsVal w xs = linsVal w ys) := by
  refine (emitRows_sound w _).weaken fun _ h => ?_
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at h
      have hxy := (eqLin_sat_iff w _ _).1 h.1
      show (x.eval w).toNat + 2 ^ 64 * linsVal w xs = (y.eval w).toNat + 2 ^ 64 * linsVal w ys
      rw [hxy, ih ys (by simpa using hl) h.2]

/-- Each Keccak-256 term's digest, through the memo; returns the memo with each term's digest
(the Keccak terms are atoms of everything after the pass). -/
def keccakPass (ins : Inputs) : List Data → SlabM Inputs
  | [] => pure ins
  | ws :: rest => do
    let r ← keccakW ins ws
    keccakPass ((.keccak ws, r.1) :: r.2) rest

/-- Check each expression against its chunk, through the memo; returns the memo. -/
def checkOuts (ins : Inputs) : Inputs → SlabM Inputs
  | [] => pure ins
  | (e, c) :: rest => do
    let r ← compileE ins e
    assertLins r.1 c
    checkOuts r.2 rest

/-- Check each branch condition's direction, through the memo; returns the memo. -/
def checkConds (ins : Inputs) : List (Expr × Bool) → SlabM Inputs
  | [] => pure ins
  | (c, d) :: rest => do
    let r ← compileE ins c
    let f ← isZeroW r.1
    emitRow (SlabAndRow.eqLin f (SlabLin.const (if d then 0#64 else 1#64)))
    checkConds r.2 rest

/-! ## The path circuit -/

structure PathSpec where
  plan : Plan
  conds : List (Expr × Bool)
  outs : List Expr

def PathSpec.size (P : PathSpec) : Nat :=
  4 * (P.plan.base.length + 2 * P.plan.loads.length + P.outs.length)

def PathSpec.nb (P : PathSpec) : Nat := P.plan.base.length
def PathSpec.nl (P : PathSpec) : Nat := P.plan.loads.length

/-- The path circuit's rows after its public words `pub`. One memo serves the whole path: the
Keccak pass, the storage keys, the conditions and the outputs, so a subterm they share is
lowered once. -/
def pathBody (P : PathSpec) (pub : WVec P.size) : SlabM (WVec P.size) := do
  let lds := mkLoads pub.words P.nb (P.nb + P.nl) P.plan.loads
  let m1 ← keccakPass (mkIns pub.words 0 P.plan.base) P.plan.keccaks
  let m2 ← checkOuts m1 (lds.map fun (k, kc, _) => (k, kc))
  let m3 ← checkConds (loadIns lds ++ m2) P.conds
  let _ ← checkOuts m3 (mkIns pub.words (P.nb + 2 * P.nl) P.outs)
  return pub

def lowerPath (P : PathSpec) : SlabM (WVec P.size) := do
  let pub ← allocPubVec P.size
  pathBody P pub

theorem pathBody_run (P : PathSpec) (pub : WVec P.size) (s : SlabSt) :
    ((pathBody P pub).run s).1 = pub := by
  unfold pathBody
  simp only [SlabM.run_bind, SlabM.run_pure]

/-! ## Soundness -/

theorem SlabSound.trivial (w : Nat → BitVec 64) {α : Type} (m : SlabM α) :
    SlabSound w m (fun _ => True) := ⟨fun _ _ => True.intro⟩

theorem SlabSound.and {w : Nat → BitVec 64} {α : Type} {m : SlabM α} {P Q : α → Prop}
    (h1 : SlabSound w m P) (h2 : SlabSound w m Q) : SlabSound w m (fun a => P a ∧ Q a) :=
  ⟨fun s hs => ⟨h1.hold s hs, h2.hold s hs⟩⟩

theorem SlabSound.forall_imp {w : Nat → BitVec 64} {α ι : Type} {m : SlabM α} {H : ι → Prop}
    {P : ι → α → Prop} (h : ∀ i, H i → SlabSound w m (P i)) :
    SlabSound w m (fun a => ∀ i, H i → P i a) :=
  ⟨fun s hs i hi => (h i hi).hold s hs⟩

/-- Each Keccak term's words are supported by the atoms and the Keccak terms before it. -/
def KeccaksOk (keys : List Expr) : List Data → Bool
  | [] => true
  | ws :: rest =>
    ws.whole && ws.toList.all (Supported keys) && KeccaksOk (keys ++ [.keccak ws]) rest

theorem KeccaksOk_mono : ∀ {keys keys' : List Expr}, keys ⊆ keys' → ∀ ks : List Data,
    KeccaksOk keys ks = true → KeccaksOk keys' ks = true
  | _, _, _, [], _ => rfl
  | _, _, hk, ws :: rest, h => by
    simp only [KeccaksOk, Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine ⟨⟨h.1.1, fun e he => Supported_mono hk e (h.1.2 e he)⟩, ?_⟩
    exact KeccaksOk_mono
      (List.append_subset.2 ⟨hk.trans (List.subset_append_left _ _), List.subset_append_right _ _⟩)
      rest h.2

theorem keccakPass_sound (w : Nat → BitVec 64) (env : Env) :
    ∀ (ks : List Data) (ins : Inputs), InputsHold w env ins →
      KeccaksOk (ins.map Prod.fst) ks = true →
      SlabSound w (keccakPass ins ks) (fun ins' =>
        InputsHold w env ins' ∧ ins.map Prod.fst ++ ks.map Expr.keccak ⊆ ins'.map Prod.fst)
  | [], ins, hins, _ => SlabSound.pure w _ ⟨hins, fun x hx => by simpa using hx⟩
  | ws :: rest, ins, hins, hok => by
    simp only [KeccaksOk, Bool.and_eq_true, List.all_eq_true] at hok
    unfold keccakPass
    apply (keccakW_sound w env ins hins ws hok.1.1 hok.1.2).step; intro r hr
    have hsub : ins.map Prod.fst ++ [Expr.keccak ws] ⊆
        ((Expr.keccak ws, r.1) :: r.2).map Prod.fst := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_cons_of_mem _ (hr.keys hx)
      · rw [List.mem_singleton.mp hx]; exact List.mem_cons_self
    refine (keccakPass_sound w env rest _ (hr.memo.cons hr.holds)
      (KeccaksOk_mono hsub rest hok.2)).weaken fun ins' ⟨h1, h2⟩ => ⟨h1, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h2 (List.mem_append_left _ (List.mem_cons_of_mem _ (hr.keys hx)))
    · rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]; exact h2 (List.mem_append_left _ List.mem_cons_self)
      · exact h2 (List.mem_append_right _ hx)

theorem checkOuts_sound (w : Nat → BitVec 64) (env : Env) : ∀ (ins : Inputs),
    InputsHold w env ins → ∀ outs : Inputs,
      (∀ e c, (e, c) ∈ outs → Supported (ins.map Prod.fst) e = true ∧ c.length = 4) →
      SlabSound w (checkOuts ins outs) (fun ins' =>
        (∀ e c, (e, c) ∈ outs → linsVal w c = (e.eval env).toNat) ∧
        InputsHold w env ins' ∧ ins.map Prod.fst ⊆ ins'.map Prod.fst)
  | _, hins, [], _ => SlabSound.pure w _ ⟨fun _ _ h => (by cases h), hins, List.Subset.refl _⟩
  | ins, hins, (e, c) :: rest, hs => by
    unfold checkOuts
    obtain ⟨hse, hc⟩ := hs e c List.mem_cons_self
    apply (compileE_sound w env ins hins e hse).step; intro r hr
    apply (assertLins_sound w r.1 c (by rw [hr.holds.1, hc])).step; intro _ heq
    refine (checkOuts_sound w env r.2 hr.memo rest (fun e' c' h =>
      let h' := hs e' c' (List.mem_cons_of_mem _ h)
      ⟨Supported_mono hr.keys e' h'.1, h'.2⟩)).weaken fun ins' ⟨hr', hm', hk'⟩ => ?_
    refine ⟨?_, hm', hr.keys.trans hk'⟩
    intro e' c' h
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [← heq, hr.holds.2]
    · exact hr' e' c' h

theorem checkConds_sound (w : Nat → BitVec 64) (env : Env) : ∀ (ins : Inputs),
    InputsHold w env ins → ∀ cs : List (Expr × Bool),
      (∀ c ∈ cs, Supported (ins.map Prod.fst) c.1 = true) →
      SlabSound w (checkConds ins cs) (fun ins' =>
        CondsHold env cs ∧ InputsHold w env ins' ∧ ins.map Prod.fst ⊆ ins'.map Prod.fst)
  | _, hins, [], _ => SlabSound.pure w _ ⟨fun _ h => (by cases h), hins, List.Subset.refl _⟩
  | ins, hins, (c, d) :: rest, hs => by
    unfold checkConds
    apply (compileE_sound w env ins hins c (hs _ List.mem_cons_self)).step; intro r hr
    apply (isZeroW_sound w r.1).step; intro f ⟨_, hfv⟩
    apply (emitRow_sound w _).step; intro _ hrow
    refine (checkConds_sound w env r.2 hr.memo rest
      (fun c' h => Supported_mono hr.keys _ (hs c' (List.mem_cons_of_mem _ h)))).weaken
      fun ins' ⟨hr', hm', hk'⟩ => ⟨?_, hm', hr.keys.trans hk'⟩
    intro c' h
    rcases List.mem_cons.mp h with h | h
    · subst h
      rw [eqLin_sat_iff, eval_const] at hrow
      rw [hrow] at hfv
      have hv : linsVal w r.1 = (c.eval env).toNat := hr.holds.2
      show decide (c.eval env ≠ 0) = d
      by_cases h0 : c.eval env = 0
      · have h1 : linsVal w r.1 = 0 := by rw [hv, h0]; rfl
        rw [if_pos h1] at hfv
        cases d
        · simp [h0]
        · simp at hfv
      · have h1 : linsVal w r.1 ≠ 0 := by
          rw [hv]; intro h; exact h0 ((toNat_eq_zero_iff _).mp h)
        rw [if_neg h1] at hfv
        cases d
        · simp at hfv
        · simp [h0]
    · exact hr' c' h

/-! ## The path circuit's statement -/

theorem mkIns_fst (pub : List WWord) : ∀ (i : Nat) (es : List Expr), (mkIns pub i es).map Prod.fst = es
  | _, [] => rfl
  | i, e :: es => by simp [mkIns, mkIns_fst pub (i + 1) es]

theorem mem_mkLoads {pub : List WWord} : ∀ {ks vs : Nat} {ls : List Expr} {k : Expr}
    {kc vc : List SlabLin}, (k, kc, vc) ∈ mkLoads pub ks vs ls →
      ∃ j, j < ls.length ∧ kc = chunk pub (ks + j) ∧ vc = chunk pub (vs + j) ∧ k ∈ ls
  | _, _, [], _, _, _, h => by cases h
  | ks, vs, x :: ls, k, kc, vc, h => by
    simp only [mkLoads, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨0, by simp, by simp, by simp, List.mem_cons_self⟩
    · obtain ⟨j, hj, hk, hv, hm⟩ := mem_mkLoads h
      exact ⟨j + 1, by simp; omega, by rw [hk]; congr 1; omega, by rw [hv]; congr 1; omega,
        List.mem_cons_of_mem _ hm⟩

theorem loadIns_fst (ls : List (Expr × List SlabLin × List SlabLin)) :
    (loadIns ls).map Prod.fst = ls.map fun (k, _, _) => Expr.load .init k := by
  simp [loadIns]

theorem mkLoads_keys (pub : List WWord) : ∀ (ks vs : Nat) (ls : List Expr),
    (mkLoads pub ks vs ls).map (fun (k, _, _) => k) = ls
  | _, _, [] => rfl
  | ks, vs, x :: ls => by simp [mkLoads, mkLoads_keys pub (ks + 1) (vs + 1) ls]

theorem mkLoads_map_load (pub : List WWord) : ∀ (ks vs : Nat) (ls : List Expr),
    (mkLoads pub ks vs ls).map (fun (k, _, _) => Expr.load .init k) = ls.map (Expr.load .init)
  | _, _, [] => rfl
  | ks, vs, x :: ls => by simp [mkLoads, mkLoads_map_load pub (ks + 1) (vs + 1) ls]

def PathSpec.keys1 (P : PathSpec) : List Expr := P.plan.base ++ P.plan.keccaks.map Expr.keccak
def PathSpec.keys2 (P : PathSpec) : List Expr :=
  P.keys1 ++ P.plan.loads.map (Expr.load .init)

/-- The lowering accepts the path's expressions. -/
def PathSpec.Ok (P : PathSpec) : Bool :=
  KeccaksOk P.plan.base P.plan.keccaks && P.plan.loads.all (Supported P.keys1) &&
    P.conds.all (fun c => Supported P.keys2 c.1) && P.outs.all (Supported P.keys2)

/-- What the published words claim about an environment: the atoms are the published atom
words, and storage holds each published read word at its published key. -/
structure PathHyp (w : Nat → BitVec 64) (env : Env) (P : PathSpec) (pub : List WWord) : Prop where
  atoms : InputsHold w env (mkIns pub 0 P.plan.base)
  reads : ∀ k kc vc, (k, kc, vc) ∈ mkLoads pub P.nb (P.nb + P.nl) P.plan.loads →
    (env.store (Nat.toU256 (linsVal w kc))).toNat = linsVal w vc

/-- What the circuit then guarantees: the path's conditions hold, each published key is the key
the path reads, and each published output is the path's value. -/
structure PathConcl (w : Nat → BitVec 64) (env : Env) (P : PathSpec) (pub : List WWord) : Prop where
  conds : CondsHold env P.conds
  keys : ∀ k kc vc, (k, kc, vc) ∈ mkLoads pub P.nb (P.nb + P.nl) P.plan.loads →
    linsVal w kc = (k.eval env).toNat
  outs : ∀ e c, (e, c) ∈ mkIns pub (P.nb + 2 * P.nl) P.outs → linsVal w c = (e.eval env).toNat

theorem lowerPath_body_sound (w : Nat → BitVec 64) (P : PathSpec) (hok : P.Ok = true)
    (pub : WVec P.size) (env : Env) (hyp : PathHyp w env P pub.words) :
    SlabSound w (pathBody P pub) (fun _ => PathConcl w env P pub.words) := by
  simp only [PathSpec.Ok, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨⟨hk, hl⟩, hc⟩, ho⟩ := hok
  have hlen : pub.words.length = P.size := pub.len_eq
  have hsize : P.size = 4 * (P.nb + 2 * P.nl + P.outs.length) := rfl
  have hnl : P.nl = P.plan.loads.length := rfl
  unfold pathBody
  apply (keccakPass_sound w env P.plan.keccaks _ hyp.atoms (by rw [mkIns_fst]; exact hk)).step
  intro m1 ⟨hm1, hk1⟩
  rw [mkIns_fst] at hk1
  apply (checkOuts_sound w env m1 hm1 _ ?_).step
  · intro m2 ⟨hkeys, hm2, hk2⟩
    have hkeysC : ∀ k kc vc, (k, kc, vc) ∈ mkLoads pub.words P.nb (P.nb + P.nl) P.plan.loads →
        linsVal w kc = (k.eval env).toNat := by
      intro k kc vc hm
      exact hkeys k kc (List.mem_map.mpr ⟨(k, kc, vc), hm, rfl⟩)
    have hins2 : InputsHold w env
        (loadIns (mkLoads pub.words P.nb (P.nb + P.nl) P.plan.loads) ++ m2) := by
      refine InputsHold.append ?_ hm2
      intro e c hm
      simp only [loadIns, List.mem_map, Prod.mk.injEq] at hm
      obtain ⟨⟨k, kc, vc⟩, hmem, rfl, rfl⟩ := hm
      obtain ⟨j, hj, _, hvc, _⟩ := mem_mkLoads hmem
      refine ⟨by rw [hvc]; apply chunk_length; rw [hlen, hsize]; omega, ?_⟩
      rw [← hyp.reads k kc vc hmem, hkeysC k kc vc hmem, toU256_toNat]
      rfl
    have hk2' : P.keys2 ⊆
        (loadIns (mkLoads pub.words P.nb (P.nb + P.nl) P.plan.loads) ++ m2).map Prod.fst := by
      rw [List.map_append, loadIns_fst, mkLoads_map_load]
      exact List.append_subset.2 ⟨(hk1.trans hk2).trans (List.subset_append_right _ _),
        List.subset_append_left _ _⟩
    apply (checkConds_sound w env _ hins2 P.conds
      (fun c hm => Supported_mono hk2' _ (hc c hm))).step
    intro m3 ⟨hconds, hm3, hk3⟩
    apply (checkOuts_sound w env m3 hm3 _ ?_).step
    · intro _ ⟨houts, _, _⟩
      exact SlabSound.pure w _ ⟨hconds, hkeysC, houts⟩
    · intro e c hm
      obtain ⟨j, hj, hcj, he⟩ := mem_mkIns hm
      refine ⟨Supported_mono (hk2'.trans hk3) _ (ho e he), ?_⟩
      rw [hcj]; apply chunk_length; rw [hlen, hsize]; omega
  · intro e c hm
    simp only [List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨⟨k, kc, vc⟩, hmem, rfl, rfl⟩ := hm
    obtain ⟨j, hj, hkc, _, hkm⟩ := mem_mkLoads hmem
    refine ⟨Supported_mono hk1 _ (hl k hkm), ?_⟩
    rw [hkc]; apply chunk_length; rw [hlen, hsize]; omega

/-! ## Public words -/

/-- A builder that publishes no word. -/
def NoPub {α : Type} (m : SlabM α) : Prop := ∀ s, (m.run s).2.pubIoRev = s.pubIoRev

theorem NoPub.pure {α : Type} (a : α) : NoPub (Pure.pure a : SlabM α) := fun _ => rfl

theorem NoPub.bind {α β : Type} {m : SlabM α} {k : α → SlabM β} (hm : NoPub m)
    (hk : ∀ a, NoPub (k a)) : NoPub (m >>= k) := by
  intro s
  simp only [SlabM.run_bind]
  rw [hk, hm]

theorem NoPub.of {α : Type} {m : SlabM α} (h : ∀ s, (m.run s).2.pubIoRev = s.pubIoRev) : NoPub m := h

theorem materializeW_noPub (ls : List SlabLin) : NoPub (materializeW ls) :=
  materializeW_pubIoRev ls

theorem selectW_noPub (f : SlabLin) (as bs : List SlabLin) : NoPub (selectW f as bs) := by
  unfold selectW
  refine NoPub.bind (materializeW_noPub _) fun fw => ?_
  refine NoPub.bind (NoPub.of (isNonZeroMaskW_pubIoRev _)) fun m => ?_
  refine NoPub.bind (NoPub.of (andW_pubIoRev _ _)) fun d => ?_
  exact NoPub.pure _

theorem op1L_noPub (o : Op1) (x : List SlabLin) : NoPub (op1L o x) := by
  cases o with
  | iszero => exact NoPub.bind (NoPub.of (isZeroW_pubIoRev _)) fun _ => NoPub.pure _
  | not => exact NoPub.pure _
  | clz => exact NoPub.of (fun s => by simp [op1L, clzL])
  | blobhash | blockhash => exact NoPub.pure _

theorem op2L_noPub (o : Op2) (a b : Expr) (x y : List SlabLin) : NoPub (op2L o a b x y) := by
  cases o <;> simp only [op2L]
  case add => exact NoPub.of (addW_pubIoRev _ _)
  case sub | lt | gt =>
    exact NoPub.bind (NoPub.of (subW_pubIoRev _ _)) fun _ => NoPub.pure _
  case eq => exact NoPub.bind (NoPub.of (isZeroW_pubIoRev _)) fun _ => NoPub.pure _
  case and => exact NoPub.of (andW_pubIoRev _ _)
  case xor => exact NoPub.pure _
  case or => exact NoPub.bind (NoPub.of (andW_pubIoRev _ _)) fun _ => NoPub.pure _
  case mul => exact NoPub.of (mulL_pubIoRev _ _)
  case div | mod => exact NoPub.bind (NoPub.of (divModL_pubIoRev _ _)) fun _ => NoPub.pure _
  case sdiv => exact NoPub.of (sdivL_pubIoRev _ _)
  case smod => exact NoPub.of (smodL_pubIoRev _ _)
  case exp =>
    split
    · exact NoPub.of (expK_pubIoRev _ _)
    · exact NoPub.pure _
  case shl =>
    split
    · exact NoPub.of (shlK_pubIoRev _ _)
    · exact NoPub.of (shlL_pubIoRev _ _)
  case shr =>
    split
    · exact NoPub.of (shrK_pubIoRev _ _)
    · exact NoPub.of (shrL_pubIoRev _ _)
  case sar =>
    split
    · exact NoPub.of (sarK_pubIoRev _ _)
    · exact NoPub.of (sarL_pubIoRev _ _)
  case byte =>
    split
    · exact NoPub.of (byteK_pubIoRev _ _)
    · exact NoPub.of (byteL_pubIoRev _ _)
  case signextend =>
    split
    · exact NoPub.of (signextendK_pubIoRev _ _)
    · exact NoPub.of (signextendL_pubIoRev _ _)
  case slt => exact NoPub.of (fun s => by simp [sltL])
  case sgt => exact NoPub.of (fun s => by simp [sgtL, sltL])

theorem op3L_noPub (o : Op3) (x y z : List SlabLin) : NoPub (op3L o x y z) := by
  cases o with
  | addmod => exact NoPub.of (addmodL_pubIoRev _ _ _)
  | mulmod => exact NoPub.of (mulmodL_pubIoRev _ _ _)

theorem readThroughW_noPub (key k v old : List SlabLin) : NoPub (readThroughW key k v old) :=
  NoPub.bind (NoPub.of (isZeroW_pubIoRev _)) fun _ => selectW_noPub _ _ _

theorem compileE_noPub (ins : Inputs) (e : Expr) : NoPub (compileE ins e) := by
  unfold compileE
  split
  · exact NoPub.pure _
  · split
    · exact NoPub.pure _
    · exact NoPub.bind (compileE_noPub ins _) fun _ =>
        NoPub.bind (op1L_noPub _ _) fun _ => NoPub.pure _
    · exact NoPub.bind (compileE_noPub ins _) fun ra =>
        NoPub.bind (compileE_noPub ra.2 _) fun _ =>
        NoPub.bind (op2L_noPub _ _ _ _ _) fun _ => NoPub.pure _
    · exact NoPub.bind (compileE_noPub ins _) fun ra =>
        NoPub.bind (compileE_noPub ra.2 _) fun rb =>
        NoPub.bind (compileE_noPub rb.2 _) fun _ =>
        NoPub.bind (op3L_noPub _ _ _ _) fun _ => NoPub.pure _
    · exact NoPub.bind (compileE_noPub ins _) fun rx =>
        NoPub.bind (compileE_noPub rx.2 _) fun rk =>
        NoPub.bind (compileE_noPub rk.2 _) fun rv =>
        NoPub.bind (compileE_noPub rv.2 _) fun _ =>
        NoPub.bind (readThroughW_noPub _ _ _ _) fun _ => NoPub.pure _
    · exact NoPub.pure _
termination_by sizeOf e

/-- A builder that emits no multiplication row. -/
def NoMul {α : Type} (m : SlabM α) : Prop := ∀ s, (m.run s).2.mulRowsRev = s.mulRowsRev

theorem NoMul.pure {α : Type} (a : α) : NoMul (Pure.pure a : SlabM α) := fun _ => rfl

theorem NoMul.bind {α β : Type} {m : SlabM α} {k : α → SlabM β} (hm : NoMul m)
    (hk : ∀ a, NoMul (k a)) : NoMul (m >>= k) := by
  intro s
  simp only [SlabM.run_bind]
  rw [hk, hm]

theorem NoMul.build {α : Type} {m : SlabM α} (h : NoMul m) : (SlabM.build m).mulRows = [] := by
  show (m.run SlabSt.empty).2.mulRowsRev.reverse = []
  rw [h]; rfl

theorem materializeW_noMul : ∀ ls : List SlabLin, NoMul (materializeW ls)
  | [] => NoMul.pure _
  | a :: as => by
    unfold materializeW
    exact NoMul.bind (fun _ => rfl) fun _ => NoMul.bind (fun _ => rfl) fun _ =>
      NoMul.bind (materializeW_noMul as) fun _ => NoMul.pure _

theorem wordMsgW_noMul (ls : List SlabLin) : NoMul (wordMsgW ls) := by
  unfold wordMsgW
  refine NoMul.bind (materializeW_noMul _) fun _ => ?_
  refine NoMul.bind (fun _ => rfl) fun _ => ?_
  refine NoMul.bind (fun _ => rfl) fun _ => ?_
  refine NoMul.bind (fun _ => rfl) fun _ => ?_
  refine NoMul.bind (fun _ => rfl) fun _ => ?_
  exact NoMul.pure _

theorem wordMsgW_noPub (ls : List SlabLin) : NoPub (wordMsgW ls) := by
  unfold wordMsgW
  refine NoPub.bind (materializeW_noPub _) fun _ => ?_
  refine NoPub.bind (NoPub.of (PanZk.Keccak.Keccak256Slab.bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (PanZk.Keccak.Keccak256Slab.bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (PanZk.Keccak.Keccak256Slab.bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (PanZk.Keccak.Keccak256Slab.bswap64W_pubIoRev _)) fun _ => ?_
  exact NoPub.pure _

theorem dataMsgW_noPub : ∀ (ins : Inputs) (ws : List Expr), NoPub (dataMsgW ins ws)
  | _, [] => NoPub.pure _
  | ins, w :: ws => by
    unfold dataMsgW
    exact NoPub.bind (compileE_noPub ins w) fun r => NoPub.bind (wordMsgW_noPub _) fun _ =>
      NoPub.bind (dataMsgW_noPub r.2 ws) fun _ => NoPub.pure _

theorem keccakW_noPub (ins : Inputs) (ws : Data) : NoPub (keccakW ins ws) := by
  unfold keccakW
  refine NoPub.bind (dataMsgW_noPub _ _) fun _ => ?_
  refine NoPub.bind (NoPub.of (PanZk.Keccak.Keccak256Slab.keccak256FlatW_pubIoRev _ _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (PanZk.Keccak.Keccak256Slab.bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (PanZk.Keccak.Keccak256Slab.bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (PanZk.Keccak.Keccak256Slab.bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (PanZk.Keccak.Keccak256Slab.bswap64W_pubIoRev _)) fun _ => ?_
  exact NoPub.pure _

theorem keccakPass_noPub : ∀ (ins : Inputs) (ks : List Data), NoPub (keccakPass ins ks)
  | _, [] => NoPub.pure _
  | ins, ws :: rest => by
    unfold keccakPass
    exact NoPub.bind (keccakW_noPub ins ws) fun _ => keccakPass_noPub _ rest

theorem checkOuts_noPub : ∀ (ins : Inputs) (outs : Inputs), NoPub (checkOuts ins outs)
  | _, [] => NoPub.pure _
  | ins, (e, c) :: rest => by
    unfold checkOuts
    exact NoPub.bind (compileE_noPub ins e) fun r =>
      NoPub.bind (NoPub.of (assertLins_pubIoRev _ _)) fun _ => checkOuts_noPub r.2 rest

theorem checkConds_noPub : ∀ (ins : Inputs) (cs : List (Expr × Bool)), NoPub (checkConds ins cs)
  | _, [] => NoPub.pure _
  | ins, (c, d) :: rest => by
    unfold checkConds
    exact NoPub.bind (compileE_noPub ins c) fun r =>
      NoPub.bind (NoPub.of (isZeroW_pubIoRev _)) fun _ =>
      NoPub.bind (NoPub.of (emitRow_pubIoRev _)) fun _ => checkConds_noPub r.2 rest

theorem pathBody_noPub (P : PathSpec) (pub : WVec P.size) : NoPub (pathBody P pub) :=
  NoPub.bind (keccakPass_noPub _ _) fun _ => NoPub.bind (checkOuts_noPub _ _) fun _ =>
    NoPub.bind (checkConds_noPub _ _) fun _ => NoPub.bind (checkOuts_noPub _ _) fun _ => NoPub.pure _

/-- **The path circuit's statement.** Every witness satisfying the circuit publishes words
`pub` such that, for every environment whose atoms and entry storage agree with the published
words, the path's conditions hold, the published keys are the keys the path reads, and the
published outputs are the path's writes and returned words. -/
theorem lowerPath_sound (w : Nat → BitVec 64) (P : PathSpec) (hok : P.Ok = true) :
    SlabSoundPub w (lowerPath P) (fun pub => pub.vals w)
      (fun pub => ∀ env, PathHyp w env P pub.words → PathConcl w env P pub.words) := by
  unfold lowerPath
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w P.size) (fun pub s => pathBody_noPub P pub s)
    (fun pub s => by rw [pathBody_run]) ?_
  intro pub _
  refine (SlabSound.and (⟨fun s _ => pathBody_run P pub s⟩ : SlabSound w _ (fun r => r = pub))
    (SlabSound.forall_imp fun env hyp => lowerPath_body_sound w P hok pub env hyp)).weaken ?_
  rintro r ⟨rfl, h⟩
  exact h

end Dreggference.Evm.Sym
