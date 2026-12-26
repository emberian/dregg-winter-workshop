-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CyclePool
import PanZk.Zkvm.CycleSegment

/-! # Tree registrations whose Step runs a whole block

A Step extends the rolling digest once per lane. The last state and public
words alone do not determine the intermediate states, so one call to
`stepDigest` on them would give the wrong statement. We include the four
digest words in the state of the induction. The block relation then checks
the complete roll, and the Join relation checks the two incoming digests.
This is a change of coordinates on frames, with no change to receipt bytes.
-/
namespace PanZk.Zkvm.CycleResidualSound

open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter PanZk.Zkvm.CycleWork
open PanZk.Zkvm.CycleBase (ι)
open PanZk.Zkvm.CycleStep (StepKey)
open PanZk.Zkvm.CycleLanes (Block Hashed)
open PanZk.Zkvm.CyclePool (Pool)
open PanZk.Zkvm.LineFold

set_option autoImplicit false

/-- The seven already decoded words of a key digest. -/
def words (d : Digest) : List UInt64 := List.ofFn fun i => UInt64.ofBitVec (d i)

/-- The statement of a tree receipt, following the append order of
`Cycle::public`. The suffix is the encoded counter and carry. -/
def publicWords (k : KeyList ι) (work : List UInt64) (kind : UInt64) (suffix : List UInt64) :=
  work ++ (kind :: (words (k.digest .step) ++ words (k.digest (.join .closed)) ++
    words (k.digest (.join .shared)) ++ suffix))

private theorem after_work (xs ys : List UInt64) (n : Nat) :
    (xs ++ ys).getD (xs.length + n) 0 = ys.getD n 0 := by
  simp [List.getD, List.getElem?_append_right]

/-- Offsets 1, 8 and 15 read the Step and both Join digests, independently
of the preceding work statement or the following counter and carry. -/
theorem public_carries (k : KeyList ι) (work : List UInt64) (kind : UInt64) (suffix : List UInt64) :
    CycleStep.carries k (fun i => (publicWords k work kind suffix).getD i 0) work.length := by
  intro m
  simp only [publicWords, Nat.add_assoc, after_work]
  match m with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ =>
    exact ⟨rfl, rfl, rfl⟩

#assert_std_axioms public_carries

def stamp (d : Hash) (s : List Word) := [d 0, d 1, d 2, d 3] ++ s

def digest (s : List Word) : Hash := fun i => s.getD i.val 0

theorem digest_stamp (d : Hash) (s : List Word) : digest (stamp d s) = d := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

def mark (f : Frame) : Frame := {f with state := stamp f.digest f.state}
def strip (f : Frame) : Frame := {f with state := f.state.drop 4}

@[simp] theorem strip_mark (f : Frame) : strip (mark f) = f := rfl

def project (p : Pending ι) : Pending ι := {p with frame := strip p.frame}
def change (fn : Frame → Frame) (c : Child ι) : Child ι := {c with frame := fn c.frame}

variable {A H O Pf : Type} {deg : Nat}

def tagged (e : Experiment A ι) : Experiment A ι where
  start a s := e.start a (s.drop 4) ∧ digest s = leafDigest keccakP12 (s.drop 4)
  shell ts d a f n y := mark (strip f) = f ∧ e.shell ts d a (strip f) n y
  pending ts d a f n y x w c := mark (strip f) = f ∧ e.pending ts d a (strip f) n y x w c
  pooled ps a := (∀ p ∈ ps, mark (strip p.frame) = p.frame) ∧ e.pooled (ps.map project) a
  openBad := e.openBad

theorem decision_iff (e : Experiment A ι) (k : KeyList ι) (a : A) (f : Frame) (κ : Kind)
    (n : Counter) (coins : List E) :
    Decision k (tagged e) a (mark f) κ n coins ↔ Decision k e a f κ n coins := by
  simp [Decision, tagged]

/-- Adding the digest coordinates neither creates nor removes accepted
openings in this experiment, even at an exceptional opening coin. -/
theorem openFailure_iff (e : Experiment A ι) (k : KeyList ι) (κ : Kind)
    (n : Counter) (coins : List E) :
    OpenFailure (tagged e) k κ n coins ↔ OpenFailure e k κ n coins := by
  constructor
  · rintro ⟨bad, a, f, y, has, ⟨_, sh⟩, last⟩
    exact ⟨bad, a, strip f, y, has, sh, last⟩
  · rintro ⟨bad, a, f, y, has, sh, last⟩
    exact ⟨bad, a, mark f, y, has, ⟨rfl, sh⟩, last⟩

theorem failure_iff (e : Experiment A ι) (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop) (L : Leaf) (H : Compress) (G : Combine)
    (k : KeyList ι) (play : Play ι deg) (κ : Kind) (n : Counter) (coins : List E) :
    Failure (tagged e) R J L H G k play κ n coins ↔ Failure e R J L H G k play κ n coins := by
  unfold Failure
  rw [openFailure_iff]

#assert_std_axioms openFailure_iff failure_iff

def advance : Compress := fun _ _ t => digest t

def step (sk : StepKey) (s x t : List Word) : Prop :=
  Block (Hashed.Relation (portHash keccakP12) sk.c sk.p sk.hs) (stepDigest keccakP12)
    sk.y.copies ⟨s.drop 4, [], digest s⟩ ⟨t.drop 4, x, digest t⟩

def merge (j : CycleJoin.JoinKey) (l r x t : List Word) : Prop :=
  j.J keccakP12 (l.drop 4) (r.drop 4) x (t.drop 4) ∧
    joinDigest keccakP12 (digest l) (digest r) x (t.drop 4) = digest t

def combine : Combine := fun _ _ _ t => digest t

theorem mark_step (sk : StepKey) {g f : Frame}
    (run : Block (Hashed.Relation (portHash keccakP12) sk.c sk.p sk.hs)
      (stepDigest keccakP12) sk.y.copies g f) :
    step sk (mark g).state f.pub (mark f).state ∧
      advance g.digest f.pub (mark f).state = f.digest := by
  refine ⟨?_, digest_stamp _ _⟩
  unfold step mark
  simp only [digest_stamp]
  exact run

theorem mark_comb {j : CycleJoin.JoinKey} {gs : List Frame} {f : Frame}
    (h : Comb (j.J keccakP12) (joinDigest keccakP12) gs f) :
    Comb (merge j) combine (gs.map mark) (mark f) := by
  induction h with
  | last hj hd =>
    apply Comb.last
    · simp only [merge, mark, digest_stamp]
      exact ⟨hj, hd⟩
    · exact digest_stamp _ _
  | @next l r f gs s x d hj hd _ ih =>
    apply Comb.next (s := stamp d s) (x := x) (d := d)
    · simp only [merge, mark, digest_stamp]
      exact ⟨hj, hd⟩
    · exact digest_stamp _ _
    · exact ih

theorem map_stacked (fn : Frame → Frame) (cs : List (Child ι)) (past : List E) :
    stacked past (cs.map (change fn)) = stacked past cs := by
  induction cs generalizing past with
  | nil => rfl
  | cons c cs ih => exact ih _

theorem map_drawn (fn : Frame → Frame) (cs : List (Child ι)) (past : List E) :
    drawn past (cs.map (change fn)) = drawn past cs := by
  induction cs generalizing past with
  | nil => rfl
  | cons c cs ih => exact ih _

def changePair (fn : Frame → Frame) (q : List E × Child ι) := (q.1, change fn q.2)

theorem map_placed (fn : Frame → Frame) (cs : List (Child ι)) (past : List E) :
    placed past (cs.map (change fn)) = (placed past cs).map (changePair fn) := by
  induction cs generalizing past with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, placed, ih]; rfl

theorem map_fan {k : KeyList ι} {play : Play ι deg} {cs : List (Child ι)}
    {past ss : List E} {out : Carry ι} (h : Fan k play past cs ss out) :
    Fan k play past (cs.map (change mark)) ss out := by
  obtain ⟨m, ms, links, merges⟩ := h
  refine ⟨m, ms, ?_, by rw [map_drawn]; exact merges⟩
  have liftLinks {pre : List E} {us : List (Child ι)} {ws : List (Carry ι)}
      (hs : Links k play pre us ws) : Links k play pre (us.map (change mark)) ws := by
    induction hs with
    | nil => exact .nil
    | cons link _ ih => exact .cons link ih
  exact liftLinks links

theorem map_pool (e : Experiment A ι) (k : KeyList ι) (a : A) (cs : List (Child ι))
    (h : e.pooled ((placed [] cs).map (Child.pending k)) a) :
    (tagged e).pooled ((placed [] (cs.map (change mark))).map (Child.pending k)) a := by
  rw [map_placed]
  constructor
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hq
    rfl
  · simp only [List.map_map]
    exact h

#assert_std_axioms decision_iff mark_step mark_comb map_fan map_pool


/-- The receiver takes both static maps from the same decoded key as the
child verifier. A missing key is excluded by the lookup check below. -/
def mapsAt (P : Pool A ι H O Pf) (d : Digest) : Maps ι :=
  match P.key d with
  | some (_, key) => key.maps P.consts (key.cycle P.g)
  | none => ⟨fun _ => 0, fun _ => 0⟩

/-- Four kinds in order, with the arities taken from the two Join layouts. -/
def keys (P : Pool A ι H O Pf) (ds : Nat → Digest) (t : CycleJoin.Tree)
    (zero : (mapsAt P (ds 0)).weight (fun _ => 0) = 0) : KeyList ι where
  sel := CycleStep.treeSel
  maps n := mapsAt P (ds n)
  digests := ds
  fans n := if n = 2 then t.j2.fan else if n = 3 then t.j4.fan else n
  zero := zero

theorem registered (P : Pool A ι H O Pf) (ds : Nat → Digest) (t : CycleJoin.Tree)
    (zero : (mapsAt P (ds 0)).weight (fun _ => 0) = 0)
    (lookup : ∀ κ : Kind, ∃ sh key, P.key (ds κ.index) = some (sh, key) ∧ key.taps = P.g.taps3) :
    CycleUnified.Registered (keys P ds t zero) P.parts := by
  intro κ _ sh key hk
  change P.key (ds κ.index) = some (sh, key) at hk
  obtain ⟨sh', key', he, ht⟩ := lookup κ
  rw [hk] at he
  cases he
  refine ⟨ht, ?_⟩
  change mapsAt P (ds κ.index) = key.maps P.consts (key.cycle P.g)
  rw [mapsAt, hk]

/-- An experiment with the unified child verifier, pooled equations,
and the four table predicates of the registered tree. -/
def experiment (P : Pool A ι H O Pf) (bad : Prop) (k : KeyList ι) (play : Play ι deg)
    (b : CycleBase.BaseKey) (sk : StepKey) (t : CycleJoin.Tree) : Experiment A ι :=
  CycleJoin.treeExp keccakP12
    {P.parts.verifier.alone with pooled := P.pooled, openBad := bad}
    k play (b.Allows keccakP12) (CycleBase.baseShell keccakP12 b)
    (CycleStep.stepShell k play keccakP12 sk P.parts.records) t P.parts.records

/-- Extraction is still a cryptographic input. It concerns the *original*
frames as read at the statement and pins. The extra coordinates used by
the induction require no stronger extraction hypothesis. -/
theorem resolve_pool (P : Pool A ι H O Pf) (k : KeyList ι) (e : Experiment A ι)
    (hp : e.pooled = P.pooled) (reg : CycleUnified.Registered k P.parts)
    (pe : CyclePool.PoolExtraction k P e) (a : A) (cs : List (Child ι))
    (exactAnswers : ∀ c ∈ cs, k.Has c.kind ∧ c.w = (k.of c.kind).weight c.x ∧
      c.c = (k.of c.kind).correction c.x)
    (pool : (tagged e).pooled ((placed [] cs).map (Child.pending k)) a) :
    (tagged e).openBad ∨ ∀ q ∈ placed [] cs, (tagged e).shell q.1 (k.digest q.2.kind) a
      q.2.frame q.2.count q.2.carry := by
  have resolved := CyclePool.resolve2_field k P e hp reg pe a (cs.map (change strip))
  have ok := resolved (by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact exactAnswers r hr) (by
      rw [map_placed, List.map_map]
      have held := pool.2
      rw [List.map_map] at held
      exact held)
  rcases ok with bad | ok
  · exact .inl bad
  · right
    intro q hq
    rw [map_placed] at ok
    exact ⟨pool.1 _ (List.mem_map_of_mem hq), ok _ (List.mem_map_of_mem hq)⟩

/-- All six fields at the repeated Step and the two Join programs. The
key data specify the registration. The remaining protocol hypotheses
are child extraction, closure of the pooled opening, and charging its
exceptional coins to this experiment. -/
theorem residual (P : Pool A ι H O Pf) (bad : Prop) (ds : Nat → Digest)
    (play : Play ι deg) (b : CycleBase.BaseKey) (sk : StepKey) (t : CycleJoin.Tree)
    (zero : (mapsAt P (ds 0)).weight (fun _ => 0) = 0)
    (lookup : ∀ κ : Kind, ∃ sh key, P.key (ds κ.index) = some (sh, key) ∧ key.taps = P.g.taps3)
    (hd : CycleJoin.Distinct (keys P ds t zero))
    (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0)
    (hmul : sk.c.mulRows = []) (hk : 0 < sk.y.copies) (hs0 : 0 < sk.p.stateOut.length)
    (hlen : sk.p.stateIn.length = sk.p.stateOut.length) (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (jmul : t.j2.c.mulRows = []) (js0 : 0 < t.j2.p.stateOut.length)
    (jlen : t.j2.p.stateIn.length = 2 * t.j2.p.stateOut.length)
    (jports : ∀ q ∈ t.j2.hs, q.output.length ≤ 17)
    (hk2 : 0 < t.j2.y.copies) (hk4 : 0 < t.j4.y.copies)
    (hg : P.g.Fits) (hgs : sk.geo = P.g) (hgj : t.j2.geo = P.g)
    (ext : CycleResolve.Extraction (keys P ds t zero) P.parts.verifier
      (experiment P bad (keys P ds t zero) play b sk t))
    (closes : CyclePool.Closes P)
    (charge : ∀ pf ms, P.pool pf ms → P.poolBad pf ms → bad) :
    Residual (step sk) (merge t.j2) digest advance combine (keys P ds t zero) play
      (tagged (experiment P bad (keys P ds t zero) play b sk t)) := by
  let k := keys P ds t zero
  let e := experiment P bad k play b sk t
  let seed := {P.parts.verifier.alone with pooled := P.pooled, openBad := bad}
  let base := CycleBase.registered seed (k.digest .base) (b.Allows keccakP12) (CycleBase.baseShell keccakP12 b)
  let stepped := CycleStep.stepped base k play keccakP12 sk P.parts.records
  let joined := CycleJoin.joined stepped k play keccakP12 t.j2 P.parts.records
  have reg := registered P ds t zero lookup
  have pe := CyclePool.pool_extraction k P e ext closes charge
  refine ⟨?_, ?_, ?_, ?_, ?_, resolve_pool P k e rfl reg pe⟩
  · apply base_of_neutral
    intro tape a f n y sh
    obtain ⟨he, h⟩ := sh
    have hb := CycleStep.withShell_other hd.base_step
      (CycleStep.withShell_other hd.base_join (CycleStep.withShell_other hd.base_shared h))
    obtain ⟨s, st, state, dg, size, carry⟩ := CycleBase.base_field keccakP12 seed k b
      (b.Allows keccakP12) (fun _ h => h) hs hwidth tape a _ n y hb
    refine ⟨(mark (strip f)).state, ?_, congrArg Frame.state he.symm, (digest_stamp _ _).symm, size, carry⟩
    constructor
    · change b.Allows keccakP12 (strip f).state
      rw [state]
      exact st
    · change digest (stamp (strip f).digest (strip f).state) = leafDigest keccakP12 (strip f).state
      rw [digest_stamp, state, dg]
  · intro _ tape a f n y sh
    obtain ⟨he, h⟩ := sh
    have hb := CycleStep.withShell_other hd.step_join (CycleStep.withShell_other hd.step_shared h)
    obtain ⟨u,v,past,g,old,κ,prev,x,w,c,ht,link,size,run,pend⟩ :=
      CycleStep.block_field keccakP12 base k play sk P.parts.records [] rfl (CycleStep.Geo.below_nil _)
        hmul hk hs0 hlen hports (hgs ▸ hg) (hgs ▸ P.parts.reads hg) tape a _ n y hb
    have rel := mark_step sk run
    rw [he] at rel
    exact ⟨u,v,past,mark g,old,κ,prev,x,w,c,ht,link,size,rel.1,rel.2,rfl,pend⟩
  · intro _ tape a f n y sh
    obtain ⟨he, h⟩ := sh
    obtain ⟨cs,ss,arity,ht,fan,size,comb,pend⟩ :=
      CycleJoin.join_field keccakP12 stepped k play t.j2 P.parts.records [] rfl (CycleStep.Geo.below_nil _)
        rfl jmul js0 jlen jports hk2 (hgj ▸ hg) (hgj ▸ P.parts.reads hg)
        tape a _ n y (CycleStep.withShell_other hd.join_shared h)
    refine ⟨cs.map (change mark), ss, by rw [List.length_map]; exact arity,
      by rw [map_stacked, map_drawn]; exact ht, by rw [map_stacked]; exact map_fan fan,
      by rw [List.map_map, List.length_map]; exact size, ?_, ?_⟩
    · have hm := mark_comb comb
      rw [he, List.map_map] at hm
      rw [List.map_map]
      exact hm
    · rw [map_placed]
      intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact ⟨rfl, pend r hr⟩
  · intro _ tape a f n y sh
    obtain ⟨he, h⟩ := sh
    obtain ⟨cs,ss,arity,ht,fan,size,comb,pool⟩ :=
      CycleJoin.shared_field keccakP12 joined k play t.j4 [] rfl (CycleStep.Geo.below_nil _) rfl
        (by rw [t.same_c]; exact jmul) (by rw [t.same_p]; exact js0)
        (by rw [t.same_p]; exact jlen) (by rw [t.same_hs]; exact jports) hk4 tape a _ n y h
    refine ⟨cs.map (change mark), ss, by rw [List.length_map]; exact arity,
      by rw [map_stacked, map_drawn]; exact ht, by rw [map_stacked]; exact map_fan fan,
      by rw [List.map_map, List.length_map]; exact size, ?_, map_pool e k a cs pool⟩
    rw [t.same_J] at comb
    have hm := mark_comb comb
    rw [he, List.map_map] at hm
    rw [List.map_map]
    exact hm
  · intro tape a f n y x κ has pend
    obtain ⟨he, hp⟩ := pend
    exact (CycleResolve.resolve_field k P.parts.verifier e rfl (CycleUnified.split k P.parts reg)
      ext tape a _ n y x κ has hp).imp_right fun h => ⟨he, h⟩

#assert_std_axioms registered resolve_pool residual

open PanZk.Zkvm.CycleSegment

/-- The layout of the segment fragment embedded by EndpointIvc. Its four
input and output commitment words are shared with the lane's hash ports.
Word indices in the fragment are local to the Lean program. -/
structure Layout (sk : StepKey) (ρ : Nat → Nat) : Prop where
  rows : ∀ r ∈ segStep.andRows, r.rename ρ ∈ sk.c.andRows
  input : sk.p.stateIn = [ρ 0, ρ 1, ρ 2, ρ 3, ρ 4, ρ 5, ρ 6, ρ 7, ρ 8]
  output : sk.p.stateOut = [ρ 21, ρ 22, ρ 23, ρ 24, ρ 25, ρ 26, ρ 27, ρ 28, ρ 29]
  pub : sk.p.pub = []

/-- An edge is witnessed by the whole registered lane including every hash
port. Both endpoints are read at the indices of the embedded fragment. -/
def edge (sk : StepKey) (ρ : Nat → Nat) (s t : List Word) : Prop :=
  ∃ w, Hashed (portHash keccakP12) sk.c sk.p sk.hs w ∧
    s = [w (ρ 13), w (ρ 14), w (ρ 15), w (ρ 16)] ∧
    t = [w (ρ 17), w (ρ 18), w (ρ 19), w (ρ 20)]

theorem lane {sk : StepKey} {ρ : Nat → Nat} (layout : Layout sk ρ)
    {s x t : List Word} (h : Hashed.Relation (portHash keccakP12) sk.c sk.p sk.hs s x t) :
    StepRel (edge sk ρ) s x t := by
  obtain ⟨w, sat, rfl, rfl, rfl⟩ := h
  rw [layout.input, layout.output, layout.pub]
  refine ⟨w ∘ ρ, ⟨?_, ?_⟩, rfl, rfl, rfl, w, sat, rfl, rfl⟩
  · intro r hr
    exact (WordCompile.WordAndRow.sat_rename ρ r w).mp (sat.1.1 _ (layout.rows r hr))
  · simp [segStep]

theorem block_segment {sk : StepKey} {ρ : Nat → Nat} (layout : Layout sk ρ)
    {s t : List Word} {es : List Entry}
    (run : Executed (Hashed.Relation (portHash keccakP12) sk.c sk.p sk.hs) s es t)
    (start : Segment (edge sk ρ) s) : Segment (edge sk ρ) t := by
  induction run with
  | nil => exact start
  | push _ h ih => exact step_segment ih (lane layout h)

/-- Forget the extra digest coordinates only after taking all the lane
steps and both branches of every merge. -/
theorem segments {sk : StepKey} {ρ : Nat → Nat} (layout : Layout sk ρ)
    {j : CycleJoin.JoinKey} (jc : j.c = segJoin) (jp : j.p = joinPorts) (jh : j.hs = [])
    {St : List Word → Prop} (start : ∀ s, St s → s.drop 4 = empty)
    {log : Log} {s : List Word} (run : Run (step sk) (merge j) St log s) :
    Segment (edge sk ρ) (s.drop 4) := by
  induction run with
  | leaf h => exact Or.inl (start _ h)
  | step _ h ih =>
    obtain ⟨_, _, ex, _, _⟩ := h
    exact block_segment layout ex ih
  | join _ _ h il ir =>
    have join := h.1
    unfold CycleJoin.JoinKey.J at join
    rw [jc, jp, jh, Hashed.relation_nil] at join
    exact join_segment il ir join

#assert_std_axioms lane block_segment segments

open PanZk.Zkvm.CyclePool (ForestHeld ForestProof)

abbrev OpeningLog := List (ForestProof × List (Digest × ForestHeld ι × (List E × E)))

/-- One index round for a binary shared Join. Restrict acceptance to the
forest openings actually recorded in this experiment. The exceptional
event below ranges over this finite list, never over arbitrary proofs. -/
def forest (P : Pool A ι (ForestHeld ι) E ForestProof) (idx : List ι) (seen : OpeningLog) :=
  let f := CyclePool.forestPool A 1 idx P.key P.held P.recorded P.consts P.node P.inv P.emb P.g
  {f with pool := fun pf ms => (pf, ms) ∈ seen ∧ f.pool pf ms}

def exceptional (P : Pool A ι (ForestHeld ι) E ForestProof) (idx : List ι) (seen : OpeningLog)
    (other : Prop) : Prop :=
  other ∨ ∃ q ∈ seen, (forest P idx seen).poolBad q.1 q.2

theorem forest_closes (P : Pool A ι (ForestHeld ι) E ForestProof) (idx : List ι) (seen : OpeningLog) :
    CyclePool.Closes (forest P idx seen) := by
  intro pf ms h
  exact CyclePool.forest_pool_closes A 1 idx P.key P.held P.recorded P.consts P.node P.inv P.emb
    P.g pf ms h.2

/-- The endpoint statement for four invocations per Step, an empty
nine-word start, and the two binary Joins. The receiver's decision is
on the original frame. The conclusion includes a path in the registered
lane relation and a complete execution tree with the stated node count.
The forest here checks algebraic claims on tables. Receipt decoding,
connection of those tables to commitments and child knowledge soundness
are outside this result. -/
theorem endpoint (P : Pool A ι (ForestHeld ι) E ForestProof) (idx : List ι) (seen : OpeningLog)
    (other : Prop) (ds : Nat → Digest) (play : Play ι deg) (b : CycleBase.BaseKey)
    (sk : StepKey) (t : CycleJoin.Tree) (ρ : Nat → Nat)
    (zero : (mapsAt P (ds 0)).weight (fun _ => 0) = 0)
    (lookup : ∀ κ : Kind, ∃ sh key, P.key (ds κ.index) = some (sh, key) ∧ key.taps = P.g.taps3)
    (hd : CycleJoin.Distinct (keys P ds t zero))
    (initial : b.start = empty) (state : b.p.stateOut.length = 9)
    (hwidth : 224 ≤ b.leaf.getD 4 0) (layout : Layout sk ρ)
    (hmul : sk.c.mulRows = []) (four : sk.y.copies = 4)
    (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (jc : t.j2.c = segJoin) (jp : t.j2.p = joinPorts) (jh : t.j2.hs = [])
    (copies : t.j2.y.copies = 1) (shared : t.j4.y.copies = 1)
    (hg : P.g.Fits) (hgs : sk.geo = P.g) (hgj : t.j2.geo = P.g)
    (ext : CycleResolve.Extraction (keys P ds t zero) (forest P idx seen).parts.verifier
      (experiment (forest P idx seen) (exceptional P idx seen other) (keys P ds t zero) play b sk t))
    {a : A} {f : Frame} {κ : Kind} {n : Counter} {coins : List E}
    (ok : Decision (keys P ds t zero)
      (experiment (forest P idx seen) (exceptional P idx seen other) (keys P ds t zero) play b sk t)
      a f κ n coins)
    (clean : ¬ Failure
      (experiment (forest P idx seen) (exceptional P idx seen other) (keys P ds t zero) play b sk t)
      (step sk) (merge t.j2) digest advance combine (keys P ds t zero) play κ n coins) :
    Segment (edge sk ρ) f.state ∧ ∃ log : Log, log.size = value n ∧
      Run (step sk) (merge t.j2)
        (fun s => b.Allows keccakP12 (s.drop 4) ∧ digest s = leafDigest keccakP12 (s.drop 4))
        log (stamp f.digest f.state) ∧ log.digest digest advance combine = f.digest := by
  have res := residual (forest P idx seen) (exceptional P idx seen other) ds play b sk t zero lookup hd
    (by rw [state]; decide) hwidth hmul (by rw [four]; decide)
    (by simp [layout.output]) (by rw [layout.output, layout.input]; rfl) hports
    (by rw [jc]; rfl) (by rw [jp]; decide) (by rw [jp]; rfl) (by simp [jh])
    (by rw [copies]; decide) (by rw [shared]; decide) hg hgs hgj ext (forest_closes P idx seen)
    (fun pf ms h bad => .inr ⟨(pf, ms), h.1, bad⟩)
  obtain ⟨log, size, run, eq⟩ := reaches res ((decision_iff _ _ _ _ _ _ _).mpr ok)
    (fun fail => clean ((failure_iff _ _ _ _ _ _ _ _ _ _ _).mp fail))
  refine ⟨?_, log, size, run, eq⟩
  apply segments layout jc jp jh _ run
  intro s h
  have valid : b.Allows keccakP12 (s.drop 4) := h.1
  exact (valid.2.1 (by rw [initial, state]; rfl)).trans initial

#assert_std_axioms forest_closes endpoint

end PanZk.Zkvm.CycleResidualSound
