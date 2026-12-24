-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Arx.Sound

/-!
# A branch with both of its arms runs as the machine's own arm

`liftFork` lifts both ways a conditional branch can go, up to where they meet, and selects by the condition.
`liftFork_lifts`: at every machine state the lifter state before it describes, the machine reaches in some number
of steps a state that the lifter state after it describes. How many depends on the way it went, so what a region
says is `Leads`, not a count.

The parts: an arm is a run of steps (`liftArm_lifts`); a stored range or a register is selected from the two arms'
(`join_is`, `joinRecs_ok`), and the bytes either arm did not touch are the ones both have (`meet_mem`); what the
receiver checks of the state after the fork (`Facts`: its condition registers, its constant bytes, its code, its
accesses) gives the same of either arm (`Facts.of_le`), because an arm adds to these nothing the fork's end does
not have (`meet_ok`, `St.sameEffects`). So the arm that the machine did not take is asked for nothing it could
fail: its operations are total and its constant bytes are constants either way.

`liftStep_ok` is one step of a region, an instruction or a fork, with forks inside arms.
-/

namespace RvLift.Arx

open RvLift.Isa
open Dsig.Compiler.Arx

set_option autoImplicit false

/-! ## Runs of the machine -/

theorem runFrom_stopped {s : State} (h : s.status ≠ .running) (n k : Nat) : runFrom n k s = (k, s) := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold runFrom
    split <;> simp_all

theorem runFrom_k (n k : Nat) (s : State) : (runFrom n k s).2 = (runFrom n 0 s).2 := by
  induction n generalizing k s with
  | zero => rfl
  | succ n ih =>
    simp only [runFrom]
    cases s.status with
    | running => rw [ih (k + 1), ih 1]
    | halted c => rfl
    | fault f => rfl

theorem runFrom_add (a b k : Nat) (s : State) :
    runFrom (a + b) k s = runFrom b (runFrom a k s).1 (runFrom a k s).2 := by
  induction a generalizing k s with
  | zero => simp [runFrom]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [runFrom]
    cases hs : s.status with
    | running => exact ih _ _
    | halted c => simp only; rw [runFrom_stopped (by rw [hs]; simp)]
    | fault f => simp only; rw [runFrom_stopped (by rw [hs]; simp)]

theorem run_add (a b : Nat) (s : State) : (run (a + b) s).2 = (run b (run a s).2).2 := by
  simp only [run]; rw [runFrom_add, runFrom_k]

/-- The run from `s` passes through `s'`. -/
def Leads (s s' : State) : Prop := ∃ n, (run n s).2 = s'

theorem Leads.refl (s : State) : Leads s s := ⟨0, rfl⟩

theorem Leads.trans {s₁ s₂ s₃ : State} : Leads s₁ s₂ → Leads s₂ s₃ → Leads s₁ s₃
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, by rw [run_add, ha, hb]⟩

theorem Leads.step {s : State} (h : s.status = .running) : Leads s (step s) := ⟨1, by simp [run, runFrom, h]⟩

section fork
variable {cfg : Cfg} {s0 : State} {P0 : Mem} {inp : List Word}

/-! ## What the receiver establishes of a lifter state -/

/-- What is given of a lifter state when it is said to describe the machine: the code at the pcs it fetched is the
entry memory's and no store or access reaches it, its condition registers are `1`, its pending conditions hold,
its read-only bytes are the entry memory's, and its accesses run. -/
structure Facts (cfg : Cfg) (s0 : State) (P0 : Mem) (inp : List Word) (σ : St) : Prop where
  code : ∀ p ∈ σ.pcs.toList, s0.mem.read32 p = cfg.code p
  apart : ∀ p ∈ σ.pcs.toList, ∀ r ∈ σ.log, ∀ i < 4, r.covers (p + BitVec.ofNat 64 i) = false
  ro : σ.flushed = true → ∀ p ∈ σ.pcs.toList, ∀ i < 4, cfg.ro (p + BitVec.ofNat 64 i) = true
  conds : ∀ q ∈ σ.conds.toList, (σ.b.vals inp).getD q 0 = 1
  pend : ∀ e ∈ σ.pend, PendHolds (σ.b.vals inp) e
  rom : RomOk cfg s0 σ
  port : PortOk cfg P0 inp σ

/-- An earlier state's stores reach no code a later state fetched. -/
theorem Facts.apart_le {σ σ' : St} (le : St.Le cfg σ σ') (f : Facts cfg s0 P0 inp σ') {p : Word} (hp : p ∈ σ'.pcs.toList) :
    ∀ r ∈ σ.log, ∀ i < 4, r.covers (p + BitVec.ofNat 64 i) = false := by
  intro r hr i hi
  obtain ⟨-, -, -, -, hls, -, -, -⟩ := le
  cases hcv : r.covers (p + BitVec.ofNat 64 i)
  · rfl
  · rcases hls r hr with ⟨r', hr', hw⟩ | ⟨hf, hfree⟩
    · have := covers_within hw hcv; rw [f.apart p hp r' hr' i hi] at this; cases this
    · have := hfree _ hcv; rw [f.ro hf p hp i hi] at this; cases this

/-- **What holds of a later state holds of an earlier one.** -/
theorem Facts.of_le {σ σ' : St} (h : OkInv cfg inp σ) (le : St.Le cfg σ σ') (f : Facts cfg s0 P0 inp σ') :
    Facts cfg s0 P0 inp σ := by
  have hpo := PortOk.of_le h le f.port
  have hap := fun p hp => f.apart_le (p := p) le hp
  obtain ⟨e, ⟨tc, hcs⟩, ⟨tp, hps⟩, ⟨tq, hqs⟩, -, ⟨tr, hrs⟩, -, hfl⟩ := le
  obtain ⟨t, ht⟩ := e.vals (inp := inp)
  have hpm : ∀ p ∈ σ.pcs.toList, p ∈ σ'.pcs.toList := fun p hp => by rw [hps]; exact List.mem_append_left _ hp
  refine ⟨fun p hp => f.code p (hpm p hp), fun p hp => hap p (hpm p hp), fun hf p hp => f.ro (hfl hf) p (hpm p hp),
    fun q hq => ?_, fun e' he' => ?_, fun x hx => f.rom x (by rw [hrs]; exact List.mem_append_left _ hx), hpo⟩
  · have := f.conds q (by rw [hcs]; exact List.mem_append_left _ hq)
    rw [ht, getD_append_lt (h.conds q hq)] at this
    exact this
  · have := f.pend e' (by rw [hqs]; exact List.mem_append_left _ he')
    unfold PendHolds at this ⊢
    rw [ht, getD_append_lt (h.pend e' he').1] at this
    exact this

/-- **`σ'` is a lift of what the machine does from `σ`**: the invariant is kept, `σ'` continues `σ`, and from every
machine state that `σ` describes the machine reaches one that `σ'` describes, when `Facts` holds of `σ'`. -/
def Lifts (cfg : Cfg) (s0 : State) (P0 : Mem) (inp : List Word) (σ σ' : St) : Prop :=
  OkInv cfg inp σ' ∧ St.Le cfg σ σ' ∧
    ∀ s, Agrees s0 P0 inp σ s → Facts cfg s0 P0 inp σ' → ∃ s', Leads s s' ∧ Agrees s0 P0 inp σ' s'

theorem Lifts.refl {σ : St} (h : OkInv cfg inp σ) : Lifts cfg s0 P0 inp σ σ :=
  ⟨h, St.Le.refl _, fun s ha _ => ⟨s, Leads.refl s, ha⟩⟩

theorem Lifts.trans {a b c : St} (h1 : Lifts cfg s0 P0 inp a b) (h2 : Lifts cfg s0 P0 inp b c) : Lifts cfg s0 P0 inp a c :=
  ⟨h2.1, h1.2.1.trans h2.2.1, fun s ha f =>
    let ⟨_, l1, a1⟩ := h1.2.2 s ha (f.of_le h1.1 h2.2.1)
    let ⟨s2, l2, a2⟩ := h2.2.2 _ a1 f
    ⟨s2, l1.trans l2, a2⟩⟩

/-- Every step of `stp` is a lift. -/
def StepLifts (cfg : Cfg) (s0 : State) (P0 : Mem) (inp : List Word) (stp : St → List Bool → Option (St × List Bool)) : Prop :=
  ∀ {σ σ' : St} {ds ds' : List Bool}, OkInv cfg inp σ → stp σ ds = some (σ', ds') → Lifts cfg s0 P0 inp σ σ'

theorem liftOne_lifts (hinp : Entry cfg s0 P0 inp) : StepLifts cfg s0 P0 inp (liftOne cfg) := by
  intro σ σ' ds ds' h hl
  obtain ⟨k1, k2, k3, k4⟩ := liftOne_ok hinp h hl
  refine ⟨k1, k2, fun s ha f => ⟨step s, Leads.step ha.running, ?_⟩⟩
  have hfl := k2.2.2.2.2.2.2.2
  exact k4 s ha (f.code _ k3) (fun i hi r hr => f.apart_le k2 k3 r hr i hi) (fun hf => f.ro (hfl hf) _ k3) f.conds f.pend
    f.rom f.port

theorem liftArm_lifts {stp : St → List Bool → Option (St × List Bool)} (hs : StepLifts cfg s0 P0 inp stp) :
    ∀ (n : Nat) {σ σ' : St}, OkInv cfg inp σ → liftArm stp n σ = some σ' → Lifts cfg s0 P0 inp σ σ'
  | 0, σ, σ', h, hl => by
    simp only [liftArm, Option.some.injEq] at hl; subst hl; exact Lifts.refl h
  | n + 1, σ, σ', h, hl => by
    obtain ⟨⟨σ1, d1⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
    have l1 := hs h h1
    exact l1.trans (liftArm_lifts hs n l1.1 h2)

/-! ## Selecting a value -/

/-- The word a fork's mask register holds. -/
def maskOf (c : Bool) : Word := if c then BitVec.allOnes 64 else 0

/-- `B.join`: `y`'s value where the mask is ones, `x`'s where it is zero. -/
theorem join_is {b : B} {m : Nat} {x y : Sym} {p : B × Sym} {c : Bool} (hl : inp.length = b.nin)
    (h : b.join m x y = some p) (hm : Is s0 inp b (.reg m ones) (maskOf c)) (hx : x.Ok (b.vals inp)) (hy : y.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p (if c then y.val s0 (b.vals inp) else x.val s0 (b.vals inp)) := by
  unfold B.join at h
  split at h
  · rename_i he
    subst he
    simp only [Option.some.injEq] at h; subst h
    exact Res.self hx (by cases c <;> rfl)
  · obtain ⟨p1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p2, h2, h3⟩ := Option.bind_eq_some_iff.1 h
    have r1 := force_res (s0 := s0) hl h1 hx
    have hl1 := r1.nin hl
    have y1 := Sym.ok_ext (s0 := s0) r1.1 hy
    have r2 := force_res (s0 := s0) hl1 h2 y1.1
    rw [y1.2] at r2
    have r3 := sel_is (c := c) (r2.nin hl1) h3 (hm.mono (r1.1.trans r2.1)) r2.is (r1.is.mono r2.1)
    exact Res.seq r1 (Res.seq r2 r3)

theorem joins_ok {m : Nat} {c : Bool} : ∀ (ps : List (Sym × Sym)) {b b' : B} {ys : List Sym}, inp.length = b.nin →
    B.joins m ps b = some (b', ys) → Is s0 inp b (.reg m ones) (maskOf c) →
    (∀ p ∈ ps, p.1.Ok (b.vals inp) ∧ p.2.Ok (b.vals inp)) →
    b.Ext b' ∧ ∀ i (hi : i < ps.length), Is s0 inp b' (ys.getD i (.const 0))
      (if c then (ps[i]).2.val s0 (b.vals inp) else (ps[i]).1.val s0 (b.vals inp))
  | [], b, b', ys, _, h, _, _ => by
    simp only [B.joins, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨B.Ext.refl _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | p :: ps, b, b', ys, hl, h, hm, hok => by
    obtain ⟨q, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨b2, zs⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨ox, oy⟩ := hok p (List.mem_cons_self ..)
    have r1 := join_is (c := c) hl h1 hm ox oy
    have up : ∀ {z : Sym}, z.Ok (b.vals inp) → z.Ok (q.1.vals inp) ∧ z.val s0 (q.1.vals inp) = z.val s0 (b.vals inp) :=
      fun hz => Sym.ok_ext (s0 := s0) r1.1 hz
    obtain ⟨e2, k2⟩ := joins_ok ps (r1.nin hl) h2 (hm.mono r1.1) (fun p' hp' =>
      ⟨(up (hok p' (List.mem_cons_of_mem _ hp')).1).1, (up (hok p' (List.mem_cons_of_mem _ hp')).2).1⟩)
    refine ⟨r1.1.trans e2, fun i hi => ?_⟩
    cases i with
    | zero => exact r1.is.mono e2
    | succ i =>
      have hi' : i < ps.length := by simpa using hi
      have := k2 i hi'
      obtain ⟨o1, o2⟩ := hok ps[i] (List.mem_cons_of_mem _ (List.getElem_mem hi'))
      rw [(up o1).2, (up o2).2] at this
      simpa using this

/-! ## Selecting the stored ranges -/

theorem okInv_roms {σ : St} {b : B} {R : Array Word} (h : OkInv cfg inp σ) (e : σ.b.Ext b) :
    OkInv cfg inp { σ with b := b, roms := R } := ok_roms (R := R) (h.ext e)

theorem agrees_with {σ : St} {s : State} {b : B} {R : Array Word} (ha : Agrees s0 P0 inp σ s) (h : OkInv cfg inp σ)
    (e : σ.b.Ext b) : Agrees s0 P0 inp { σ with b := b, roms := R } s := agrees_roms (R := R) (ha.ext h e)

/-- `St.valAt`: the symbol's low bytes are the memory's at the range. -/
theorem valAt_ok (hinp : Entry cfg s0 P0 inp) {σ σ1 : St} {a : Word} {w : SWidth} {y : Sym} (h : OkInv cfg inp σ)
    (hv : σ.valAt cfg a w = some (σ1, y)) :
    σ.b.Ext σ1.b ∧ (∃ t, σ1.roms.toList = σ.roms.toList ++ t) ∧ y.Ok (σ1.b.vals inp) ∧
      ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σ1 → PortOk cfg P0 inp σ → ∀ i < w.bytes,
        byteOf (y.val s0 (σ1.b.vals inp)) i = s.mem (a + BitVec.ofNat 64 i) := by
  obtain ⟨⟨σ2, z, d⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨k1, k2, -, k4, k5⟩ := bytesAt_bytes hinp h (bytes_le8 w) h1
  dsimp only at h2
  split at h2
  · rename_i hd
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    refine ⟨k2.ext, k2.roms, k4, fun s ha hr hp i hi => ?_⟩
    rw [k5 s ha hr hp i hi, hd, Nat.zero_add]
  · obtain ⟨p, h3, h2⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨q, h4, h2⟩ := Option.map_eq_some_iff.1 h2
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have r1 := force_res (s0 := s0) k1.nin h3 k4
    have r2 := shr_is (r1.nin k1.nin) h4 r1.is
    refine ⟨k2.ext.trans (r1.1.trans r2.1), k2.roms, r2.2.1, fun s ha hr hp i hi => ?_⟩
    show byteOf (q.2.val s0 (q.1.vals inp)) i = _
    rw [r2.2.2, byteOf_shift, k5 s ha hr hp i hi]

/-- `St.joinRecs`: records over exactly the ranges `T`, with the bytes that the chosen arm's memory has there. -/
theorem joinRecs_ok (hinp : Entry cfg s0 P0 inp) {σ1 σ2 : St} {m : Nat} {c : Bool} (o1 : OkInv cfg inp σ1)
    (o2 : OkInv cfg inp σ2) : ∀ (T : List (Word × SWidth)) {b b' : B} {R R' : Array Word} {rs : List (Rec Sym)},
    σ1.b.Ext b → σ2.b.Ext b → Is s0 inp b (.reg m ones) (maskOf c) →
    St.joinRecs cfg m σ1 σ2 T b R = some (b', R', rs) →
    b.Ext b' ∧ (∃ t, R'.toList = R.toList ++ t) ∧ rs.map (fun r => (r.a, r.w)) = T ∧ (∀ r ∈ rs, r.y.Ok (b'.vals inp)) ∧
      ∀ s, Agrees s0 P0 inp (if c then σ2 else σ1) s → (∀ x ∈ R'.toList, s0.mem x = (cfg.rom x).getD 0) →
        PortOk cfg P0 inp σ1 → PortOk cfg P0 inp σ2 →
        ∀ r ∈ rs, ∀ i < r.w.bytes, byteOf (r.y.val s0 (b'.vals inp)) i = s.mem (r.a + BitVec.ofNat 64 i)
  | [], b, b', R, R', rs, _, _, _, h => by
    simp only [St.joinRecs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨B.Ext.refl _, ⟨[], by simp⟩, rfl, fun _ h => (by cases h), fun _ _ _ _ _ _ h => (by cases h)⟩
  | (a, w) :: T, b, b', R, R', rs, e1, e2, hm, h => by
    simp only [St.joinRecs] at h
    obtain ⟨⟨τ1, y1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨τ2, y2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, h3, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨b4, R4, rs4⟩, h4, h⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    dsimp only at h2 h3 h4
    have ok1 := okInv_roms (R := R) o1 e1
    obtain ⟨x1, ⟨t1, r1⟩, v1, m1⟩ := valAt_ok (s0 := s0) (P0 := P0) hinp ok1 h1
    dsimp only at x1 r1
    have ok2 := okInv_roms (R := τ1.roms) o2 (e2.trans x1)
    obtain ⟨x2, ⟨t2, r2⟩, v2, m2⟩ := valAt_ok (s0 := s0) (P0 := P0) hinp ok2 h2
    dsimp only at x2 r2
    have hl2 : inp.length = τ2.b.nin := ext_nin (x1.trans x2) (ext_nin e1 o1.nin)
    have v1' := Sym.ok_ext (s0 := s0) x2 v1
    have rq := join_is (c := c) hl2 h3 (hm.mono (x1.trans x2)) v1'.1 v2
    have eq : b.Ext q.1 := x1.trans (x2.trans rq.1)
    obtain ⟨x4, ⟨t4, r4⟩, k4, v4, m4⟩ := joinRecs_ok hinp o1 o2 T (e1.trans eq) (e2.trans eq) (hm.mono eq) h4
    refine ⟨eq.trans x4, ⟨t1 ++ t2 ++ t4, by rw [r4, r2, r1]; simp⟩, by simp [k4], fun r hr => ?_, fun s ha hr p1 p2 r hrm => ?_⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact (rq.is.mono x4).1
      · exact v4 r hr
    · rcases List.mem_cons.1 hrm with rfl | hrm
      · intro i hi
        show byteOf (q.2.val s0 (b4.vals inp)) i = s.mem (a + BitVec.ofNat 64 i)
        rw [(rq.is.mono x4).2]
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢
          rw [v1'.2]
          exact m1 s (agrees_with ha o1 e1) (fun x hx => hr x (by rw [r4, r2]; simp [hx])) (PortOk.ext (σ := σ1) o1 e1 p1) i hi
        · simp only [↓reduceIte] at ha ⊢
          exact m2 s (agrees_with ha o2 (e2.trans x1)) (fun x hx => hr x (by rw [r4]; simp [hx]))
            (PortOk.ext (σ := σ2) o2 (e2.trans x1) p2) i hi
      · exact m4 s ha hr p1 p2 r hrm

/-! ## The two arms as one state -/

theorem isIn_iff {α : Type} {T : List (Word × SWidth)} {r : Rec α} : r.isIn T = true ↔ (r.a, r.w) ∈ T := by
  simp [Rec.isIn]

/-- **Memory after the fork**: the records of an arm outside the ranges `T`, then records over the ranges with the
bytes that the arm's memory has there, are the arm's memory. -/
theorem meet_mem {σ τ : St} {s : State} {T : List (Word × SWidth)} {rs : List (Rec Sym)} (h : OkInv cfg inp σ)
    (ha : Agrees s0 P0 inp σ s) (e : σ.b.Ext τ.b) (hf : τ.flushed = σ.flushed) (hacc : τ.acc = σ.acc)
    (hlog : τ.log = σ.log.filter (fun r => !r.isIn T) ++ rs) (hT : rs.map (fun r => (r.a, r.w)) = T)
    (hb : ∀ r ∈ rs, ∀ i < r.w.bytes, byteOf (r.y.val s0 (τ.b.vals inp)) i = s.mem (r.a + BitVec.ofNat 64 i)) :
    s.mem = storeMem (baseMem s0 P0 inp τ) (Sym.val s0 (τ.b.vals inp)) τ.log := by
  funext x
  rw [storeMem_apply, hlog, List.reverse_append, List.find?_append]
  cases hr : rs.reverse.find? (·.covers x) with
  | some r =>
    have hm := List.mem_reverse.1 (List.mem_of_find?_eq_some hr)
    have hc : (x - r.a).toNat < r.w.bytes := by simpa [Rec.covers] using List.find?_some hr
    simp only [Option.some_or]
    rw [hb r hm _ hc, add_sub_toNat]
  | none =>
    have hkeep : ∀ y ∈ σ.log.reverse, (!y.isIn T) = false → y.covers x = false := by
      intro y _ hy
      have hy' : (y.a, y.w) ∈ T := isIn_iff.1 (by simpa using hy)
      rw [← hT] at hy'
      obtain ⟨r, hrm, he⟩ := List.mem_map.1 hy'
      simp only [Prod.mk.injEq] at he
      have := List.find?_eq_none.1 hr r (List.mem_reverse.2 hrm)
      simpa [Rec.covers, he.1, he.2] using this
    simp only [Option.none_or]
    rw [← List.filter_reverse, find?_filter_of _ hkeep, agrees_byte ha, baseMem_congr h e hf hacc]
    cases hr2 : σ.log.reverse.find? (·.covers x) with
    | none => rfl
    | some r =>
      have hm := List.mem_reverse.1 (List.mem_of_find?_eq_some hr2)
      simp only [(Sym.ok_ext (s0 := s0) e (h.log r hm)).2]

theorem finRange_pairs (f g : Reg → Sym) (r : Reg) (h : r.val < ((List.finRange 32).map fun r => (f r, g r)).length) :
    ((List.finRange 32).map fun r => (f r, g r))[r.val] = (f r, g r) := by
  simp

/-- **`St.meet` describes the machine after either arm.** -/
theorem meet_ok (hinp : Entry cfg s0 P0 inp) {σ1 σ2 τ : St} {m : Nat} {c : Bool} (o1 : OkInv cfg inp σ1)
    (o2 : OkInv cfg inp σ2) (e : σ1.b.Ext σ2.b) (hr : ∃ t, σ2.roms.toList = σ1.roms.toList ++ t)
    (hp : ∃ t, σ2.pcs.toList = σ1.pcs.toList ++ t) (hc : σ2.conds = σ1.conds) (hq : σ2.pend = σ1.pend)
    (hacc : σ2.acc = σ1.acc) (hout : σ2.out = σ1.out) (hf : σ2.flushed = σ1.flushed) (hpc : σ2.pc = σ1.pc)
    (hm : Is s0 inp σ2.b (.reg m ones) (maskOf c)) (h : St.meet cfg m σ1 σ2 = some τ) :
    OkInv cfg inp τ ∧ St.Le cfg σ1 τ ∧ St.Le cfg σ2 τ ∧ τ.pcs = σ2.pcs ∧
      ∀ s, Facts cfg s0 P0 inp τ → Agrees s0 P0 inp (if c then σ2 else σ1) s → Agrees s0 P0 inp τ s := by
  unfold St.meet at h
  dsimp only at h
  generalize touched σ1.log σ2.log = T at h
  split at h
  case isFalse => cases h
  rename_i hP
  obtain ⟨⟨b1, R1, rs⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨b2, ys⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
  dsimp only at h h2
  obtain ⟨e1, ⟨t1, r1⟩, k1, v1, m1⟩ := joinRecs_ok (P0 := P0) hinp o1 o2 T e (B.Ext.refl _) hm h1
  have u1 : ∀ {z : Sym}, z.Ok (σ1.b.vals inp) → z.Ok (b1.vals inp) ∧ z.val s0 (b1.vals inp) = z.val s0 (σ1.b.vals inp) :=
    fun hz => Sym.ok_ext (s0 := s0) (e.trans e1) hz
  have u2 : ∀ {z : Sym}, z.Ok (σ2.b.vals inp) → z.Ok (b1.vals inp) ∧ z.val s0 (b1.vals inp) = z.val s0 (σ2.b.vals inp) :=
    fun hz => Sym.ok_ext (s0 := s0) e1 hz
  obtain ⟨e2, k2⟩ := joins_ok _ (ext_nin e1 o2.nin) h2 (hm.mono e1) (fun p hp => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨(u1 (o1.regs r)).1, (u2 (o2.regs r)).1⟩)
  have e2t : σ2.b.Ext b2 := e1.trans e2
  have e1t : σ1.b.Ext b2 := e.trans e2t
  -- a register after the fork
  have hreg : ∀ r : Reg, Is s0 inp b2 (τ.rd r) (if c then (σ2.rd r).val s0 (σ2.b.vals inp) else (σ1.rd r).val s0 (σ1.b.vals inp)) := by
    intro r
    subst h
    by_cases h0 : r = 0
    · subst h0
      simp only [St.rd, ↓reduceIte]
      exact ⟨trivial, by cases c <;> rfl⟩
    · have := k2 r.val (by simp)
      rw [finRange_pairs, (u1 (o1.regs r)).2, (u2 (o2.regs r)).2] at this
      simp only [St.rd, h0, ↓reduceIte] at this ⊢
      simpa [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] using this
  have hlogs : ∀ r ∈ τ.log, r.y.Ok (b2.vals inp) := by
    intro r hr
    subst h
    rcases List.mem_append.1 hr with hr | hr
    · exact (Sym.ok_ext (s0 := s0) e1t (o1.log r (List.mem_filter.1 hr).1)).1
    · exact (Sym.ok_ext (s0 := s0) e2 (v1 r hr)).1
  have o2t := okInv_roms (R := R1) o2 e2t
  have okτ : OkInv cfg inp τ := by
    subst h
    exact ⟨o2t.nin, fun r => (hreg r).1, hlogs, o2t.out, o2t.conds, o2t.pend, o2t.nport, o2t.acc, o2t.unflushed, o2t.carry⟩
  -- a record of either arm lies within one after the fork
  have hin : ∀ (l : List (Rec Sym)), l.filter (fun r => !r.isIn T) = σ1.log.filter (fun r => !r.isIn T) →
      ∀ r ∈ l, ∃ r' ∈ σ1.log.filter (fun r => !r.isIn T) ++ rs, r.within r' = true := by
    intro l hl r hr
    cases hi : r.isIn T
    · exact ⟨r, List.mem_append_left _ (by rw [← hl]; exact List.mem_filter.2 ⟨hr, by simp [hi]⟩), within_refl r⟩
    · have := isIn_iff.1 hi
      rw [← k1] at this
      obtain ⟨r', hr', he⟩ := List.mem_map.1 this
      simp only [Prod.mk.injEq] at he
      exact ⟨r', List.mem_append_right _ hr', by simp [Rec.within, he.1, he.2]⟩
  obtain ⟨tr, hr⟩ := hr
  obtain ⟨tp, hp⟩ := hp
  refine ⟨okτ, ?_, ?_, by subst h; rfl, fun s f ha => ?_⟩
  · subst h
    exact ⟨e1t, ⟨[], by simp [hc]⟩, ⟨tp, hp⟩, ⟨[], by simp [hq]⟩, fun r hr => .inl (hin _ rfl r hr),
      ⟨tr ++ t1, by rw [r1, hr, List.append_assoc]⟩, ⟨[], by simp [hacc]⟩, fun hfl => hf.trans hfl⟩
  · subst h
    exact ⟨e2t, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, fun r hr => .inl (hin _ hP.symm r hr), ⟨t1, r1⟩, ⟨[], by simp⟩, id⟩
  · have hrom : ∀ x ∈ R1.toList, s0.mem x = (cfg.rom x).getD 0 := by have := f.rom; subst h; exact this
    have hpo : PortOk cfg P0 inp σ2 := by
      have := f.port
      obtain ⟨u, hu⟩ := e2t.vals (inp := inp)
      subst h
      unfold PortOk at this ⊢
      dsimp only at this
      rw [hu, accW_append u o2.acc] at this
      exact this
    have hpo1 : PortOk cfg P0 inp σ1 := by
      obtain ⟨u, hu⟩ := e.vals (inp := inp)
      unfold PortOk at hpo ⊢
      rw [hacc, hu, accW_append u o1.acc] at hpo
      exact hpo
    have hby : ∀ r ∈ rs, ∀ i < r.w.bytes, byteOf (r.y.val s0 (b2.vals inp)) i = s.mem (r.a + BitVec.ofNat 64 i) := by
      intro r hr i hi
      rw [(Sym.ok_ext (s0 := s0) e2 (v1 r hr)).2]
      exact m1 s ha hrom hpo1 hpo r hr i hi
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha hreg
      have hmem := meet_mem (τ := τ) o1 ha (by subst h; exact e1t) (by subst h; exact hf) (by subst h; exact hacc)
        (by subst h; rfl) k1 (by subst h; exact hby)
      refine ⟨ha.running, by subst h; exact ha.pc.trans hpc.symm, fun r => ?_, hmem, ha.input, ?_⟩
      · rw [ha.regs r]; have := (hreg r).2; subst h; exact this.symm
      · rw [ha.output]
        subst h
        show _ = s0.output ++ σ2.out.toList.map fun y => (y.val s0 (b2.vals inp)).setWidth 8
        rw [hout]
        congr 1
        exact List.map_congr_left fun y hy => by rw [(Sym.ok_ext (s0 := s0) e1t (o1.out y hy)).2]
    · simp only [↓reduceIte] at ha hreg
      have hmem := meet_mem (τ := τ) o2 ha (by subst h; exact e2t) (by subst h; rfl) (by subst h; rfl)
        (by subst h; rw [← hP]) k1 (by subst h; exact hby)
      refine ⟨ha.running, by subst h; exact ha.pc, fun r => ?_, hmem, ha.input, ?_⟩
      · rw [ha.regs r]; have := (hreg r).2; subst h; exact this.symm
      · rw [ha.output]
        subst h
        congr 1
        exact List.map_congr_left fun y hy => by rw [(Sym.ok_ext (s0 := s0) e2t (o2.out y hy)).2]

/-! ## The fork -/

/-- An arm's pc, constant bytes, pcs and ops set on the state before it. -/
theorem okInv_at {σ : St} {b : B} {R P : Array Word} {pc : Word} (h : OkInv cfg inp σ) (e : σ.b.Ext b) :
    OkInv cfg inp { σ with b := b, roms := R, pcs := P, pc := pc } :=
  have h := h.ext e
  ⟨h.nin, h.regs, h.log, h.out, h.conds, h.pend, h.nport, h.acc, h.unflushed, h.carry⟩

theorem size_append_eq {α : Type} {a b : Array α} {t : List α} (h : b.toList = a.toList ++ t) (hs : b.size = a.size) : b = a := by
  have hl := congrArg List.length h
  simp only [List.length_append, Array.length_toList] at hl
  have : t = [] := List.length_eq_zero_iff.1 (by omega)
  subst this
  exact Array.ext' (by simpa using h)

theorem sameEffects_eq {β σ : St} (le : St.Le cfg β σ) (h : β.sameEffects σ = true) :
    σ.conds = β.conds ∧ σ.pend = β.pend ∧ σ.acc = β.acc ∧ σ.out = β.out ∧ σ.flushed = β.flushed := by
  obtain ⟨-, ⟨tc, hc⟩, -, ⟨tp, hp⟩, -, -, ⟨ta, ha⟩, -⟩ := le
  simp only [St.sameEffects, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨size_append_eq hc h1, ?_, size_append_eq ha h3, h4, h5⟩
  have hl := congrArg List.length hp
  rw [List.length_append] at hl
  have : tp = [] := List.length_eq_zero_iff.1 (by omega)
  subst this
  simpa using hp

theorem bit_lsb (c : Bool) : (bit c).getLsbD 0 = c := by cases c <;> decide

/-- **The fork**: whichever way the branch goes, the machine reaches a state that the state after the fork
describes. -/
theorem liftFork_lifts (hinp : Entry cfg s0 P0 inp) {stp : St → List Bool → Option (St × List Bool)}
    (hs : StepLifts cfg s0 P0 inp stp) {k : Fork} {σ τ : St} (h : OkInv cfg inp σ) (hl : liftFork cfg stp k σ = some τ) :
    Lifts cfg s0 P0 inp σ τ := by
  unfold liftFork at hl
  split at hl
  case isFalse => cases hl
  rename_i hal
  split at hl
  case h_2 => cases hl
  rename_i op rs1 rs2 imm len hdec
  obtain ⟨β, hβ, hl⟩ := Option.bind_eq_some_iff.1 hl
  obtain ⟨q, hq, hl⟩ := Option.bind_eq_some_iff.1 hl
  split at hl
  case isFalse => cases hl
  rename_i halt
  have hp0 : OkInv cfg inp { σ with pcs := σ.pcs.push σ.pc } :=
    ⟨h.nin, h.regs, h.log, h.out, h.conds, h.pend, h.nport, h.acc, h.unflushed, h.carry⟩
  have le0 : St.Le cfg σ { σ with pcs := σ.pcs.push σ.pc } :=
    ⟨B.Ext.refl _, ⟨[], by simp⟩, ⟨[σ.pc], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq (by simp), ⟨[], by simp⟩, ⟨[], by simp⟩, id⟩
  have fo := forceRegs_ok (s0 := s0) (P0 := P0) _ hp0 hβ
  have leβ : St.Le cfg σ β := le0.trans fo.le
  have hpcβ : σ.pc ∈ β.pcs.toList := by rw [fo.pcs]; simp
  have rq := cond_res (s0 := s0) fo.ok.nin hq (fo.ok.regs rs1) (fo.ok.regs rs2)
  generalize hC : op.cond ((β.rd rs1).val s0 (β.b.vals inp)) ((β.rd rs2).val s0 (β.b.vals inp)) = C at rq
  -- the machine's step at the branch
  have hstep : ∀ {τ : St} (_ : St.Le cfg β τ) {s : State} (_ : Agrees s0 P0 inp σ s) (_ : Facts cfg s0 P0 inp τ),
      Leads s (step s) ∧ ∀ {b : B} {R P : Array Word}, β.b.Ext b →
        Agrees s0 P0 inp { β with b := b, roms := R, pcs := P,
                                  pc := if C then σ.pc + imm.signExtend 64 else σ.pc + len } (step s) := by
    intro τ le s ha f
    obtain ⟨-, -, ⟨tp, hps⟩, -, -, -, -, hfl⟩ := leβ.trans le
    have hpm : σ.pc ∈ τ.pcs.toList := by
      obtain ⟨-, -, ⟨tp, hps⟩, -, -, -, -, -⟩ := le
      rw [hps]; exact List.mem_append_left _ hpcβ
    have hfe : FetchedLen s (.branch op rs1 rs2 imm) len := fetched_ok hinp h ha hal hdec (f.code _ hpm)
      (fun i hi r hr => f.apart_le (leβ.trans le) hpm r hr i hi) (fun hf => f.ro (hfl hf) _ hpm)
      (PortOk.of_le h (leβ.trans le) f.port)
    have aβ := fo.agrees s ⟨ha.running, ha.pc, ha.regs, ha.mem, ha.input, ha.output⟩
    have hef := step_branch hfe (fun _ => by rw [ha.pc]; exact halt)
    rw [aβ.regs rs1, aβ.regs rs2, hC, ha.pc] at hef
    refine ⟨Leads.step ha.running, fun {b R P} e => ?_⟩
    have a2 := agrees_move (b' := b) (cs := β.conds) aβ fo.ok e hef
    exact ⟨a2.running, a2.pc, a2.regs, a2.mem, a2.input, a2.output⟩
  have leAt : ∀ {b : B} {R P : Array Word} {pc : Word}, β.b.Ext b → (∃ t, R.toList = β.roms.toList ++ t) →
      (∃ t, P.toList = β.pcs.toList ++ t) → St.Le cfg β { β with b := b, roms := R, pcs := P, pc := pc } :=
    fun e hR hP => ⟨e, ⟨[], by simp⟩, hP, ⟨[], by simp⟩, LogLe.of_eq rfl, hR, ⟨[], by simp⟩, id⟩
  -- one arm only, the condition being known
  have hone : ∀ {n : Nat} {pc : Word}, (pc = if C then σ.pc + imm.signExtend 64 else σ.pc + len) →
      liftArm stp n { β with b := q.1, pc := pc } = some τ → Lifts cfg s0 P0 inp σ τ := by
    intro n pc hpc ha
    have o := okInv_at (R := β.roms) (P := β.pcs) (pc := pc) fo.ok rq.1
    have l := liftArm_lifts hs n o ha
    have le1 := leAt (pc := pc) rq.1 ⟨[], (List.append_nil _).symm⟩ ⟨[], (List.append_nil _).symm⟩
    have le2 := le1.trans l.2.1
    refine ⟨l.1, leβ.trans le2, fun s hsa f => ?_⟩
    obtain ⟨l1, a1⟩ := hstep le2 hsa f
    have a1 := a1 (R := β.roms) (P := β.pcs) rq.1
    rw [← hpc] at a1
    obtain ⟨s', l2, a2⟩ := l.2.2 _ a1 f
    exact ⟨s', l1.trans l2, a2⟩
  split at hl
  · rename_i c hc
    have hv := rq.2.2
    rw [hc] at hv
    simp only [Sym.val] at hv
    split at hl
    · rename_i h1
      have : C = true := bit_eq_one (hv.symm.trans h1)
      exact hone (by rw [this]; rfl) hl
    · split at hl
      · rename_i h1
        have : C = false := by
          cases C
          · rfl
          · rw [h1] at hv; exact absurd hv (by decide)
        exact hone (by rw [this]; rfl) hl
      · cases hl
  · rename_i i nz hc
    obtain ⟨σ1, h1, hl⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨σ2, h2, hl⟩ := Option.bind_eq_some_iff.1 hl
    split at hl
    case isFalse => cases hl
    rename_i hsame
    simp only [Bool.and_eq_true, beq_iff_eq] at hsame
    obtain ⟨⟨se1, se2⟩, hpc⟩ := hsame
    obtain ⟨es, ms⟩ := splat_is (s0 := s0) (j := i) (k := 0) (rq.nin fo.ok.nin) (by decide)
    have hbit : ((q.1.vals inp).getD i 0).getLsbD 0 = C := by
      have hv := rq.2.2
      rw [hc] at hv
      simp only [Sym.val] at hv
      rw [hv, bit_lsb]
    rw [hbit] at ms
    have e0 : β.b.Ext (q.1.splat i 0).1 := rq.1.trans es
    have o1 := okInv_at (R := β.roms) (P := β.pcs) (pc := σ.pc + len) fo.ok e0
    have a1 := liftArm_lifts hs _ o1 h1
    have le1 := leAt (pc := σ.pc + len) e0 ⟨[], (List.append_nil _).symm⟩ ⟨[], (List.append_nil _).symm⟩
    have leσ1 := le1.trans a1.2.1
    obtain ⟨c1, p1, x1, u1, g1⟩ := sameEffects_eq leσ1 se1
    have e1 : β.b.Ext σ1.b := leσ1.1
    have o2 := okInv_at (R := σ1.roms) (P := σ1.pcs) (pc := σ.pc + imm.signExtend 64) fo.ok e1
    have a2 := liftArm_lifts hs _ o2 h2
    have le2 := leAt (pc := σ.pc + imm.signExtend 64) e1 leσ1.2.2.2.2.2.1 leσ1.2.2.1
    have leσ2 := le2.trans a2.2.1
    obtain ⟨c2, p2, x2, u2, g2⟩ := sameEffects_eq leσ2 se2
    have m2 := (ms.mono a1.2.1.1).mono a2.2.1.1
    obtain ⟨oτ, l1τ, l2τ, -, key⟩ := meet_ok (P0 := P0) (c := C) hinp a1.1 a2.1 a2.2.1.1 a2.2.1.2.2.2.2.2.1 a2.2.1.2.2.1
      (c2.trans c1.symm) (p2.trans p1.symm) (x2.trans x1.symm) (u2.trans u1.symm) (g2.trans g1.symm) hpc.symm m2 hl
    refine ⟨oτ, leβ.trans (leσ1.trans l1τ), fun s hsa f => ?_⟩
    obtain ⟨ls, as⟩ := hstep (leσ1.trans l1τ) hsa f
    cases C
    · obtain ⟨s', l2, a'⟩ := a1.2.2 _ (as (R := β.roms) (P := β.pcs) e0) (f.of_le a1.1 l1τ)
      exact ⟨s', ls.trans l2, key s' f a'⟩
    · obtain ⟨s', l2, a'⟩ := a2.2.2 _ (as (R := σ1.roms) (P := σ1.pcs) e1) (f.of_le a2.1 l2τ)
      exact ⟨s', ls.trans l2, key s' f a'⟩
  · cases hl

/-- **One step of a region**, an instruction or a fork with forks in its arms, is a lift. -/
theorem liftStep_ok (hinp : Entry cfg s0 P0 inp) : ∀ d : Nat, StepLifts cfg s0 P0 inp (liftStep cfg d)
  | 0 => liftOne_lifts hinp
  | d + 1 => by
    intro h hl
    simp only [liftStep] at hl
    split at hl
    · obtain ⟨τ, ht, he⟩ := Option.map_eq_some_iff.1 hl
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact liftFork_lifts hinp (liftStep_ok hinp d) h ht
    · exact liftOne_lifts hinp h hl

theorem liftN_lifts (hinp : Entry cfg s0 P0 inp) : ∀ (n : Nat) {σ σf : St} {ds ds' : List Bool}, OkInv cfg inp σ →
    liftN cfg n σ ds = some (σf, ds') → Lifts cfg s0 P0 inp σ σf
  | 0, σ, σf, ds, ds', h, hl => by
    simp only [liftN, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, -⟩ := hl
    exact Lifts.refl h
  | n + 1, σ, σf, ds, ds', h, hl => by
    obtain ⟨⟨σ1, d1⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
    have l1 := liftStep_ok (s0 := s0) (P0 := P0) hinp forkDepth h h1
    exact l1.trans (liftN_lifts hinp n l1.1 h2)

end fork

#assert_std_axioms liftN_lifts liftStep_ok liftFork_lifts meet_ok meet_mem joinRecs_ok valAt_ok joins_ok join_is Facts.of_le
  liftOne_lifts run_add

end RvLift.Arx
