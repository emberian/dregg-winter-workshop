import PanZk.Bushel.Translate
import PanZk.Bushel.HolExport

/-! # `PanZk.Bushel.Examples` — three bushels, specified and classified

* `RevocationSetBushel`: a grow-only set of 256 revoked capabilities, kept as four 64-bit limbs;
  `revoke` joins a mask into one limb. Its `ConfluentClass` holds every operation, with the proof
  (`revConfluent`), so replicas that saw the same revocations agree without any ordering. The
  state is a `Necessity.Semilattice` and `revoke` is a join in it (`revocation_is_join`), which
  gives the class a second time through `IConfluent.of_join`.
* `TabEscrowBushel` (ordered): an escrow a payee draws a rolling tab from. Authority comes from
  the call context: `settle` is the payee's, on an allowance rooted at the payer; `roll` and
  `expire` are the payer's or a sub-delegate's. `expire` compares the *verified* era of the
  context with `expiry + grace`; no operation carries an era. Every refusal has a `TabRefusal`.
* `PiecewiseLpBushel` (ordered): a liquidity position that is a fan of constant-price segments,
  with exact integer accounting per segment. It does not check its caller.

Each is defined with the `bushel` syntax and has its invariant proofs. `revoke` and `lp` have a
hand-written panLang entry function with an `OpCert` here; the circuit of the tab escrow is the
one `PanZk.Bushel.Compiler` produces, in `PanZk.Bushel.CompiledExamples`. -/

namespace PanZk.Bushel.Examples

open PanZk.Pancake PanZk.Pancake.Compile
open PanZk.Compile PanZk.Compile.Proc
open PanZk.Zkvm.WordCompile
open Dsig.Compiler.PanCatenaWeld Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-! ## Shared proof tools -/

theorem boolWord_bne_zero (b : Bool) : (PanZk.Pancake.boolWord b != 0#64) = b := by
  cases b <;> rfl

theorem or_right_comm (x y z : BitVec 64) : x ||| y ||| z = x ||| z ||| y := by
  rw [BitVec.or_assoc, BitVec.or_comm y z, ← BitVec.or_assoc]

/-- Unfold the unrolled execution of a concrete procedure body on a symbolic state. -/
macro "bushel_exec" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [execEntry, exec, FExp.eval, St.run, selLoad, selStore, binopW, shiftW, wordCmp,
      boolWord_bne_zero, OpSource.inSt, OpSource.outSt, OpSource.image, EnvelopeBucket.fuel,
      BushelSpec.step?, StepOutcome.toOption_accepted, StepOutcome.toOption_refused,
      StepOutcome.toOption_ofOption,
      -BitVec.toNat_sub, -BitVec.toNat_add, -BitVec.toNat_mul, $ls,*])

/-- Close the clock side conditions left by `bushel_exec`. -/
macro "bushel_clock" : tactic =>
  `(tactic| first | done | ((repeat' apply And.intro) <;> bv_omega))

/-! ## 1. `RevocationSetBushel` -/

/-- Four limbs of revocation bits. -/
abbrev RevState := Fin 4 → BitVec 64

/-- Revoke the capabilities of `mask` in limb `limb`. -/
structure RevOp where
  limb : Fin 4
  mask : BitVec 64

/-- Join a mask into one limb. -/
def revJoin (s : RevState) (limb : Fin 4) (mask : BitVec 64) : RevState :=
  fun i => if i = limb then s i ||| mask else s i

theorem revJoin_comm (s : RevState) (l₁ l₂ : Fin 4) (m₁ m₂ : BitVec 64) :
    revJoin (revJoin s l₂ m₂) l₁ m₁ = revJoin (revJoin s l₁ m₁) l₂ m₂ := by
  funext i
  unfold revJoin
  by_cases h1 : i = l₁
  · by_cases h2 : i = l₂
    · simp only [eq_true h1, eq_true h2, ↓reduceIte]
      exact or_right_comm _ _ _
    · simp only [eq_true h1, eq_false h2, ↓reduceIte]
  · by_cases h2 : i = l₂
    · simp only [eq_false h1, eq_true h2, ↓reduceIte]
    · simp only [eq_false h1, eq_false h2, ↓reduceIte]

theorem revJoin_idem (s : RevState) (l : Fin 4) (m : BitVec 64) :
    revJoin (revJoin s l m) l m = revJoin s l m := by
  funext i
  unfold revJoin
  by_cases h : i = l
  · simp only [eq_true h, ↓reduceIte, BitVec.or_assoc, BitVec.or_self]
  · simp only [eq_false h, ↓reduceIte]

/-- A revocation is never refused and moves no value. -/
abbrev revStep : StepFn RevState Unit RevOp Empty :=
  fun _ _ s o => .accepted (revJoin s o.limb o.mask, [])

/-- **Every revocation is coordination-free.** This is the proof the bushel's `@confluent` class
is made of. -/
def revConfluent : ConfluentClass revStep where
  isConfluent := fun _ => true
  proof := fun _ =>
    { quiet := fun _ _ _ _ _ _ h => (Prod.mk.inj (StepOutcome.accepted.inj h)).2.symm
      comm := fun s a b _ _ => revJoin_comm s a.2.limb b.2.limb a.2.mask b.2.mask
      idem := fun s a _ => revJoin_idem s a.2.limb a.2.mask }

/-- A revocation reads no era. -/
def revEra : EraClass revStep := ⟨fun _ => false, fun _ _ _ _ _ _ _ => rfl⟩

bushel RevocationSetBushel where
  State := RevState
  Params := Unit
  Op := RevOp
  Refusal := Empty
  init := fun _ _ => 0#64
  step := revStep
  confluent := revConfluent
  era := revEra
  Inv := fun _ _ => True
  inv_init := fun _ => trivial
  inv_step := fun _ _ _ _ _ _ _ _ => trivial

theorem rev_next (x : RevocationSetBushel.Call) (s : RevState) :
    RevocationSetBushel.next () x s = revJoin s x.2.limb x.2.mask := rfl

/-- The operations `RevocationSetBushel` marks `@confluent` are coordination-free. -/
theorem revocation_iconfluent :
    IConfluent RevocationSetBushel () (fun o => RevocationSetBushel.confluent.isConfluent o = true) :=
  RevocationSetBushel.confluent_iconfluent ()

/-- Replicas that saw the same set of revocations hold the same revocation set, in whatever
order and however often each was delivered. -/
theorem revocation_converges (s : RevState) (l₁ l₂ : List RevocationSetBushel.Call)
    (hset : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    RevocationSetBushel.fold () s l₁ = RevocationSetBushel.fold () s l₂ :=
  revocation_iconfluent.converge l₁ l₂ s (fun _ _ => rfl) (fun _ _ => rfl) hset

/-- No revocation needs an order. -/
theorem revocation_zero_anchor (os : List RevocationSetBushel.Call) :
    RevocationSetBushel.anchorTouches os = 0 :=
  RevocationSetBushel.anchorTouches_confluent os fun _ _ => rfl

/-- The set only grows: a revoked bit stays revoked. -/
theorem revocation_grow_only (s : RevState) (x : RevocationSetBushel.Call) (i : Fin 4) (k : Nat)
    (h : (s i).getLsbD k = true) : (RevocationSetBushel.next () x s i).getLsbD k = true := by
  rw [rev_next]
  unfold revJoin
  split
  · simp [h]
  · exact h

/-! ### The revocation set as a semilattice -/

open PanZk.Layerless in
/-- Revocation sets under limb-wise union. -/
def revLattice : Necessity.Semilattice RevState where
  join a b := fun i => a i ||| b i
  assoc _ _ _ := funext fun _ => BitVec.or_assoc _ _ _
  comm _ _ := funext fun _ => BitVec.or_comm _ _
  idem _ := funext fun _ => BitVec.or_self

/-- What a revocation adds: its mask in its limb. -/
def revPayload (o : RevOp) : RevState := fun i => if i = o.limb then o.mask else 0#64

/-- **`revoke` is a join.** The state after a revocation is the union of the state with the
revocation's payload. -/
theorem revocation_is_join (x : RevocationSetBushel.Call) (s : RevState) :
    RevocationSetBushel.next () x s = IConfluent.joinNext revLattice (some (revPayload x.2)) s := by
  rw [rev_next]
  funext i
  show revJoin s x.2.limb x.2.mask i = (revPayload x.2 i ||| s i)
  unfold revJoin revPayload
  by_cases h : i = x.2.limb
  · simp only [h, ↓reduceIte]
    exact BitVec.or_comm _ _
  · simp only [h, ↓reduceIte]
    exact (BitVec.zero_or).symm

/-- The class again, from the state-based side: a bushel whose operations are joins in a
`Necessity.Semilattice` is `IConfluent`. -/
theorem revocation_iconfluent_of_join : IConfluent RevocationSetBushel () (fun _ => True) :=
  IConfluent.of_join revLattice (fun x => some (revPayload x.2))
    (fun x s _ => revocation_is_join x s)
    (fun _ _ _ _ _ _ h => (Prod.mk.inj (StepOutcome.accepted.inj h)).2.symm)

open PanZk.Layerless in
/-- The revocation set a replica holds is the semilattice merge of the payloads it was sent. -/
theorem revocation_fold_is_merge (s : RevState) (l : List RevocationSetBushel.Call) :
    RevocationSetBushel.fold () s l =
      Necessity.mergeAll revLattice s (l.reverse.filterMap fun x => some (revPayload x.2)) :=
  IConfluent.fold_eq_mergeAll (C := fun _ => True) revLattice (fun x => some (revPayload x.2))
    (fun x s _ => revocation_is_join x s) l s (fun _ _ => trivial)

/-! ### Compiled `revoke` -/

def revBase : Word := 4096#64

def revCell (limb : Pan.Exp) : Pan.Exp := .Op .Add [.Const revBase, .Shift .Lsl limb 3]

/-- `revoke(limb, mask)`: three padding ticks, then join `mask` into cell `limb` when
`limb < 4`. Returns `1` when the join was done. -/
def revCode : List (Name × Pan.Function) :=
  [("revoke", ⟨[⟨"limb", .One⟩, ⟨"mask", .One⟩],
    .Seq .Tick (.Seq .Tick (.Seq .Tick
      (.Seq (.If (.Cmp .Lower (.Var .Local "limb") (.Const 4#64))
          (.Seq (.Store (revCell (.Var .Local "limb"))
                  (.Op .Or [.Load .One (revCell (.Var .Local "limb")), .Var .Local "mask"]))
                (.Return (.Const 1#64)))
          .Skip)
        (.Return (.Const 0#64)))))⟩)]

def revBody : Stmt :=
  .seq .tick (.seq .tick (.seq .tick
    (.seq (.ite (.cmp .Lower (.var 0) (.const 4#64))
        (.seq (.dec 2 (.op .Add (.const revBase) (.shift .Lsl (.var 0) 3))
                (.dec 3 (.op .Or (.load (.op .Add (.const revBase) (.shift .Lsl (.var 0) 3)))
                    (.var 1))
                  (.seq (.store (.var 2) (.var 3)) .skip)))
              (.ret (.const 1#64)))
        .skip)
      (.ret (.const 0#64)))))

def revSrc : OpSource RevocationSetBushel where
  code := revCode
  start := "revoke"
  bound := 0
  L := ⟨4, 4, revBase⟩
  bucket := .small
  nargs := 2
  ntmp := 2
  encMem := fun s => [s 0, s 1, s 2, s 3]
  encOut := fun r => [r.1 0, r.1 1, r.1 2, r.1 3]
  encArgs := fun _ _ o => [BitVec.ofNat 64 o.limb.val, o.mask]

theorem rev_entry : panEntryParams revCode "revoke" 0 = some (List.range 2, revBody) := by
  simp [panEntryParams, panEntryProgParams, compileToCrep, compileFunction, revCode, revCell,
    lookup, makeVarMap, withShape, genList, Pan.sizeOfShape, compile, compileExp, cexpHeads,
    nestedDecs, nestedSeq, stores, loadShape, Stmt.ofCrep, FExp.ofCrep, revBody, revBase]

theorem revCert : OpCert revSrc revBody where
  entry := rev_entry
  bound := by decide
  wf := by simp [revBody, revSrc, Stmt.WF, expWF]
  cost := by decide +kernel
  nvars := rfl
  memLen := fun _ => rfl
  outLen := fun _ => rfl
  argsLen := fun _ _ _ => rfl
  refines := by
    intro c p s o tmp clock htmp hfuel
    obtain ⟨⟨limb, hl⟩, mask⟩ := o
    have hc : 4 ≤ clock.toNat := hfuel
    match tmp, htmp with
    | [t0, t1], _ =>
      match limb, hl with
      | 0, _ => bushel_exec [revSrc, revBody, revBase, revJoin, revStep]; bushel_clock
      | 1, _ => bushel_exec [revSrc, revBody, revBase, revJoin, revStep]; bushel_clock
      | 2, _ => bushel_exec [revSrc, revBody, revBase, revJoin, revStep]; bushel_clock
      | 3, _ =>
        bushel_exec [revSrc, revBody, revBase, revJoin, revStep, show ((3 : Fin 4) : Nat) = 3 from rfl]
        bushel_clock
      | n + 4, h => exact absurd h (by omega)

/-- The emitted `WPRG` bytes decode to the compiled circuit: its counters are bounded by one
number read off the region's syntax (`compileWordRegion_fitsU32_of_cost`). -/
theorem rev_fits : (opCircuit revSrc revBody).FitsU32 :=
  compileWordRegion_fitsU32_of_cost _ revCert.wordIsWord (by decide +kernel)

/-! ## 2. `TabEscrowBushel` -/

theorem toInt_zero_sub (x : BitVec 64) (h : x.toNat < 2 ^ 63) :
    (0#64 - x).toInt = -(x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  split <;> omega

theorem toInt_neg_small (x : BitVec 64) (h : x.toNat < 2 ^ 63) :
    (-x).toInt = -(x.toNat : Int) := by
  have := toInt_zero_sub x h
  rwa [BitVec.zero_sub] at this

/-- The asset, the escrowed budget, the grace window in eras, the first lease expiry, and the two
parties. The budget is below `2^63`, so every payout is a faithful signed 64-bit delta. -/
structure TabParams where
  asset : BitVec 64
  budget : BitVec 64
  grace : BitVec 64
  expiry : BitVec 64
  payer : PrincipalId
  payee : PrincipalId
  budget_lt : budget.toNat < 2 ^ 63

structure TabState where
  asset : BitVec 64
  budget : BitVec 64
  grace : BitVec 64
  expiry : BitVec 64
  settled : BitVec 64
  closed : BitVec 64
  payer : PrincipalId
  payee : PrincipalId

/-- `settle tick` raises the amount drawn to the cumulative total `tick` and pays the payee the
difference; `roll` extends the lease; `expire` returns the remainder to the payer. No operation
carries an era or a caller: both come from the verified call context. -/
inductive TabOp where
  | settle (tick : BitVec 64)
  | roll (newExpiry : BitVec 64)
  | expire

/-- Why the escrow refuses a call. -/
inductive TabRefusal where
  /-- The caller does not hold the authority the operation needs. -/
  | unauthorizedCaller
  /-- The tick is above the escrowed budget, or the units it draws are not all in the slice of
  the caller's allowance. -/
  | budgetExceeded
  /-- The verified era has not reached `expiry + grace`. -/
  | graceNotElapsed
  | alreadyClosed
  /-- The tick is not above the amount already settled. -/
  | staleTick
  /-- The new expiry is earlier than the current one. -/
  | expiryRegress
  deriving DecidableEq, Repr

/-- The bit of an operation in the mask of a grant. -/
def tabBit : TabOp → Nat
  | .settle _ => 0
  | .roll _ => 1
  | .expire => 2

/-- Whether the context carries the authority the operation needs. `settle` is the payee's own
call, on an allowance rooted at the payer. `roll` and `expire` are done for the payer: by the
payer, or by the holder of a grant rooted at the payer that permits the operation. The grant
counts only on an escrow its scope covers (`AuthCtx.actsFor`). -/
def tabAuthorized (c : AuthCtx) (s : TabState) : TabOp → Prop
  | .settle _ => c.caller = s.payee ∧ c.actsFor 0 = s.payer
  | .roll _ => c.actsFor 1 = s.payer
  | .expire => c.actsFor 2 = s.payer

instance (c : AuthCtx) (s : TabState) (o : TabOp) : Decidable (tabAuthorized c s o) := by
  cases o <;> unfold tabAuthorized <;> infer_instance

def tabStep (c : AuthCtx) (s : TabState) : TabOp → StepOutcome TabRefusal (TabState × DeltaVec)
  | .settle tick =>
    if c.caller = s.payee ∧ c.actsFor 0 = s.payer then
      if s.closed = 0#64 then
        if s.settled.toNat < tick.toNat then
          if tick.toNat ≤ s.budget.toNat ∧ c.grant.offset.toNat ≤ s.settled.toNat ∧
              tick.toNat ≤ c.sliceEnd.toNat then
            .accepted ({ s with settled := tick }, [⟨s.asset, 0#64 - (tick - s.settled)⟩])
          else .refused .budgetExceeded
        else .refused .staleTick
      else .refused .alreadyClosed
    else .refused .unauthorizedCaller
  | .roll e =>
    if c.actsFor 1 = s.payer then
      if s.closed = 0#64 then
        if s.expiry.toNat ≤ e.toNat then .accepted ({ s with expiry := e }, [])
        else .refused .expiryRegress
      else .refused .alreadyClosed
    else .refused .unauthorizedCaller
  | .expire =>
    if c.actsFor 2 = s.payer then
      if s.closed = 0#64 then
        if s.expiry.toNat ≤ c.verifiedEra.toNat ∧
            s.grace.toNat ≤ (c.verifiedEra - s.expiry).toNat then
          .accepted ({ s with closed := 1#64 }, [⟨s.asset, 0#64 - (s.budget - s.settled)⟩])
        else .refused .graceNotElapsed
      else .refused .alreadyClosed
    else .refused .unauthorizedCaller

/-- **An unauthorized caller is refused**, for every operation, in every state, whatever else is
true of the call. -/
theorem tab_unauthorized_caller_refused (c : AuthCtx) (s : TabState) (o : TabOp)
    (h : ¬ tabAuthorized c s o) : tabStep c s o = .refused .unauthorizedCaller := by
  cases o <;> simp only [tabAuthorized] at h <;> simp only [tabStep, h, ↓reduceIte]

/-- Nobody but the payee settles. -/
theorem tab_stranger_cannot_settle (c : AuthCtx) (s : TabState) (tick : BitVec 64)
    (h : c.caller ≠ s.payee) : tabStep c s (.settle tick) = .refused .unauthorizedCaller :=
  tab_unauthorized_caller_refused c s _ fun ha =>
    h (show c.caller = s.payee ∧ c.actsFor 0 = s.payer from ha).1

/-- A caller who is not the payer and holds no grant rooted at the payer can neither extend the
lease nor reclaim the escrow. -/
theorem tab_payer_authority_needed (c : AuthCtx) (s : TabState) (hc : c.caller ≠ s.payer)
    (hr : c.grant.root ≠ s.payer) :
    (∀ e, tabStep c s (.roll e) = .refused .unauthorizedCaller) ∧
      tabStep c s .expire = .refused .unauthorizedCaller :=
  ⟨fun _ => tab_unauthorized_caller_refused c s _ (c.actsFor_ne 1 s.payer hc hr),
    tab_unauthorized_caller_refused c s _ (c.actsFor_ne 2 s.payer hc hr)⟩

theorem tabStep_settle_accepted {c : AuthCtx} {s s' : TabState} {tick : BitVec 64} {ds : DeltaVec}
    (h : tabStep c s (.settle tick) = .accepted (s', ds)) :
    c.caller = s.payee ∧ c.actsFor 0 = s.payer ∧ s.closed = 0#64 ∧
      s.settled.toNat < tick.toNat ∧ tick.toNat ≤ s.budget.toNat ∧
      c.grant.offset.toNat ≤ s.settled.toNat ∧ tick.toNat ≤ c.sliceEnd.toNat ∧
      s' = { s with settled := tick } ∧ ds = [⟨s.asset, 0#64 - (tick - s.settled)⟩] := by
  simp only [tabStep] at h
  split at h
  · rename_i ha
    split at h
    · rename_i hc
      split at h
      · rename_i ht
        split at h
        · rename_i hb
          obtain ⟨e1, e2⟩ := Prod.mk.inj (StepOutcome.accepted.inj h)
          exact ⟨ha.1, ha.2, hc, ht, hb.1, hb.2.1, hb.2.2, e1.symm, e2.symm⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem tabStep_roll_accepted {c : AuthCtx} {s s' : TabState} {e : BitVec 64} {ds : DeltaVec}
    (h : tabStep c s (.roll e) = .accepted (s', ds)) :
    c.actsFor 1 = s.payer ∧ s.closed = 0#64 ∧ s.expiry.toNat ≤ e.toNat ∧
      s' = { s with expiry := e } ∧ ds = [] := by
  simp only [tabStep] at h
  split at h
  · rename_i ha
    split at h
    · rename_i hc
      split at h
      · rename_i he
        obtain ⟨e1, e2⟩ := Prod.mk.inj (StepOutcome.accepted.inj h)
        exact ⟨ha, hc, he, e1.symm, e2.symm⟩
      · cases h
    · cases h
  · cases h

theorem tabStep_expire_accepted {c : AuthCtx} {s s' : TabState} {ds : DeltaVec}
    (h : tabStep c s .expire = .accepted (s', ds)) :
    c.actsFor 2 = s.payer ∧ s.closed = 0#64 ∧ s.expiry.toNat ≤ c.verifiedEra.toNat ∧
      s.grace.toNat ≤ (c.verifiedEra - s.expiry).toNat ∧ s' = { s with closed := 1#64 } ∧
      ds = [⟨s.asset, 0#64 - (s.budget - s.settled)⟩] := by
  simp only [tabStep] at h
  split at h
  · rename_i ha
    split at h
    · rename_i hc
      split at h
      · rename_i hg
        obtain ⟨e1, e2⟩ := Prod.mk.inj (StepOutcome.accepted.inj h)
        exact ⟨ha, hc, hg.1, hg.2, e1.symm, e2.symm⟩
      · cases h
    · cases h
  · cases h

/-- The fixed fields are the parameters, the lease expiry never moves earlier than the one the
parties agreed, and the amount settled never exceeds the budget. -/
def TabInv (p : TabParams) (s : TabState) : Prop :=
  s.asset = p.asset ∧ s.budget = p.budget ∧ s.grace = p.grace ∧ s.payer = p.payer ∧
    s.payee = p.payee ∧ p.expiry.toNat ≤ s.expiry.toNat ∧ s.settled.toNat ≤ s.budget.toNat

theorem tabInv_init (p : TabParams) :
    TabInv p ⟨p.asset, p.budget, p.grace, p.expiry, 0#64, 0#64, p.payer, p.payee⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by simp⟩

theorem tabInv_step (c : AuthCtx) (p : TabParams) (s : TabState) (o : TabOp) (s' : TabState)
    (ds : DeltaVec) (hi : TabInv p s) (h : tabStep c s o = .accepted (s', ds)) : TabInv p s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hi
  cases o with
  | settle tick =>
    obtain ⟨_, _, _, _, hb, _, _, rfl, _⟩ := tabStep_settle_accepted h
    exact ⟨h1, h2, h3, h4, h5, h6, hb⟩
  | roll e =>
    obtain ⟨_, _, he, rfl, _⟩ := tabStep_roll_accepted h
    exact ⟨h1, h2, h3, h4, h5, Nat.le_trans h6 he, h7⟩
  | expire =>
    obtain ⟨_, _, _, _, rfl, _⟩ := tabStep_expire_accepted h
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- The escrow's transition as a bushel step: the parameters are fixed in the state. -/
abbrev tabStepP : StepFn TabState TabParams TabOp TabRefusal := fun c _ s o => tabStep c s o

/-- Only `expire` reads the verified era. -/
def tabReadsEra : TabOp → Bool
  | .expire => true
  | _ => false

/-- `settle` and `roll` give the same outcome at every verified era. -/
def tabEra : EraClass tabStepP where
  readsEra := tabReadsEra
  indep := by
    intro c c' p s o h hs
    have ha := fun bit => hs.actsFor bit
    cases o with
    | settle tick => simp only [tabStepP, tabStep, ha, hs.1, hs.2.1, hs.sliceEnd]
    | roll e => simp only [tabStepP, tabStep, ha]
    | expire => exact absurd h (by decide)

bushel TabEscrowBushel where
  State := TabState
  Params := TabParams
  Op := TabOp
  Refusal := TabRefusal
  init := fun p => ⟨p.asset, p.budget, p.grace, p.expiry, 0#64, 0#64, p.payer, p.payee⟩
  step := tabStepP
  era := tabEra
  cohort := fun _ s => [s.payer, s.payee]
  Inv := TabInv
  inv_init := tabInv_init
  inv_step := fun c p s o s' ds hi h => tabInv_step c p s o s' ds hi h

/-- **`settled ≤ budget`** in every reachable state. -/
theorem tab_settled_le_budget (p : TabParams) (os : List TabEscrowBushel.Call) (s' : TabState)
    (ds : DeltaVec) (h : TabEscrowBushel.run p (TabEscrowBushel.init p) os = some (s', ds)) :
    s'.settled.toNat ≤ p.budget.toNat := by
  obtain ⟨_, h2, _, _, _, _, h7⟩ := TabEscrowBushel.inv_reachable p os s' ds h
  rw [← h2]
  exact h7

/-- **No early expiry.** The reclaim is accepted only when the verified era of the call has
reached the agreed expiry plus the grace window, however the lease was rolled in between. The
era is the context's, checked against an anchor; the caller cannot choose it. -/
theorem tab_no_early_expiry (c : AuthCtx) (p : TabParams) (s : TabState)
    (r : TabState × DeltaVec) (hi : TabInv p s) (h : tabStep c s .expire = .accepted r) :
    p.expiry.toNat + p.grace.toNat ≤ c.verifiedEra.toNat := by
  obtain ⟨_, _, hge, hgr, _, _⟩ := tabStep_expire_accepted (s' := r.1) (ds := r.2) h
  obtain ⟨_, _, h3, _, _, h6, _⟩ := hi
  rw [← h3]
  have e : (c.verifiedEra - s.expiry).toNat = c.verifiedEra.toNat - s.expiry.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)
  omega

/-- Before the grace window has passed, the reclaim is not accepted in any reachable state, for
any caller and any grant. -/
theorem tab_expire_refused_early (p : TabParams) (os : List TabEscrowBushel.Call) (s : TabState)
    (ds : DeltaVec) (hrun : TabEscrowBushel.run p (TabEscrowBushel.init p) os = some (s, ds))
    (c : AuthCtx) (hearly : c.verifiedEra.toNat < p.expiry.toNat + p.grace.toNat) :
    TabEscrowBushel.step? c p s .expire = none := by
  cases h : TabEscrowBushel.step? c p s .expire with
  | none => rfl
  | some r =>
    have := tab_no_early_expiry c p s r (TabEscrowBushel.inv_reachable p os s ds hrun)
      (TabEscrowBushel.step?_eq_some.mp h)
    omega

/-- **A stale era is safe for the reclaim.** A verified era is a lower bound on the time: if the
reclaim is accepted at the verified era, the deadline has passed at every later era too. -/
theorem tab_expire_sound_under_stale_era (c : AuthCtx) (p : TabParams) (s : TabState)
    (r : TabState × DeltaVec) (hi : TabInv p s) (h : tabStep c s .expire = .accepted r)
    (trueEra : Nat) (hle : c.verifiedEra.toNat ≤ trueEra) :
    p.expiry.toNat + p.grace.toNat ≤ trueEra :=
  Nat.le_trans (tab_no_early_expiry c p s r hi h) hle

/-- While the tab is open, the payee holding an allowance from the payer can settle any tick
above the amount settled and within the budget, when the units it draws are in the allowance's
slice. -/
theorem tab_payee_can_settle (c : AuthCtx) (s : TabState) (tick : BitVec 64)
    (hp : c.caller = s.payee) (ha : c.actsFor 0 = s.payer) (hc : s.closed = 0#64)
    (ht : s.settled.toNat < tick.toNat) (hb : tick.toNat ≤ s.budget.toNat)
    (hlo : c.grant.offset.toNat ≤ s.settled.toNat) (hhi : tick.toNat ≤ c.sliceEnd.toNat) :
    tabStep c s (.settle tick) =
      .accepted ({ s with settled := tick }, [⟨s.asset, 0#64 - (tick - s.settled)⟩]) := by
  simp only [tabStep, hp, ha, hc, ht, hb, hlo, hhi, and_self, eq_self, ↓reduceIte]

/-- **A settlement draws units of the caller's slice and no others.** The units an accepted
`settle` pays out, `settled .. tick - 1`, all lie in `[offset, offset + cap)` of the caller's
grant, so it pays out at most the slice's length. -/
theorem tab_settle_within_slice (c : AuthCtx) (s s' : TabState) (tick : BitVec 64)
    (ds : DeltaVec) (h : tabStep c s (.settle tick) = .accepted (s', ds)) :
    c.grant.sliceLo ≤ s.settled.toNat ∧ tick.toNat ≤ c.grant.sliceHi ∧
      tick.toNat - s.settled.toNat ≤ c.grant.cap.toNat := by
  obtain ⟨_, _, _, _, _, hlo, hhi, _, _⟩ := tabStep_settle_accepted h
  rw [c.sliceEnd_toNat] at hhi
  have hlen := c.grant.sliceHi_sub_sliceLo
  have hlo' : c.grant.sliceLo ≤ s.settled.toNat := hlo
  exact ⟨hlo', hhi, by omega⟩

/-- **Two allowances with disjoint slices never pay out the same unit.** If a settlement under
one grant is accepted in some state and a settlement under the other in some state, the unit
ranges they draw do not meet. -/
theorem tab_disjoint_slices_disjoint_units (c₁ c₂ : AuthCtx) (s₁ s₁' s₂ s₂' : TabState)
    (t₁ t₂ : BitVec 64) (d₁ d₂ : DeltaVec) (hdis : SliceDisjoint c₁.grant c₂.grant)
    (h₁ : tabStep c₁ s₁ (.settle t₁) = .accepted (s₁', d₁))
    (h₂ : tabStep c₂ s₂ (.settle t₂) = .accepted (s₂', d₂)) :
    t₁.toNat ≤ s₂.settled.toNat ∨ t₂.toNat ≤ s₁.settled.toNat := by
  obtain ⟨a1, a2, _⟩ := tab_settle_within_slice c₁ s₁ s₁' t₁ d₁ h₁
  obtain ⟨b1, b2, _⟩ := tab_settle_within_slice c₂ s₂ s₂' t₂ d₂ h₂
  unfold SliceDisjoint at hdis
  omega

/-- **An allowance on one escrow is no allowance on another.** A caller who is not the payer and
whose grant is scoped to another object is refused every operation: the grant's root, mask and
slice do not matter. -/
theorem tooth_tab_grant_cannot_touch_sibling (c : AuthCtx) (s : TabState) (o : TabOp)
    (b : BushelId) (i : ObjectName) (hs : c.grant.scope = .object b i)
    (ht : c.target ≠ ⟨b, i⟩) (hc : c.caller ≠ s.payer) :
    tabStep c s o = .refused .unauthorizedCaller := by
  have hout : ∀ bit, c.actsFor bit = c.caller := fun bit =>
    c.actsForOn_out_of_scope c.target bit (by
      rw [hs]
      cases hcov : (GrantScope.object b i).covers c.target with
      | false => rfl
      | true => exact absurd ((GrantScope.object_covers_iff b i c.target).mp hcov) ht)
  refine tab_unauthorized_caller_refused c s o fun ha => ?_
  cases o <;> simp only [tabAuthorized, hout] at ha
  · exact hc ha.2
  · exact hc ha
  · exact hc ha

/-- **Self-bound sibling refusal (no trusted `c.target` hypothesis).** Dispatching any call
to sibling escrow `⟨b, j⟩` (`j ≠ i`) under a grant scoped to `⟨b, i⟩` fails unconditionally,
whether `c.target` truthfully names `⟨b, j⟩` or was spoofed to `⟨b, i⟩`. -/
theorem tooth_tab_grant_cannot_touch_sibling_selfBound (c : AuthCtx) (p : TabParams) (s : TabState)
    (o : TabOp) (b : BushelId) (i j : ObjectName) (hs : c.grant.scope = .object b i)
    (hne : j ≠ i) (hc : c.caller ≠ s.payer) :
    TabEscrowBushel.stepOn ⟨b, j⟩ c p s o = none := by
  by_cases ht : c.target = ⟨b, j⟩
  · rw [TabEscrowBushel.stepOn_eq_step?_of_eq ⟨b, j⟩ c p s o ht]
    have hneT : c.target ≠ ⟨b, i⟩ := by
      rw [ht]
      intro hEq
      exact hne (Target.mk.inj hEq).2
    show (tabStep c s o).toOption = none
    rw [tooth_tab_grant_cannot_touch_sibling c s o b i hs hneT hc]
    rfl
  · exact TabEscrowBushel.stepOn_refuses_spoofed_target ⟨b, j⟩ c p s o ht

/-- **An allowance waiting on a third party settles nothing until the third party speaks.** A
caller who is not the payer, whose grant has a caveat no presented discharge answers on the
target, is refused every operation. -/
theorem tab_unmet_caveat_refused (c : AuthCtx) (s : TabState) (o : TabOp)
    (cav : ThirdPartyCaveat) (hcav : cav ∈ c.grant.caveats)
    (hn : ∀ d ∈ c.discharges, d.discharges cav c.caller c.target c.callDigest = false)
    (hc : c.caller ≠ s.payer) :
    tabStep c s o = .refused .unauthorizedCaller := by
  have hout : ∀ bit, c.actsFor bit = c.caller := fun bit =>
    c.unmet_third_party_caveat_refused c.target bit cav hcav hn
  refine tab_unauthorized_caller_refused c s o fun ha => ?_
  cases o <;> simp only [tabAuthorized, hout] at ha
  · exact hc ha.2
  · exact hc ha
  · exact hc ha

/-- **A discharge scoped to one escrow cannot authorize a sibling escrow.** Even under a
bushel-wide grant waiting on a third-party caveat, discharges scoped to `⟨b, i⟩` are refused on
sibling `⟨b, j⟩` (`j ≠ i`), with no trusted `c.target` hypothesis. -/
theorem tooth_tab_cross_target_discharge_refused (c : AuthCtx) (p : TabParams) (s : TabState)
    (o : TabOp) (b : BushelId) (i j : ObjectName) (cav : ThirdPartyCaveat)
    (hcav : cav ∈ c.grant.caveats)
    (hscope : ∀ d ∈ c.discharges, d.targetScope = .object b i)
    (hne : j ≠ i) (hc : c.caller ≠ s.payer) :
    TabEscrowBushel.stepOn ⟨b, j⟩ c p s o = none := by
  by_cases ht : c.target = ⟨b, j⟩
  · rw [TabEscrowBushel.stepOn_eq_step?_of_eq ⟨b, j⟩ c p s o ht]
    show (tabStep c s o).toOption = none
    have href : tabStep c s o = .refused .unauthorizedCaller := by
      refine tab_unmet_caveat_refused c s o cav hcav (fun d hd => ?_) hc
      refine AuthCtx.discharge_out_of_scope d cav c.caller c.target c.callDigest ?_
      rw [hscope d hd, ht]
      simp [GrantScope.covers, hne]
    rw [href]
    rfl
  · exact TabEscrowBushel.stepOn_refuses_spoofed_target ⟨b, j⟩ c p s o ht

/-- A settlement moves exactly the difference between the tick and the amount already settled
out of the escrow, as a signed integer. -/
theorem tab_settle_pays_exactly (c : AuthCtx) (p : TabParams) (s s' : TabState)
    (tick : BitVec 64) (ds : DeltaVec) (hi : TabInv p s)
    (h : tabStep c s (.settle tick) = .accepted (s', ds)) :
    DeltaVec.net ds p.asset = -((tick.toNat - s.settled.toNat : Nat) : Int) := by
  obtain ⟨h1, h2, _, _, _, _, _⟩ := hi
  obtain ⟨_, _, _, ht, hb, _, _, _, rfl⟩ := tabStep_settle_accepted h
  have hlt : (tick - s.settled).toNat < 2 ^ 63 := by
    have hbl := p.budget_lt
    rw [h2] at hb
    have e : (tick - s.settled).toNat = tick.toNat - s.settled.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt ht))
    omega
  have e : (tick - s.settled).toNat = tick.toNat - s.settled.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt ht))
  show (if s.asset = p.asset then (0#64 - (tick - s.settled)).toInt else 0) + 0 = _
  simp only [h1, eq_self, ↓reduceIte, Int.add_zero]
  rw [toInt_zero_sub _ hlt, e]

/-- **A refused call changes nothing and leaves a receipt.** The journal step of a refused call
keeps the escrow's state and sequence number, emits no delta, and records the reason at the
commitment of the unchanged state. -/
theorem tab_refusal_recorded (H : Nat × TabState → Digest50) (dom : OrderingDomain)
    (p : TabParams) (n : Nat) (s : TabState) (x : TabEscrowBushel.Call) (r : TabRefusal)
    (h : tabStep x.1 s x.2 = .refused r) :
    TabEscrowBushel.exec H dom p n s x =
      ((n, s), [], .refused ⟨H (n, s), x.1.caller, x.1.verifiedEra, r⟩) :=
  BushelSpec.exec_refused (B := TabEscrowBushel) H dom p n s x r h

/-- The reclaim reads a deadline, so it needs an anchor whoever calls it. -/
theorem tab_expire_needs_anchor (c : AuthCtx) (p : TabParams) (s : TabState) :
    (PubLeg.mk TabEscrowBushel c p s .expire).needsAnchor = true :=
  PubLeg.needsAnchor_of_deadline _ rfl rfl

/-- A call from outside the escrow's two parties needs an anchor. -/
theorem tab_stranger_needs_anchor (c : AuthCtx) (p : TabParams) (s : TabState) (o : TabOp)
    (h1 : c.caller ≠ s.payer) (h2 : c.caller ≠ s.payee) :
    (PubLeg.mk TabEscrowBushel c p s o).needsAnchor = true :=
  PubLeg.needsAnchor_of_stranger _ rfl (by simp [h1, h2])

/-- A settlement or a lease extension called by one of the two parties needs no anchor: the
parties are bonded and neither operation reads a deadline. -/
theorem tab_party_needs_no_anchor (c : AuthCtx) (p : TabParams) (s : TabState) (o : TabOp)
    (hp : c.caller = s.payer ∨ c.caller = s.payee) (ho : tabReadsEra o = false) :
    (PubLeg.mk TabEscrowBushel c p s o).needsAnchor = false := by
  rcases hp with e | e <;>
    simp [PubLeg.needsAnchor, TabEscrowBushel, emptyConfluent, tabEra, ho, e]

/-- The word cells of an escrow state. -/
def tabCells (s : TabState) : List Word :=
  [s.asset, s.budget, s.grace, s.expiry, s.settled, s.closed, s.payer, s.payee]

/-- The conservation port cells of a step that emits at most one delta. -/
def deltaPort : DeltaVec → List Word
  | [d] => [d.asset, d.delta]
  | _ => [0#64, 0#64]

def tK (w : Nat) : Pan.Exp := .Const (BitVec.ofNat 64 w)
def tV (n : String) : Pan.Exp := .Var .Local n
def ticks3 (p : Pan.Prog) : Pan.Prog := .Seq .Tick (.Seq .Tick (.Seq .Tick p))
def seqs : List Pan.Prog → Pan.Prog
  | [] => .Skip
  | [p] => p
  | p :: ps => .Seq p (seqs ps)

/-! ## 3. `PiecewiseLpBushel` -/

/-- Two assets and a fan of two segments, each with a constant price (quote per base) and an
initial base reserve. Prices are positive and below `2^31`; each segment's notional is below
`2^63`. -/
structure LpParams where
  base : BitVec 64
  quote : BitVec 64
  price : Fin 2 → BitVec 64
  reserve : Fin 2 → BitVec 64
  price_pos : ∀ i, 1 ≤ (price i).toNat
  price_lt : ∀ i, (price i).toNat < 2 ^ 31
  notional_lt : ∀ i, (reserve i).toNat * (price i).toNat < 2 ^ 63

/-- Per segment: its price, its base reserve `r` and the quote `q` it has collected. -/
structure LpState where
  base : BitVec 64
  quote : BitVec 64
  price : Fin 2 → BitVec 64
  r : Fin 2 → BitVec 64
  q : Fin 2 → BitVec 64

/-- `buy i qty`: a trader takes `qty` base from segment `i` and pays `qty * price i` quote.
`sell i qty` is the reverse trade at the same price. -/
inductive LpOp where
  | buy (seg : Fin 2) (qty : BitVec 64)
  | sell (seg : Fin 2) (qty : BitVec 64)

def upd (f : Fin 2 → BitVec 64) (i : Fin 2) (v : BitVec 64) : Fin 2 → BitVec 64 :=
  fun j => if j = i then v else f j

/-- Why the position refuses a trade. -/
inductive LpRefusal where
  /-- A buy of more base than the segment holds. -/
  | insufficientReserve
  /-- A sell the segment has not collected enough quote to pay for. -/
  | insufficientQuote
  /-- A sell of `2^32` or more base in one trade. -/
  | quantityTooLarge
  deriving DecidableEq, Repr

/-- The reason a trade that `lpStep` does not accept is refused for. -/
def lpWhy : LpOp → LpRefusal
  | .buy _ _ => .insufficientReserve
  | .sell _ qty => if qty.toNat < 4294967296 then .insufficientQuote else .quantityTooLarge

def lpStep (s : LpState) : LpOp → Option (LpState × DeltaVec)
  | .buy i qty =>
    if qty.toNat ≤ (s.r i).toNat then
      some ({ s with q := upd s.q i (s.q i + qty * s.price i), r := upd s.r i (s.r i - qty) },
        [⟨s.base, 0#64 - qty⟩, ⟨s.quote, qty * s.price i⟩])
    else none
  | .sell i qty =>
    if qty.toNat < 4294967296 ∧ (qty * s.price i).toNat ≤ (s.q i).toNat then
      some ({ s with q := upd s.q i (s.q i - qty * s.price i), r := upd s.r i (s.r i + qty) },
        [⟨s.base, qty⟩, ⟨s.quote, 0#64 - qty * s.price i⟩])
    else none

/-- **Exact integer accounting.** In every segment, the quote collected plus the reserve valued
at the segment's price is the segment's initial notional, as natural numbers. -/
def LpInv (p : LpParams) (s : LpState) : Prop :=
  s.base = p.base ∧ s.quote = p.quote ∧ s.price = p.price ∧
    ∀ i, (s.q i).toNat + (s.r i).toNat * (p.price i).toNat =
      (p.reserve i).toNat * (p.price i).toNat

theorem lpInv_init (p : LpParams) : LpInv p ⟨p.base, p.quote, p.price, p.reserve, fun _ => 0#64⟩ :=
  ⟨rfl, rfl, rfl, fun i => by simp⟩

theorem lpInv_step (p : LpParams) (s : LpState) (o : LpOp) (s' : LpState) (ds : DeltaVec)
    (hi : LpInv p s) (h : lpStep s o = some (s', ds)) : LpInv p s' := by
  obtain ⟨hb, hq, hp, hK⟩ := hi
  cases o with
  | buy i qty =>
    simp only [lpStep] at h
    split at h
    · rename_i hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      refine ⟨hb, hq, hp, fun j => ?_⟩
      show (upd s.q i (s.q i + qty * s.price i) j).toNat +
        (upd s.r i (s.r i - qty) j).toNat * (p.price j).toNat = _
      unfold upd
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceIte]
        have hKj := hK j
        have hlt := p.notional_lt j
        rw [hp]
        have hmul : qty.toNat * (p.price j).toNat ≤ (s.r j).toNat * (p.price j).toNat :=
          Nat.mul_le_mul_right _ hg
        have e1 : (qty * p.price j).toNat = qty.toNat * (p.price j).toNat := by
          rw [BitVec.toNat_mul]
          exact Nat.mod_eq_of_lt (by omega)
        have e2 : (s.q j + qty * p.price j).toNat =
            (s.q j).toNat + qty.toNat * (p.price j).toNat := by
          rw [BitVec.toNat_add, e1]
          exact Nat.mod_eq_of_lt (by omega)
        have e3 : (s.r j - qty).toNat = (s.r j).toNat - qty.toNat :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hg)
        rw [e2, e3, Nat.sub_mul]
        omega
      · simp only [eq_false hj, ↓reduceIte]
        exact hK j
    · cases h
  | sell i qty =>
    simp only [lpStep] at h
    split at h
    · rename_i hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      refine ⟨hb, hq, hp, fun j => ?_⟩
      show (upd s.q i (s.q i - qty * s.price i) j).toNat +
        (upd s.r i (s.r i + qty) j).toNat * (p.price j).toNat = _
      unfold upd
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceIte]
        have hKj := hK j
        have hlt := p.notional_lt j
        have hpos := p.price_pos j
        have hplt := p.price_lt j
        obtain ⟨hq32, hle⟩ := hg
        rw [hp] at hle ⊢
        have hprod : qty.toNat * (p.price j).toNat < 4294967296 * 2 ^ 31 :=
          Nat.mul_lt_mul'' hq32 hplt
        have e1 : (qty * p.price j).toNat = qty.toNat * (p.price j).toNat := by
          rw [BitVec.toNat_mul]
          exact Nat.mod_eq_of_lt (by omega)
        have e2 : (s.q j - qty * p.price j).toNat =
            (s.q j).toNat - qty.toNat * (p.price j).toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), e1]
        have hr : (s.r j).toNat ≤ (s.r j).toNat * (p.price j).toNat :=
          Nat.le_mul_of_pos_right _ hpos
        have e3 : (s.r j + qty).toNat = (s.r j).toNat + qty.toNat := by
          rw [BitVec.toNat_add]
          exact Nat.mod_eq_of_lt (by omega)
        rw [e1] at hle
        rw [e2, e3, Nat.add_mul]
        omega
      · simp only [eq_false hj, ↓reduceIte]
        exact hK j
    · cases h

bushel PiecewiseLpBushel where
  State := LpState
  Params := LpParams
  Op := LpOp
  Refusal := LpRefusal
  init := fun p => ⟨p.base, p.quote, p.price, p.reserve, fun _ => 0#64⟩
  step := fun _ _ s o => StepOutcome.ofOption (lpWhy o) (lpStep s o)
  Inv := LpInv
  inv_init := lpInv_init
  inv_step := fun _ p s o s' ds hi h =>
    lpInv_step p s o s' ds hi (StepOutcome.ofOption_eq_accepted.mp h)

/-- Every reachable state of the position keeps each segment's notional exactly. -/
theorem lp_notional_exact (p : LpParams) (os : List PiecewiseLpBushel.Call) (s' : LpState)
    (ds : DeltaVec)
    (h : PiecewiseLpBushel.run p (PiecewiseLpBushel.init p) os = some (s', ds)) (i : Fin 2) :
    (s'.q i).toNat + (s'.r i).toNat * (p.price i).toNat =
      (p.reserve i).toNat * (p.price i).toNat :=
  (PiecewiseLpBushel.inv_reachable p os s' ds h).2.2.2 i

/-- **A buy is priced exactly.** The base the position gives up, valued at the segment's price,
is the quote it receives, as signed integers. -/
theorem lp_buy_exact (p : LpParams) (s s' : LpState) (i : Fin 2) (qty : BitVec 64)
    (ds : DeltaVec) (hi : LpInv p s) (hne : p.base ≠ p.quote)
    (h : lpStep s (.buy i qty) = some (s', ds)) :
    DeltaVec.net ds p.quote + DeltaVec.net ds p.base * ((p.price i).toNat : Int) = 0 := by
  obtain ⟨hb, hq, hp, hK⟩ := hi
  simp only [lpStep] at h
  split at h
  · rename_i hg
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    have hKi := hK i
    have hlt := p.notional_lt i
    have hpos := p.price_pos i
    have hmul : qty.toNat * (p.price i).toNat ≤ (s.r i).toNat * (p.price i).toNat :=
      Nat.mul_le_mul_right _ hg
    have hr : (s.r i).toNat ≤ (s.r i).toNat * (p.price i).toNat :=
      Nat.le_mul_of_pos_right _ hpos
    have e1 : (qty * p.price i).toNat = qty.toNat * (p.price i).toNat := by
      rw [BitVec.toNat_mul]
      exact Nat.mod_eq_of_lt (by omega)
    have e2 : (qty * p.price i).toInt = ((qty.toNat * (p.price i).toNat : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, e1]
      split <;> omega
    have e3 : (0#64 - qty).toInt = -(qty.toNat : Int) := toInt_zero_sub qty (by omega)
    have hne' : p.quote ≠ p.base := fun e => hne e.symm
    simp only [DeltaVec.net, hb, hq, hp, hne, hne', ↓reduceIte, e2, e3]
    rw [Int.natCast_mul]
    simp only [Int.add_zero, Int.zero_add, Int.neg_mul]
    omega
  · cases h

/-! ### Compiled `lp` -/

def lpBase : Word := 16384#64

/-- The conservation port cells of a step that emits two deltas. -/
def deltaPort2 : DeltaVec → List Word
  | [d₀, d₁] => [d₀.asset, d₀.delta, d₁.asset, d₁.delta]
  | _ => [0#64, 0#64, 0#64, 0#64]

def lc (i : Nat) : Pan.Exp := tK (16384 + 8 * i)
def ll (i : Nat) : Pan.Exp := .Load .One (lc i)
def lseg (off : Nat) : Pan.Exp := .Op .Add [tK (16384 + 8 * off), .Shift .Lsl (tV "seg") 3]
def lsl (off : Nat) : Pan.Exp := .Load .One (lseg off)

/-- `lp(tag, seg, qty)` over the cells `base quote P0 P1 r0 r1 q0 q1` and two delta ports:
tag `0` buys from segment `seg`, tag `1` sells to it. -/
def lpCode : List (Name × Pan.Function) :=
  [("lp", ⟨[⟨"tag", .One⟩, ⟨"seg", .One⟩, ⟨"qty", .One⟩],
    ticks3 (.Seq
      (.If (.Cmp .Lower (tV "seg") (tK 2))
        (.Seq
          (.If (.Cmp .Equal (tV "tag") (tK 0))
            (.If (.Cmp .NotLower (lsl 4) (tV "qty"))
              (seqs [.Store (lseg 6) (.Op .Add [lsl 6, .PanopMul [tV "qty", lsl 2]]),
                     .Store (lseg 4) (.Op .Sub [lsl 4, tV "qty"]),
                     .Store (lc 8) (ll 0),
                     .Store (lc 9) (.Op .Sub [tK 0, tV "qty"]),
                     .Store (lc 10) (ll 1),
                     .Store (lc 11) (.PanopMul [tV "qty", lsl 2]),
                     .Return (tK 1)])
              .Skip)
            .Skip)
          (.If (.Cmp .Equal (tV "tag") (tK 1))
            (.If (.Cmp .Lower (tV "qty") (tK 4294967296))
              (.If (.Cmp .NotLower (lsl 6) (.PanopMul [tV "qty", lsl 2]))
                (seqs [.Store (lseg 6) (.Op .Sub [lsl 6, .PanopMul [tV "qty", lsl 2]]),
                       .Store (lseg 4) (.Op .Add [lsl 4, tV "qty"]),
                       .Store (lc 8) (ll 0),
                       .Store (lc 9) (tV "qty"),
                       .Store (lc 10) (ll 1),
                       .Store (lc 11) (.Op .Sub [tK 0, .PanopMul [tV "qty", lsl 2]]),
                       .Return (tK 1)])
                .Skip)
              .Skip)
            .Skip))
        .Skip)
      (.Return (tK 0)))⟩)]

def lpBody : Stmt :=
    (.seq .tick
      (.seq .tick
      (.seq .tick
      (.seq (.ite (.cmp .Lower (.var 1) (.const 2#64))
      (.seq (.ite (.cmp .Equal (.var 0) (.const 0#64))
        (.ite (.cmp .NotLower (.load (.op .Add (.const 16416#64) (.shift .Lsl (.var 1) 3))) (.var 2))
          (.seq (.dec 3 (.op .Add (.const 16432#64) (.shift .Lsl (.var 1) 3))
            (.dec 4 (.op .Add (.load (.op .Add (.const 16432#64) (.shift .Lsl (.var 1) 3))) (.mul (.var 2) (.load (.op .Add (.const 16400#64) (.shift .Lsl (.var 1) 3)))))
              (.seq (.store (.var 3) (.var 4))
                .skip)))
            (.seq (.dec 3 (.op .Add (.const 16416#64) (.shift .Lsl (.var 1) 3))
            (.dec 4 (.op .Sub (.load (.op .Add (.const 16416#64) (.shift .Lsl (.var 1) 3))) (.var 2))
              (.seq (.store (.var 3) (.var 4))
                .skip)))
            (.seq (.dec 3 (.const 16448#64)
            (.dec 4 (.load (.const 16384#64))
              (.seq (.store (.var 3) (.var 4))
                .skip)))
            (.seq (.dec 3 (.const 16456#64)
            (.dec 4 (.op .Sub (.const 0#64) (.var 2))
              (.seq (.store (.var 3) (.var 4))
                .skip)))
            (.seq (.dec 3 (.const 16464#64)
            (.dec 4 (.load (.const 16392#64))
              (.seq (.store (.var 3) (.var 4))
                .skip)))
            (.seq (.dec 3 (.const 16472#64)
            (.dec 4 (.mul (.var 2) (.load (.op .Add (.const 16400#64) (.shift .Lsl (.var 1) 3))))
              (.seq (.store (.var 3) (.var 4))
                .skip)))
            (.ret (.const 1#64))))))))
          .skip)
        .skip)
        (.ite (.cmp .Equal (.var 0) (.const 1#64))
        (.ite (.cmp .Lower (.var 2) (.const 4294967296#64))
          (.ite (.cmp .NotLower (.load (.op .Add (.const 16432#64) (.shift .Lsl (.var 1) 3))) (.mul (.var 2) (.load (.op .Add (.const 16400#64) (.shift .Lsl (.var 1) 3)))))
            (.seq (.dec 3 (.op .Add (.const 16432#64) (.shift .Lsl (.var 1) 3))
              (.dec 4 (.op .Sub (.load (.op .Add (.const 16432#64) (.shift .Lsl (.var 1) 3))) (.mul (.var 2) (.load (.op .Add (.const 16400#64) (.shift .Lsl (.var 1) 3)))))
                (.seq (.store (.var 3) (.var 4))
                  .skip)))
              (.seq (.dec 3 (.op .Add (.const 16416#64) (.shift .Lsl (.var 1) 3))
              (.dec 4 (.op .Add (.load (.op .Add (.const 16416#64) (.shift .Lsl (.var 1) 3))) (.var 2))
                (.seq (.store (.var 3) (.var 4))
                  .skip)))
              (.seq (.dec 3 (.const 16448#64)
              (.dec 4 (.load (.const 16384#64))
                (.seq (.store (.var 3) (.var 4))
                  .skip)))
              (.seq (.dec 3 (.const 16456#64)
              (.dec 4 (.var 2)
                (.seq (.store (.var 3) (.var 4))
                  .skip)))
              (.seq (.dec 3 (.const 16464#64)
              (.dec 4 (.load (.const 16392#64))
                (.seq (.store (.var 3) (.var 4))
                  .skip)))
              (.seq (.dec 3 (.const 16472#64)
              (.dec 4 (.op .Sub (.const 0#64) (.mul (.var 2) (.load (.op .Add (.const 16400#64) (.shift .Lsl (.var 1) 3)))))
                (.seq (.store (.var 3) (.var 4))
                  .skip)))
              (.ret (.const 1#64))))))))
            .skip)
          .skip)
        .skip))
      .skip)
      (.ret (.const 0#64))))))

def lpArgs : LpOp → List Word
  | .buy i qty => [0#64, BitVec.ofNat 64 i.val, qty]
  | .sell i qty => [1#64, BitVec.ofNat 64 i.val, qty]

def lpCells (s : LpState) : List Word :=
  [s.base, s.quote, s.price 0, s.price 1, s.r 0, s.r 1, s.q 0, s.q 1]

def lpSrc : OpSource PiecewiseLpBushel where
  code := lpCode
  start := "lp"
  bound := 0
  L := ⟨5, 12, lpBase⟩
  bucket := .small
  nargs := 3
  ntmp := 2
  encMem := fun s => lpCells s ++ [0#64, 0#64, 0#64, 0#64]
  encOut := fun r => lpCells r.1 ++ deltaPort2 r.2
  encArgs := fun _ _ o => lpArgs o

theorem lp_entry : panEntryParams lpCode "lp" 0 = some (List.range 3, lpBody) := by
  simp [panEntryParams, panEntryProgParams, compileToCrep, compileFunction, lpCode, lc, ll, lseg,
    lsl, tK, tV, ticks3, seqs, lookup, makeVarMap, withShape, genList, Pan.sizeOfShape, compile,
    compileExp, cexpHeads, nestedDecs, nestedSeq, stores, loadShape, Stmt.ofCrep, FExp.ofCrep,
    lpBody]

/-- Unfold the compiled `lp` on a symbolic state. -/
macro "lp_exec" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (bushel_exec [lpSrc, lpBody, lpBase, lpStep, lpArgs, lpCells, deltaPort2, upd, $ls,*]
             bushel_clock))

theorem lp_cost : regionCost (entryRegion lpSrc.L lpBody) ≤ 2 ^ 24 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem lp_refines_buy (c : AuthCtx) (p : LpParams) (base quote : BitVec 64)
    (price r q : Fin 2 → BitVec 64) (seg : Fin 2) (qty t0 t1 clock : Word) (hc : 4 ≤ clock.toNat) :
    execEntry lpSrc.L lpBody
        (lpSrc.inSt c p ⟨base, quote, price, r, q⟩ (.buy seg qty) [t0, t1] clock) =
      lpSrc.outSt c p ⟨base, quote, price, r, q⟩ (.buy seg qty) [t0, t1] clock := by
  obtain ⟨seg, hs⟩ := seg
  match seg, hs with
  | 0, _ =>
    by_cases h1 : qty.toNat ≤ (r 0).toNat
    · lp_exec [h1]
    · lp_exec [h1]
  | 1, _ =>
    by_cases h1 : qty.toNat ≤ (r 1).toNat
    · lp_exec [h1]
    · lp_exec [h1]
  | n + 2, h => exact absurd h (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem lp_refines_sell (c : AuthCtx) (p : LpParams) (base quote : BitVec 64)
    (price r q : Fin 2 → BitVec 64) (seg : Fin 2) (qty t0 t1 clock : Word) (hc : 4 ≤ clock.toNat) :
    execEntry lpSrc.L lpBody
        (lpSrc.inSt c p ⟨base, quote, price, r, q⟩ (.sell seg qty) [t0, t1] clock) =
      lpSrc.outSt c p ⟨base, quote, price, r, q⟩ (.sell seg qty) [t0, t1] clock := by
  obtain ⟨seg, hs⟩ := seg
  match seg, hs with
  | 0, _ =>
    by_cases h1 : qty.toNat < 4294967296
    · by_cases h2 : (qty * price 0).toNat ≤ (q 0).toNat
      · lp_exec [h1, h2]
      · lp_exec [h1, h2]
    · lp_exec [h1]
  | 1, _ =>
    by_cases h1 : qty.toNat < 4294967296
    · by_cases h2 : (qty * price 1).toNat ≤ (q 1).toNat
      · lp_exec [h1, h2]
      · lp_exec [h1, h2]
    · lp_exec [h1]
  | n + 2, h => exact absurd h (by omega)

theorem lpCert : OpCert lpSrc lpBody where
  entry := lp_entry
  bound := by decide
  wf := by simp [lpBody, lpSrc, Stmt.WF, expWF]
  cost := lp_cost
  nvars := rfl
  memLen := fun _ => rfl
  outLen := fun r => by
    obtain ⟨s, ds⟩ := r
    match ds with
    | [] => rfl
    | [_] => rfl
    | [_, _] => rfl
    | _ :: _ :: _ :: _ => rfl
  argsLen := fun _ _ o => by cases o <;> rfl
  refines := by
    intro c p s o tmp clock htmp hfuel
    obtain ⟨base, quote, price, r, q⟩ := s
    match tmp, htmp with
    | [t0, t1], _ =>
      cases o with
      | buy seg qty => exact lp_refines_buy c p base quote price r q seg qty t0 t1 clock hfuel
      | sell seg qty => exact lp_refines_sell c p base quote price r q seg qty t0 t1 clock hfuel

/-! ## 4. Laws of the bushels

The idempotence and commutation of `revoke` are word equations. They are stated as `EqLaw`s and
their validity is derived from the bushel's own lemmas, so each holds in every model that reads
the word signature as `BitVec 64` (`revokeIdemLaw_holds`, `revokeCommLaw_holds`). They are facts
about `word_or` and not theorems of HOL under no assumption: an OpenTheory article can only
assume them, and the strict importer refuses such an article (`#guard`). The laws of the bushels
that need no assumption are derived by primitive rules in `PanZk.Bushel.HolDerivExport`. -/

open PanZk.Bushel.HolExport in
/-- `(x0 ||| x1) ||| x1 = x0 ||| x1`: revoking the same mask twice. -/
def revokeIdemLaw : HolExport.EqLaw :=
  .word (.or (.or (.var 0) (.var 1)) (.var 1)) (.or (.var 0) (.var 1))

/-- The law is the idempotence of `revoke`, read at one limb. -/
theorem revokeIdemLaw_valid : revokeIdemLaw.Valid := by
  intro env
  have h := congrFun (revJoin_idem (fun _ => env 0) 0 (env 1)) 0
  show (env 0 ||| env 1) ||| env 1 = env 0 ||| env 1
  simpa [revJoin] using h

open PanZk.Bushel.HolExport in
/-- `(x0 ||| x1) ||| x2 = (x0 ||| x2) ||| x1`: two revocations in either order. -/
def revokeCommLaw : HolExport.EqLaw :=
  .word (.or (.or (.var 0) (.var 1)) (.var 2)) (.or (.or (.var 0) (.var 2)) (.var 1))

/-- The law is the commutation of two `revoke`s on one limb. -/
theorem revokeCommLaw_valid : revokeCommLaw.Valid := by
  intro env
  have h := congrFun (revJoin_comm (fun _ => env 0) 0 0 (env 2) (env 1)) 0
  show (env 0 ||| env 1) ||| env 2 = (env 0 ||| env 2) ||| env 1
  simpa [revJoin] using h

#guard HolExport.strictRefuses revokeIdemLaw
#guard HolExport.strictRefuses revokeCommLaw

/-- Idempotence of `revoke` is true in every model that reads the word signature as
`BitVec 64`, by its Lean proof; no article and no assumption is involved. -/
theorem revokeIdemLaw_holds (M : PanZk.HolMeta.Model) (R : HolExport.Word64Rep M) :
    PanZk.HolMeta.Holds M (HolExport.lawTm revokeIdemLaw).tm :=
  (HolExport.holds_lawTm_iff R revokeIdemLaw).mpr (revokeIdemLaw_valid R.env)

/-- Commutation of two `revoke`s, likewise. -/
theorem revokeCommLaw_holds (M : PanZk.HolMeta.Model) (R : HolExport.Word64Rep M) :
    PanZk.HolMeta.Holds M (HolExport.lawTm revokeCommLaw).tm :=
  (HolExport.holds_lawTm_iff R revokeCommLaw).mpr (revokeCommLaw_valid R.env)

/-! ## 5. A two-leg trade as a joint

A public buy from the position and a private trader leg with the opposite deltas. The position
has no bonded cohort, so both legs need an anchor (`demo_trade_anchored`). -/

def zeroDigest : Digest50 := Dsig.Digest50.zero

/-- Base asset `7`, quote asset `9`; segment prices `5` and `8`, reserves `10` and `4`. -/
def demoLp : LpParams where
  base := 7#64
  quote := 9#64
  price := fun i => if i = 0 then 5#64 else 8#64
  reserve := fun i => if i = 0 then 10#64 else 4#64
  price_pos := by decide
  price_lt := by decide
  notional_lt := by decide

/-- The trader of the demonstration, calling on its own authority. -/
def demoTrader : AuthCtx := AuthCtx.self 1#64 ⟨8#64, 0#400⟩ 0#64

/-- The position sells `3` base from segment `0` for `15` quote. -/
def demoLpLeg : Leg :=
  { owner := 0, vk := zeroDigest,
    body := .pub ⟨PiecewiseLpBushel, demoTrader, demoLp, PiecewiseLpBushel.init demoLp,
      .buy 0 3#64⟩ }

/-- The trader's private leg: `+3` base, `-15` quote. Its state is not in the joint. -/
def demoTraderLeg (quotePaid : BitVec 64) : Leg :=
  { owner := 1, vk := zeroDigest,
    body := .priv ⟨zeroDigest, zeroDigest, [⟨7#64, 3#64⟩, ⟨9#64, 0#64 - quotePaid⟩]⟩ }

/-- The exact trade commits, and conserves both assets across the two owners. -/
theorem demo_trade_commits : MixedJoint.Commits [demoLpLeg, demoTraderLeg 15#64] :=
  (MixedJoint.commitsB_iff _).mp (by decide)

/-- Both legs of the trade are ordered against a stranger. -/
theorem demo_trade_anchored :
    MixedJoint.anchorTouches [demoLpLeg, demoTraderLeg 15#64] = 2 := by decide

theorem demo_trade_conserves (h : Holdings) (a : AssetId) :
    ∃ es, MixedJoint.entries? [demoLpLeg, demoTraderLeg 15#64] = some es ∧
      total (settle h es) a 2 = total h a 2 :=
  MixedJoint.commit_conserves _ 2 (by decide) demo_trade_commits h a

end PanZk.Bushel.Examples
