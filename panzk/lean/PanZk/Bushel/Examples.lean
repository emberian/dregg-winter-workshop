import PanZk.Bushel.Translate
import PanZk.Bushel.HolExport

/-! # `PanZk.Bushel.Examples` — three bushels, specified, classified and compiled

* `RevocationSetBushel` (`@confluent`): a grow-only set of 256 revoked capabilities, kept as four
  64-bit limbs; `revoke` joins a mask into one limb. It is proved `IConfluent`, so replicas that
  saw the same revocations agree without any ordering, and it is compiled to a `WPRG` circuit.
* `TabEscrowBushel` (`@ordered`): an escrow a payee draws a rolling tab from. The payer can
  reclaim the remainder only once the era has reached `expiry + grace`.
* `PiecewiseLpBushel` (`@ordered`): a liquidity position that is a fan of constant-price
  segments, with exact integer accounting per segment.

Each is defined with the `bushel` syntax, has its invariant proofs, and has an `OpCert` for its
compiled panLang entry function, so every theorem of `PanZk.Bushel.Translate` applies to it. -/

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

bushel RevocationSetBushel where
  State := RevState
  Params := Unit
  Op := RevOp
  init := fun _ _ => 0#64
  step := fun _ s o => some (revJoin s o.limb o.mask, [])
  modality := fun _ => .confluent
  Inv := fun _ _ => True
  inv_init := fun _ => trivial
  inv_step := fun _ _ _ _ _ _ _ => trivial

theorem rev_next (o : RevOp) (s : RevState) :
    RevocationSetBushel.next () o s = revJoin s o.limb o.mask := rfl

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

/-- **Every revocation is coordination-free.** -/
theorem revocation_iconfluent : IConfluent RevocationSetBushel () (fun _ => True) where
  enabled := fun _ _ _ => ⟨_, rfl⟩
  comm := fun s a b _ _ => by
    rw [rev_next, rev_next, rev_next, rev_next]
    exact revJoin_comm s a.limb b.limb a.mask b.mask
  idem := fun s a _ => by
    rw [rev_next, rev_next]
    exact revJoin_idem s a.limb a.mask

/-- Replicas that saw the same set of revocations hold the same revocation set, in whatever
order and however often each was delivered. -/
theorem revocation_converges (s : RevState) (l₁ l₂ : List RevOp)
    (hset : ∀ o, o ∈ l₁ ↔ o ∈ l₂) :
    RevocationSetBushel.fold () s l₁ = RevocationSetBushel.fold () s l₂ :=
  revocation_iconfluent.converge l₁ l₂ s (fun _ _ => trivial) (fun _ _ => trivial) hset

/-- No revocation touches the global checkpoint. -/
theorem revocation_zero_spine (os : List RevOp) : RevocationSetBushel.spineTouches os = 0 :=
  RevocationSetBushel.spineTouches_confluent os fun _ _ => rfl

/-- The set only grows: a revoked bit stays revoked. -/
theorem revocation_grow_only (s : RevState) (o : RevOp) (i : Fin 4) (k : Nat)
    (h : (s i).getLsbD k = true) : (RevocationSetBushel.next () o s i).getLsbD k = true := by
  rw [rev_next]
  unfold revJoin
  split
  · simp [h]
  · exact h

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
  encArgs := fun _ o => [BitVec.ofNat 64 o.limb.val, o.mask]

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
  argsLen := fun _ _ => rfl
  refines := by
    intro p s o tmp clock htmp hfuel
    obtain ⟨⟨limb, hl⟩, mask⟩ := o
    have hc : 4 ≤ clock.toNat := hfuel
    match tmp, htmp with
    | [t0, t1], _ =>
      match limb, hl with
      | 0, _ => bushel_exec [revSrc, revBody, revBase, revJoin]; bushel_clock
      | 1, _ => bushel_exec [revSrc, revBody, revBase, revJoin]; bushel_clock
      | 2, _ => bushel_exec [revSrc, revBody, revBase, revJoin]; bushel_clock
      | 3, _ =>
        bushel_exec [revSrc, revBody, revBase, revJoin, show ((3 : Fin 4) : Nat) = 3 from rfl]
        bushel_clock
      | n + 4, h => exact absurd h (by omega)

/-- The emitted `WPRG` bytes decode to the compiled circuit. -/
theorem rev_fits : (opCircuit revSrc revBody).FitsU32 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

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

/-- The asset, the escrowed budget, the grace window in eras, and the first lease expiry. The
budget is below `2^63`, so every payout is a faithful signed 64-bit delta. -/
structure TabParams where
  asset : BitVec 64
  budget : BitVec 64
  grace : BitVec 64
  expiry : BitVec 64
  budget_lt : budget.toNat < 2 ^ 63

structure TabState where
  asset : BitVec 64
  budget : BitVec 64
  grace : BitVec 64
  expiry : BitVec 64
  settled : BitVec 64
  closed : BitVec 64

/-- `settle` pays the payee out of the tab; `roll` extends the lease; `expire`, at era `now`,
returns the remainder to the payer. The era of an ordered operation is the one its checkpoint
attests. -/
inductive TabOp where
  | settle (amount : BitVec 64)
  | roll (newExpiry : BitVec 64)
  | expire (now : BitVec 64)

def tabStep (s : TabState) : TabOp → Option (TabState × DeltaVec)
  | .settle amount =>
    if s.closed = 0#64 ∧ amount.toNat ≤ (s.budget - s.settled).toNat then
      some ({ s with settled := s.settled + amount }, [⟨s.asset, 0#64 - amount⟩])
    else none
  | .roll e =>
    if s.closed = 0#64 ∧ s.expiry.toNat ≤ e.toNat then some ({ s with expiry := e }, [])
    else none
  | .expire now =>
    if s.closed = 0#64 ∧ s.expiry.toNat ≤ now.toNat ∧ s.grace.toNat ≤ (now - s.expiry).toNat then
      some ({ s with closed := 1#64 }, [⟨s.asset, 0#64 - (s.budget - s.settled)⟩])
    else none

/-- The fixed fields are the parameters, the lease expiry never moves earlier than the one the
parties agreed, and the amount settled never exceeds the budget. -/
def TabInv (p : TabParams) (s : TabState) : Prop :=
  s.asset = p.asset ∧ s.budget = p.budget ∧ s.grace = p.grace ∧
    p.expiry.toNat ≤ s.expiry.toNat ∧ s.settled.toNat ≤ s.budget.toNat

theorem tabInv_init (p : TabParams) :
    TabInv p ⟨p.asset, p.budget, p.grace, p.expiry, 0#64, 0#64⟩ :=
  ⟨rfl, rfl, rfl, Nat.le_refl _, by simp⟩

theorem tabInv_step (p : TabParams) (s : TabState) (o : TabOp) (s' : TabState) (ds : DeltaVec)
    (hi : TabInv p s) (h : tabStep s o = some (s', ds)) : TabInv p s' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hi
  cases o with
  | settle amount =>
    simp only [tabStep] at h
    split at h
    · rename_i hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      refine ⟨h1, h2, h3, h4, ?_⟩
      have hg2 := hg.2
      show (s.settled + amount).toNat ≤ s.budget.toNat
      bv_omega
    · cases h
  | roll e =>
    simp only [tabStep] at h
    split at h
    · rename_i hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact ⟨h1, h2, h3, Nat.le_trans h4 hg.2, h5⟩
    · cases h
  | expire now =>
    simp only [tabStep] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact ⟨h1, h2, h3, h4, h5⟩
    · cases h

bushel TabEscrowBushel where
  State := TabState
  Params := TabParams
  Op := TabOp
  init := fun p => ⟨p.asset, p.budget, p.grace, p.expiry, 0#64, 0#64⟩
  step := fun _ s o => tabStep s o
  modality := fun _ => .ordered
  Inv := TabInv
  inv_init := tabInv_init
  inv_step := tabInv_step

/-- **`settled ≤ budget`** in every reachable state. -/
theorem tab_settled_le_budget (p : TabParams) (os : List TabOp) (s' : TabState) (ds : DeltaVec)
    (h : TabEscrowBushel.run p (TabEscrowBushel.init p) os = some (s', ds)) :
    s'.settled.toNat ≤ p.budget.toNat := by
  obtain ⟨_, h2, _, _, h5⟩ := TabEscrowBushel.inv_reachable p os s' ds h
  rw [← h2]
  exact h5

/-- **No early expiry.** The payer's reclaim is accepted only at an era that has reached the
agreed expiry plus the grace window, however the lease was rolled in between. -/
theorem tab_no_early_expiry (p : TabParams) (s : TabState) (now : BitVec 64)
    (r : TabState × DeltaVec) (hi : TabInv p s) (h : tabStep s (.expire now) = some r) :
    p.expiry.toNat + p.grace.toNat ≤ now.toNat := by
  simp only [tabStep] at h
  split at h
  · rename_i hg
    obtain ⟨_, _, h3, h4, _⟩ := hi
    obtain ⟨_, hge, hgr⟩ := hg
    rw [← h3]
    have e : (now - s.expiry).toNat = now.toNat - s.expiry.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)
    omega
  · cases h

/-- Before the grace window has passed, the reclaim is rejected in every reachable state. -/
theorem tab_expire_rejected_early (p : TabParams) (os : List TabOp) (s : TabState)
    (ds : DeltaVec) (hrun : TabEscrowBushel.run p (TabEscrowBushel.init p) os = some (s, ds))
    (now : BitVec 64) (hearly : now.toNat < p.expiry.toNat + p.grace.toNat) :
    TabEscrowBushel.step p s (.expire now) = none := by
  cases h : TabEscrowBushel.step p s (.expire now) with
  | none => rfl
  | some r =>
    have := tab_no_early_expiry p s now r (TabEscrowBushel.inv_reachable p os s ds hrun) h
    omega

/-- While the tab is open, the payee can settle any amount within the unsettled budget. -/
theorem tab_payee_can_settle (s : TabState) (amount : BitVec 64) (hc : s.closed = 0#64)
    (ha : amount.toNat ≤ (s.budget - s.settled).toNat) :
    ∃ r, tabStep s (.settle amount) = some r := by
  refine ⟨({ s with settled := s.settled + amount }, [⟨s.asset, 0#64 - amount⟩]), ?_⟩
  simp only [tabStep, hc, ha, and_self, ↓reduceIte]

/-- A settlement moves exactly `amount` out of the escrow, as a signed integer. -/
theorem tab_settle_pays_exactly (p : TabParams) (s s' : TabState) (amount : BitVec 64)
    (ds : DeltaVec) (hi : TabInv p s) (h : tabStep s (.settle amount) = some (s', ds)) :
    DeltaVec.net ds p.asset = -(amount.toNat : Int) := by
  obtain ⟨h1, h2, _, _, h5⟩ := hi
  simp only [tabStep] at h
  split at h
  · rename_i hg
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    have hlt : amount.toNat < 2 ^ 63 := by
      have hb := p.budget_lt
      have hg2 := hg.2
      rw [h2] at hg2 h5
      bv_omega
    simp [DeltaVec.net, h1, toInt_neg_small amount hlt]
  · cases h

/-! ### Compiled `tab` -/

def tabBase : Word := 8192#64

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

def tc (i : Nat) : Pan.Exp := tK (8192 + 8 * i)
def tl (i : Nat) : Pan.Exp := .Load .One (tc i)

/-- `tab(tag, x)` over the cells `asset budget grace expiry settled closed dAsset dDelta`:
tag `0` settles `x`, tag `1` rolls the expiry to `x`, tag `2` expires at era `x`. -/
def tabCode : List (Name × Pan.Function) :=
  [("tab", ⟨[⟨"tag", .One⟩, ⟨"x", .One⟩],
    ticks3 (.Seq
      (.If (.Cmp .Equal (tl 5) (tK 0))
        (.Seq
          (.If (.Cmp .Equal (tV "tag") (tK 0))
            (.If (.Cmp .NotLower (.Op .Sub [tl 1, tl 4]) (tV "x"))
              (seqs [.Store (tc 4) (.Op .Add [tl 4, tV "x"]),
                     .Store (tc 6) (tl 0),
                     .Store (tc 7) (.Op .Sub [tK 0, tV "x"]),
                     .Return (tK 1)])
              .Skip)
            .Skip)
          (.Seq
            (.If (.Cmp .Equal (tV "tag") (tK 1))
              (.If (.Cmp .NotLower (tV "x") (tl 3))
                (seqs [.Store (tc 3) (tV "x"), .Return (tK 1)])
                .Skip)
              .Skip)
            (.If (.Cmp .Equal (tV "tag") (tK 2))
              (.If (.Cmp .NotLower (tV "x") (tl 3))
                (.If (.Cmp .NotLower (.Op .Sub [tV "x", tl 3]) (tl 2))
                  (seqs [.Store (tc 6) (tl 0),
                         .Store (tc 7) (.Op .Sub [tK 0, .Op .Sub [tl 1, tl 4]]),
                         .Store (tc 5) (tK 1),
                         .Return (tK 1)])
                  .Skip)
                .Skip)
              .Skip)))
        .Skip)
      (.Return (tK 0)))⟩)]

def tabBody : Stmt :=
    (.seq .tick
      (.seq .tick
      (.seq .tick
      (.seq (.ite (.cmp .Equal (.load (.const 8232#64)) (.const 0#64))
      (.seq (.ite (.cmp .Equal (.var 0) (.const 0#64))
        (.ite (.cmp .NotLower (.op .Sub (.load (.const 8200#64)) (.load (.const 8224#64))) (.var 1))
          (.seq (.dec 2 (.const 8224#64)
            (.dec 3 (.op .Add (.load (.const 8224#64)) (.var 1))
              (.seq (.store (.var 2) (.var 3))
                .skip)))
            (.seq (.dec 2 (.const 8240#64)
            (.dec 3 (.load (.const 8192#64))
              (.seq (.store (.var 2) (.var 3))
                .skip)))
            (.seq (.dec 2 (.const 8248#64)
            (.dec 3 (.op .Sub (.const 0#64) (.var 1))
              (.seq (.store (.var 2) (.var 3))
                .skip)))
            (.ret (.const 1#64)))))
          .skip)
        .skip)
        (.seq (.ite (.cmp .Equal (.var 0) (.const 1#64))
        (.ite (.cmp .NotLower (.var 1) (.load (.const 8216#64)))
          (.seq (.dec 2 (.const 8216#64)
            (.dec 3 (.var 1)
              (.seq (.store (.var 2) (.var 3))
                .skip)))
            (.ret (.const 1#64)))
          .skip)
        .skip)
        (.ite (.cmp .Equal (.var 0) (.const 2#64))
        (.ite (.cmp .NotLower (.var 1) (.load (.const 8216#64)))
          (.ite (.cmp .NotLower (.op .Sub (.var 1) (.load (.const 8216#64))) (.load (.const 8208#64)))
            (.seq (.dec 2 (.const 8240#64)
              (.dec 3 (.load (.const 8192#64))
                (.seq (.store (.var 2) (.var 3))
                  .skip)))
              (.seq (.dec 2 (.const 8248#64)
              (.dec 3 (.op .Sub (.const 0#64) (.op .Sub (.load (.const 8200#64)) (.load (.const 8224#64))))
                (.seq (.store (.var 2) (.var 3))
                  .skip)))
              (.seq (.dec 2 (.const 8232#64)
              (.dec 3 (.const 1#64)
                (.seq (.store (.var 2) (.var 3))
                  .skip)))
              (.ret (.const 1#64)))))
            .skip)
          .skip)
        .skip)))
      .skip)
      (.ret (.const 0#64))))))

def tabArgs : TabOp → List Word
  | .settle amount => [0#64, amount]
  | .roll e => [1#64, e]
  | .expire now => [2#64, now]

def tabCells (s : TabState) : List Word :=
  [s.asset, s.budget, s.grace, s.expiry, s.settled, s.closed]

def tabSrc : OpSource TabEscrowBushel where
  code := tabCode
  start := "tab"
  bound := 0
  L := ⟨4, 8, tabBase⟩
  bucket := .small
  nargs := 2
  ntmp := 2
  encMem := fun s => tabCells s ++ [0#64, 0#64]
  encOut := fun r => tabCells r.1 ++ deltaPort r.2
  encArgs := fun _ o => tabArgs o

theorem tab_entry : panEntryParams tabCode "tab" 0 = some (List.range 2, tabBody) := by
  simp [panEntryParams, panEntryProgParams, compileToCrep, compileFunction, tabCode, tc, tl, tK,
    tV, ticks3, seqs, lookup, makeVarMap, withShape, genList, Pan.sizeOfShape, compile, compileExp,
    cexpHeads, nestedDecs, nestedSeq, stores, loadShape, Stmt.ofCrep, FExp.ofCrep, tabBody]

/-- Unfold the compiled `tab` on a symbolic state. -/
macro "tab_exec" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (bushel_exec [tabSrc, tabBody, tabBase, tabStep, tabArgs, tabCells, deltaPort, $ls,*]
             bushel_clock))

theorem tabCert : OpCert tabSrc tabBody where
  entry := tab_entry
  bound := by decide
  wf := by simp [tabBody, tabSrc, Stmt.WF, expWF]
  cost := by decide +kernel
  nvars := rfl
  memLen := fun _ => rfl
  outLen := fun r => by
    obtain ⟨s, ds⟩ := r
    match ds with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => rfl
  argsLen := fun _ o => by cases o <;> rfl
  refines := by
    intro p s o tmp clock htmp hfuel
    have hc : 4 ≤ clock.toNat := hfuel
    obtain ⟨asset, budget, grace, expiry, settled, closed⟩ := s
    match tmp, htmp with
    | [t0, t1], _ =>
      by_cases h1 : closed = 0#64
      · cases o with
        | settle amount =>
          by_cases h2 : amount.toNat ≤ (budget - settled).toNat
          · tab_exec [h1, h2]
          · tab_exec [h1, h2]
        | roll e =>
          by_cases h2 : expiry.toNat ≤ e.toNat
          · tab_exec [h1, h2]
          · tab_exec [h1, h2]
        | expire now =>
          by_cases h2 : expiry.toNat ≤ now.toNat
          · by_cases h3 : grace.toNat ≤ (now - expiry).toNat
            · tab_exec [h1, h2, h3]
            · tab_exec [h1, h2, h3]
          · tab_exec [h1, h2]
      · cases o <;> tab_exec [h1]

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
  init := fun p => ⟨p.base, p.quote, p.price, p.reserve, fun _ => 0#64⟩
  step := fun _ s o => lpStep s o
  modality := fun _ => .ordered
  Inv := LpInv
  inv_init := lpInv_init
  inv_step := lpInv_step

/-- Every reachable state of the position keeps each segment's notional exactly. -/
theorem lp_notional_exact (p : LpParams) (os : List LpOp) (s' : LpState) (ds : DeltaVec)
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
  encArgs := fun _ o => lpArgs o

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
theorem lp_refines_buy (p : LpParams) (base quote : BitVec 64) (price r q : Fin 2 → BitVec 64)
    (seg : Fin 2) (qty t0 t1 clock : Word) (hc : 4 ≤ clock.toNat) :
    execEntry lpSrc.L lpBody (lpSrc.inSt p ⟨base, quote, price, r, q⟩ (.buy seg qty) [t0, t1] clock) =
      lpSrc.outSt p ⟨base, quote, price, r, q⟩ (.buy seg qty) [t0, t1] clock := by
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
theorem lp_refines_sell (p : LpParams) (base quote : BitVec 64) (price r q : Fin 2 → BitVec 64)
    (seg : Fin 2) (qty t0 t1 clock : Word) (hc : 4 ≤ clock.toNat) :
    execEntry lpSrc.L lpBody (lpSrc.inSt p ⟨base, quote, price, r, q⟩ (.sell seg qty) [t0, t1] clock) =
      lpSrc.outSt p ⟨base, quote, price, r, q⟩ (.sell seg qty) [t0, t1] clock := by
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
  argsLen := fun _ o => by cases o <;> rfl
  refines := by
    intro p s o tmp clock htmp hfuel
    obtain ⟨base, quote, price, r, q⟩ := s
    match tmp, htmp with
    | [t0, t1], _ =>
      cases o with
      | buy seg qty => exact lp_refines_buy p base quote price r q seg qty t0 t1 clock hfuel
      | sell seg qty => exact lp_refines_sell p base quote price r q seg qty t0 t1 clock hfuel

/-! ## 4. Laws of the bushels, exported to OpenTheory

The idempotence and commutation of `revoke` are word equations. They are stated as `EqLaw`s,
their validity is derived from the bushel's own lemmas, and `emitEqArticle` turns each into an
OpenTheory article that the in-tree kernel accepts (`#guard`). `emitEqArticle_checks_sound` then
says the exported theorem holds in every model reading the word signature as `BitVec 64`. -/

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

#guard HolExport.acceptsExactly revokeIdemLaw
#guard HolExport.acceptsExactly revokeCommLaw

/-- The exported idempotence theorem of `revoke` is true in every model that reads the word
signature as `BitVec 64`, by the OpenTheory kernel's soundness theorem. -/
theorem revokeIdemLaw_export_sound {r : PanZk.OpenTheory.Report}
    (hCheck : PanZk.OpenTheory.checkText (HolExport.emitEqArticle revokeIdemLaw) = .ok r)
    {th : PanZk.OpenTheory.Thm} (hth : th ∈ r.exports)
    (hExact : HolExport.exportsLaw revokeIdemLaw th = true)
    (M : PanZk.HolMeta.Model) (R : HolExport.Word64Rep M) :
    PanZk.HolMeta.Holds M (HolExport.lawTm revokeIdemLaw).tm :=
  (HolExport.emitEqArticle_checks_holds revokeIdemLaw revokeIdemLaw_valid hCheck hth hExact M R).1

/-! ## 5. A two-leg trade as a joint

A public buy from the position and a private trader leg with the opposite deltas. -/

def zeroDigest : Digest50 := ⟨List.replicate 50 0, rfl⟩

/-- Base asset `7`, quote asset `9`; segment prices `5` and `8`, reserves `10` and `4`. -/
def demoLp : LpParams where
  base := 7#64
  quote := 9#64
  price := fun i => if i = 0 then 5#64 else 8#64
  reserve := fun i => if i = 0 then 10#64 else 4#64
  price_pos := by decide
  price_lt := by decide
  notional_lt := by decide

/-- The position sells `3` base from segment `0` for `15` quote. -/
def demoLpLeg : Leg :=
  { owner := 0, vk := zeroDigest, stranger := true,
    body := .pub ⟨PiecewiseLpBushel, demoLp, PiecewiseLpBushel.init demoLp, .buy 0 3#64⟩ }

/-- The trader's private leg: `+3` base, `-15` quote. Its state is not in the joint. -/
def demoTraderLeg (quotePaid : BitVec 64) : Leg :=
  { owner := 1, vk := zeroDigest, stranger := true,
    body := .priv ⟨zeroDigest, zeroDigest, [⟨7#64, 3#64⟩, ⟨9#64, 0#64 - quotePaid⟩]⟩ }

/-- The exact trade commits, and conserves both assets across the two owners. -/
theorem demo_trade_commits : MixedJoint.Commits [demoLpLeg, demoTraderLeg 15#64] :=
  (MixedJoint.commitsB_iff _).mp (by decide)

theorem demo_trade_conserves (h : Holdings) (a : AssetId) :
    ∃ es, MixedJoint.entries? [demoLpLeg, demoTraderLeg 15#64] = some es ∧
      total (settle h es) a 2 = total h a 2 :=
  MixedJoint.commit_conserves _ 2 (by decide) demo_trade_commits h a

end PanZk.Bushel.Examples
