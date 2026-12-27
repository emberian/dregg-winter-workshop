import PanZk.ZkLean.KernelLow
import PanZk.ZkLean.NatOpSound
import PanZk.ZkLean.ZkLeanStructuralSound
import PanZk.ZkLean.ZkLeanDefeqSound
import PanZk.ZkLean.ZkLeanHashOf

/-!
# `PanZk.ZkLean.ZkLeanKernelRefine`: the rule rows of `zkLeanSemBook` are rules of the typing judgment

What the book's records mean over decoded tables, and the theorems that the rule regions preserve it.

* `FactRecDenotes T G E S r`: what the fact record `r` asserts, by its class: a typed equation
  `LowEq`, a typing `LowTyped`, a context, a membership, an operation on expressions, a walk over an
  iota redex, an iota schema, a definition, a constant's typing.
* `ExprEntryDenotes`, `LvlEntryDenotes`: what an entry of the expression and level tables says of the
  expression or level at its index.
* `CalleesOk`: what a row assumes of the calls it made. Its fields say that `R_12` returned entries
  that denote, that `R_13` returned facts that denote **when called with this row's rank**, that
  `R_16` accepts only equivalent universe lists, and that the literal constants named in the bundle
  are the environment's.
* `zlCheckEqStructSrc_refines_kernel` (`R_9`), `zlCheckCongSubstAppSrc_refines_kernel` (`R_10`) and
  `zlCheckBindIotaSrc_refines_kernel` (`R_11`): every run of the region that does not trap returns a
  record that denotes, on every row, given `CalleesOk`.

The row soundness lemmas take the successful evaluation, its checked log and the selector.
For `R_9` they also return the class, so the dispatcher can replace the last word by zero.
`CalleesOk` is a hypothesis of all of them. `ZkLeanFacts` discharges it over a run of the book (the
entries from the certified tables, the facts by induction on rank), and `ZkLeanWholeBook` reads the
goal's typing off an accepted root.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.NatOpSound
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-! ## 1. Words -/

theorem lo32_toNat (w : BitVec 64) : (lo32 w).toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

theorem hi32_toNat (w : BitVec 64) : (hi32 w).toNat = w.toNat / 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem lo32_lt (w : BitVec 64) : (lo32 w).toNat < 2 ^ 32 := by
  rw [lo32_toNat]; exact Nat.mod_lt _ (by decide)

theorem hi32_lt (w : BitVec 64) : (hi32 w).toNat < 2 ^ 32 := by
  have := w.isLt
  rw [hi32_toNat]; omega

theorem hi32_eq_zero {x : BitVec 64} (h : x.toNat < 2 ^ 32) : hi32 x = 0#64 := by
  apply BitVec.eq_of_toNat_eq; rw [hi32_toNat]; simpa using Nat.div_eq_of_lt h

theorem lo32_eq_self {x : BitVec 64} (h : x.toNat < 2 ^ 32) : lo32 x = x := by
  apply BitVec.eq_of_toNat_eq; rw [lo32_toNat]; exact Nat.mod_eq_of_lt h

theorem flag_toNat {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x ||| 0x100000000#64).toNat = 2 ^ 32 + x.toNat := by
  rw [BitVec.toNat_or, Nat.or_comm, show (0x100000000#64 : BitVec 64).toNat = 1 <<< 32 by decide,
    ← Nat.shiftLeft_add_eq_or_of_lt h]
  rfl

theorem hi32_flag {x : BitVec 64} (h : x.toNat < 2 ^ 32) : hi32 (x ||| 0x100000000#64) = 1#64 := by
  apply BitVec.eq_of_toNat_eq; rw [hi32_toNat, flag_toNat h]
  show _ = 1
  omega

theorem lo32_flag {x : BitVec 64} (h : x.toNat < 2 ^ 32) : lo32 (x ||| 0x100000000#64) = x := by
  apply BitVec.eq_of_toNat_eq; rw [lo32_toNat, flag_toNat h]; omega

theorem toNat_add32 {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]; omega

theorem and16_lt (w : BitVec 64) : (w &&& 0xFFFF#64).toNat < 2 ^ 16 := by
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem shr16_lt {w : BitVec 64} (h : w.toNat < 2 ^ 32) : (w >>> 16).toNat < 2 ^ 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem pack32_split {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    lo32 (lo32 x ||| (y <<< 32)) = x ∧ hi32 (lo32 x ||| (y <<< 32)) = y := by
  have e : (lo32 x ||| (y <<< 32)).toNat = y.toNat * 2 ^ 32 + x.toNat := by
    have h1 : (y <<< 32).toNat = y.toNat <<< 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [lo32_eq_self hx, BitVec.toNat_or, h1, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [lo32_toNat, e]; omega
  · rw [hi32_toNat, e]; omega

/-! ## 2. Expressions and levels -/

theorem liftLoose_zero : ∀ (e : Expr) (c : Nat), Expr.liftLoose c 0 e = e
  | .bvar i, c => by simp [Expr.liftLoose]
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c | .lam f a, c | .forallE f a, c => by simp [Expr.liftLoose, liftLoose_zero f, liftLoose_zero a]
  | .letE t v b, c => by simp [Expr.liftLoose, liftLoose_zero t, liftLoose_zero v, liftLoose_zero b]
  | .proj s i e, c => by simp [Expr.liftLoose, liftLoose_zero e]

theorem level_paramsIn_of_closed {l : Level} (h : l.params = []) (ps : List Nat) : l.paramsIn ps = true := by
  simp [Level.paramsIn, h]

theorem level_instParams_of_closed (ps : List Nat) (us : List Level) :
    ∀ l : Level, l.params = [] → l.instParams ps us = l
  | .zero, _ => rfl
  | .succ l, h => by simp [Level.instParams, level_instParams_of_closed ps us l h]
  | .max a b, h => by
      simp only [Level.params, List.append_eq_nil_iff] at h
      simp [Level.instParams, level_instParams_of_closed ps us a h.1, level_instParams_of_closed ps us b h.2]
  | .imax a b, h => by
      simp only [Level.params, List.append_eq_nil_iff] at h
      simp [Level.instParams, level_instParams_of_closed ps us a h.1, level_instParams_of_closed ps us b h.2]
  | .param n, h => by simp [Level.params] at h

theorem instLevels_of_closed (ps : List Nat) (us : List Level) :
    ∀ e : Expr, (∀ u ∈ e.levels, u.params = []) → e.instLevels ps us = e
  | .bvar _, _ | .fvar _, _ | .lit _, _ => rfl
  | .sort u, h => by simp [Expr.instLevels, level_instParams_of_closed ps us u (h u (by simp [Expr.levels]))]
  | .const c vs, h => by
      simp only [Expr.instLevels]
      congr 1
      exact (List.map_congr_left fun u hu => level_instParams_of_closed ps us u (h u hu)).trans (by simp [Expr.levels])
  | .app f a, h => by
      simp only [Expr.levels, List.mem_append] at h
      simp [Expr.instLevels, instLevels_of_closed ps us f (fun u hu => h u (.inl hu)),
        instLevels_of_closed ps us a (fun u hu => h u (.inr hu))]
  | .lam f a, h => by
      simp only [Expr.levels, List.mem_append] at h
      simp [Expr.instLevels, instLevels_of_closed ps us f (fun u hu => h u (.inl hu)),
        instLevels_of_closed ps us a (fun u hu => h u (.inr hu))]
  | .forallE f a, h => by
      simp only [Expr.levels, List.mem_append] at h
      simp [Expr.instLevels, instLevels_of_closed ps us f (fun u hu => h u (.inl hu)),
        instLevels_of_closed ps us a (fun u hu => h u (.inr hu))]
  | .letE t v b, h => by
      simp only [Expr.levels, List.mem_append] at h
      simp [Expr.instLevels, instLevels_of_closed ps us t (fun u hu => h u (.inl (.inl hu))),
        instLevels_of_closed ps us v (fun u hu => h u (.inl (.inr hu))),
        instLevels_of_closed ps us b (fun u hu => h u (.inr hu))]
  | .proj s i e, h => by simp [Expr.instLevels, instLevels_of_closed ps us e h]

theorem equivList_refl : ∀ us : List Level, Level.equivList us us = true
  | [] => rfl
  | u :: us => by simp [Level.equivList, Level.equiv_refl, equivList_refl us]

theorem abstractAt_of_hasFVar_false : ∀ (e : Expr) (x c : Nat),
    e.hasFVar = false → Expr.abstractAt x c e = e
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .fvar _, _, _, h => by simp [Expr.hasFVar] at h
  | .app f a, x, c, h => by
      simp only [Expr.hasFVar, Bool.or_eq_false_iff] at h
      simp [Expr.abstractAt, abstractAt_of_hasFVar_false f x c h.1, abstractAt_of_hasFVar_false a x c h.2]
  | .lam t b, x, c, h => by
      simp only [Expr.hasFVar, Bool.or_eq_false_iff] at h
      simp [Expr.abstractAt, abstractAt_of_hasFVar_false t x c h.1, abstractAt_of_hasFVar_false b x (c + 1) h.2]
  | .forallE t b, x, c, h => by
      simp only [Expr.hasFVar, Bool.or_eq_false_iff] at h
      simp [Expr.abstractAt, abstractAt_of_hasFVar_false t x c h.1, abstractAt_of_hasFVar_false b x (c + 1) h.2]
  | .letE t v b, x, c, h => by
      simp only [Expr.hasFVar, Bool.or_eq_false_iff] at h
      simp [Expr.abstractAt, abstractAt_of_hasFVar_false t x c h.1.1,
            abstractAt_of_hasFVar_false v x c h.1.2, abstractAt_of_hasFVar_false b x (c + 1) h.2]
  | .proj s i e, x, c, h => by
      simp only [Expr.hasFVar] at h
      simp [Expr.abstractAt, abstractAt_of_hasFVar_false e x c h]

theorem abstractAt_of_fvBound_le : ∀ (e : Expr) (x c : Nat),
    exprFvBound e ≤ x → Expr.abstractAt x c e = e
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .fvar y, x, c, h => by
      simp only [exprFvBound] at h
      have hne : y ≠ x := by omega
      simp [Expr.abstractAt, hne]
  | .app f a, x, c, h => by
      simp only [exprFvBound, Nat.max_le] at h
      simp [Expr.abstractAt, abstractAt_of_fvBound_le f x c h.1, abstractAt_of_fvBound_le a x c h.2]
  | .lam t b, x, c, h => by
      simp only [exprFvBound, Nat.max_le] at h
      simp [Expr.abstractAt, abstractAt_of_fvBound_le t x c h.1, abstractAt_of_fvBound_le b x (c + 1) h.2]
  | .forallE t b, x, c, h => by
      simp only [exprFvBound, Nat.max_le] at h
      simp [Expr.abstractAt, abstractAt_of_fvBound_le t x c h.1, abstractAt_of_fvBound_le b x (c + 1) h.2]
  | .letE t v b, x, c, h => by
      simp only [exprFvBound, Nat.max_le] at h
      simp [Expr.abstractAt, abstractAt_of_fvBound_le t x c h.1.1,
            abstractAt_of_fvBound_le v x c h.1.2, abstractAt_of_fvBound_le b x (c + 1) h.2]
  | .proj s i e, x, c, h => by
      simp only [exprFvBound] at h
      simp [Expr.abstractAt, abstractAt_of_fvBound_le e x c h]

/-- The operation of a class-4 fact: `0` instantiates `bvar cut` with `v`, `1` lifts by `k` above
`cut`, `2` abstracts `fvar k` to `bvar cut`. -/
def opFn (op k : Nat) (v : Expr) (cut : Nat) (e : Expr) : Expr :=
  if op = 0 then Expr.instAt cut v e
  else if op = 1 then Expr.liftLoose cut k e
  else Expr.abstractAt k cut e

section OpFn
variable (op k : Nat) (v : Expr) (cut : Nat)

theorem opFn_app (f a : Expr) : opFn op k v cut (.app f a) = .app (opFn op k v cut f) (opFn op k v cut a) := by
  unfold opFn; repeat' split
  all_goals rfl
theorem opFn_lam (t b : Expr) : opFn op k v cut (.lam t b) = .lam (opFn op k v cut t) (opFn op k v (cut + 1) b) := by
  unfold opFn; repeat' split
  all_goals rfl
theorem opFn_forallE (t b : Expr) :
    opFn op k v cut (.forallE t b) = .forallE (opFn op k v cut t) (opFn op k v (cut + 1) b) := by
  unfold opFn; repeat' split
  all_goals rfl
theorem opFn_letE (t w b : Expr) :
    opFn op k v cut (.letE t w b) = .letE (opFn op k v cut t) (opFn op k v cut w) (opFn op k v (cut + 1) b) := by
  unfold opFn; repeat' split
  all_goals rfl
theorem opFn_proj (s i : Nat) (e : Expr) : opFn op k v cut (.proj s i e) = .proj s i (opFn op k v cut e) := by
  unfold opFn; repeat' split
  all_goals rfl

end OpFn

/-! ## 3. What the records mean -/

section Denotes
variable (T : TCtx) (G : Nat → LCtx) (E : Nat → Expr)

/-- A context record: handle `c` is the ambient context (`n3 = 0`), or the context `g` extended by a
fresh variable `x : E a` (`n3 = 1`) or `x : E a := E b` (`n3 = 2`). -/
structure CtxDenotes (r : Hash256) : Prop where
  nil : factN3 r = 0#64 → G (factC r).toNat = G emptyCtxSentinel.toNat
  cdecl : factN3 r = 1#64 → (G (factG r).toNat).fresh (factLo r).toNat = true ∧
    G (factC r).toNat = .cdecl (factLo r).toNat (E (factA r).toNat) :: G (factG r).toNat
  ldecl : factN3 r = 2#64 → (G (factG r).toNat).fresh (factLo r).toNat = true ∧
    G (factC r).toNat = .ldecl (factLo r).toNat (E (factA r).toNat) (E (factB r).toNat) :: G (factG r).toNat

/-- An operation record: `E b` is the operation applied to `E a`, at cutoff `n3`, with the value `E c`
or the number `lo`; operation `3` is the substitution of levels in a term without level parameters. -/
structure OpDenotes (r : Hash256) : Prop where
  op : (factOp r).toNat < 3 →
    opFn (factOp r).toNat (factLo r).toNat (E (factC r).toNat) (factN3 r).toNat (E (factA r).toNat) = E (factB r).toNat
  inst : factOp r = 3#64 → ∀ ps us, (E (factA r).toNat).instLevels ps us = E (factB r).toNat

/-- A schema record: `a` is a recursor, `c` one of its constructors, `b` the rule's right side at the
recursor's universes, and the four arities are the recursor's. -/
def SchemaDenotes (r : Hash256) : Prop :=
  ∃ (rn kn : Nat) (us cus : List Level) (lps : List Nat) (ri : RecInfo) (rule : RecRule),
    E (factA r).toNat = .const rn us ∧ E (factC r).toNat = .const kn cus ∧
    T.env.recInfo? rn = some (lps, ri) ∧ List.find? (fun rr => rr.ctor == kn) ri.rules = some rule ∧
    us.length = lps.length ∧
    (schBefore r).toNat = ri.nparams + ri.nmotives + ri.nminors + ri.nindices ∧
    (schCargs r).toNat = ri.nparams + rule.nfields ∧
    (schKeep r).toNat = ri.nparams + ri.nmotives + ri.nminors ∧
    (schDrop r).toNat = ri.nparams ∧
    E (factB r).toNat = rule.rhs.instLevels lps us

/-- A walk record after `lo` arguments over the schema record `σ`: `a` is the recursor applied to the
ones before the major premise, `c` the constructor applied to the rest, `b` the right side applied
to the ones it keeps. -/
def WalkDenotes (σ r : Hash256) : Prop :=
  ∃ pre cargs : List Expr, pre.length = min (factLo r).toNat (schBefore σ).toNat ∧
    cargs.length = (factLo r).toNat - (schBefore σ).toNat ∧
    E (factA r).toNat = Expr.mkApps (E (factA σ).toNat) pre ∧
    E (factC r).toNat = Expr.mkApps (E (factC σ).toNat) cargs ∧
    E (factB r).toNat = Expr.mkApps (E (factB σ).toNat) (pre.take (schKeep σ).toNat ++ cargs.drop (schDrop σ).toNat)

/-- A definition record: `a` is a constant and `b` its value at the constant's universes. -/
def DeltaDenotes (r : Hash256) : Prop :=
  ∃ (c : Nat) (us : List Level) (lps : List Nat) (v : Expr),
    E (factA r).toNat = .const c us ∧ T.env.defnVal? c = some (lps, v) ∧ us.length = lps.length ∧
    E (factB r).toNat = v.instLevels lps us

/-- What a fact record of the book asserts, over the expression table `E`, the contexts `G` at their
handles and the schema records `S` at theirs. -/
structure FactRecDenotes (S : Nat → Hash256) (r : Hash256) : Prop where
  conv : factCls r = 0#64 → CtxWell T (G (factG r).toNat) →
    LowEq T (G (factG r).toNat) (E (factA r).toNat) (E (factB r).toNat) (E (factC r).toNat)
  typing : factCls r = 1#64 → CtxWell T (G (factG r).toNat) →
    LowTyped T (G (factG r).toNat) (E (factA r).toNat) (E (factB r).toNat)
  ctx : factCls r = 2#64 → CtxDenotes G E r
  mem : factCls r = 3#64 → ∃ d : LDecl, (G (factG r).toNat).find? (factLo r).toNat = some d ∧
    d.ty = E (factA r).toNat ∧
    (factHi r = 2#64 → d = .ldecl (factLo r).toNat (E (factA r).toNat) (E (factB r).toNat))
  op : factCls r = 4#64 → OpDenotes E r
  walk : factCls r = 5#64 → WalkDenotes E (S (factG r).toNat) r
  schema : factCls r = 6#64 → S (factG r).toNat = r ∧ SchemaDenotes T E r
  delta : factCls r = 7#64 → DeltaDenotes T E r
  constTy : factCls r = 8#64 → ∀ Γ, LowTyped T Γ (E (factA r).toNat) (E (factB r).toNat)

variable {T G E} {S : Nat → Hash256} {r : Hash256}

theorem FactRecDenotes.ofConv (h : factCls r = 0#64)
    (d : CtxWell T (G (factG r).toNat) →
      LowEq T (G (factG r).toNat) (E (factA r).toNat) (E (factB r).toNat) (E (factC r).toNat)) :
    FactRecDenotes T G E S r := by
  constructor <;> intro h' <;> first | exact d | exact absurd (h.symm.trans h') (by decide)

theorem FactRecDenotes.ofTyping (h : factCls r = 1#64)
    (d : CtxWell T (G (factG r).toNat) → LowTyped T (G (factG r).toNat) (E (factA r).toNat) (E (factB r).toNat)) :
    FactRecDenotes T G E S r := by
  constructor <;> intro h' <;> first | exact d | exact absurd (h.symm.trans h') (by decide)

theorem FactRecDenotes.ofOp (h : factCls r = 4#64) (d : OpDenotes E r) : FactRecDenotes T G E S r := by
  constructor <;> intro h' <;> first | exact d | exact absurd (h.symm.trans h') (by decide)

theorem FactRecDenotes.ofWalk (h : factCls r = 5#64) (d : WalkDenotes E (S (factG r).toNat) r) :
    FactRecDenotes T G E S r := by
  constructor <;> intro h' <;> first | exact d | exact absurd (h.symm.trans h') (by decide)

/-- An equation or a typing does not read the record's last word. -/
theorem FactRecDenotes.last_word {w0 w1 w2 w3 w3' : BitVec 64}
    (h : factCls (w0, w1, w2, w3) = 0#64 ∨ factCls (w0, w1, w2, w3) = 1#64)
    (d : FactRecDenotes T G E S (w0, w1, w2, w3)) : FactRecDenotes T G E S (w0, w1, w2, w3') := by
  rcases h with h | h
  · exact .ofConv h (d.conv h)
  · exact .ofTyping h (d.typing h)

end Denotes

/-- What the entry record at `p` says of the level or universe list at index `idx`. -/
structure LvlEntryDenotes (L : Nat → LEntry) (mem : Heap) (idx : Nat) (p : BitVec 64) : Prop where
  zero : entTag (readHash4 mem p) = 0#64 → L idx = .lvl .zero
  succ : entTag (readHash4 mem p) = 1#64 →
    ∃ u, L (entK1 (readHash4 mem p)).toNat = .lvl u ∧ L idx = .lvl (.succ u)
  max : entTag (readHash4 mem p) = 2#64 → ∃ u v, L (entK1 (readHash4 mem p)).toNat = .lvl u ∧
    L (entK2 (readHash4 mem p)).toNat = .lvl v ∧ L idx = .lvl (.max u v)
  imax : entTag (readHash4 mem p) = 3#64 → ∃ u v, L (entK1 (readHash4 mem p)).toNat = .lvl u ∧
    L (entK2 (readHash4 mem p)).toNat = .lvl v ∧ L idx = .lvl (.imax u v)
  param : entTag (readHash4 mem p) = 4#64 → L idx = .lvl (.param (entK1 (readHash4 mem p)).toNat)
  nil : entTag (readHash4 mem p) = 5#64 → L idx = .lst []
  cons : entTag (readHash4 mem p) = 6#64 → ∃ u us, L (entK1 (readHash4 mem p)).toNat = .lvl u ∧
    L (entK2 (readHash4 mem p)).toNat = .lst us ∧ L idx = .lst (u :: us)
  closed : entBit8 (readHash4 mem p) = 0#64 → ∀ u, L idx = .lvl u →
    u.params = [] ∧ ∀ σ, Level.eval σ u = (lvlVal (readHash4 mem p)).toNat

/-- What the entry record at `p` says of the expression at index `idx`: its node by tag, its
summaries, and its hash, whose blocks are all in `QExpr`. -/
structure ExprEntryDenotes (H : Sponge64) (QExpr : Block64 → Prop) (L : Nat → LEntry) (E : Nat → Expr)
    (mem : Heap) (idx : Nat) (p : BitVec 64) : Prop where
  hash : HashOf H QExpr (E idx) (readHash4 mem (p + 2#64))
  range : (E idx).bvarRange = (entRng (readHash4 mem p)).toNat
  fvBound : exprFvBound (E idx) = (entFvb (readHash4 mem p)).toNat
  noFVar : entBit8 (readHash4 mem p) = 0#64 → (E idx).hasFVar = false
  noLParam : entLp (readHash4 mem p) = 0#64 → ∀ u ∈ (E idx).levels, u.params = []
  bvar : entTag (readHash4 mem p) = 0#64 → E idx = .bvar (entD1 (readHash4 mem p)).toNat
  fvar : entTag (readHash4 mem p) = 1#64 → E idx = .fvar (entD1 (readHash4 mem p)).toNat
  sort : entTag (readHash4 mem p) = 2#64 →
    ∃ u, L (entD2 (readHash4 mem p)).toNat = .lvl u ∧ E idx = .sort u
  const : entTag (readHash4 mem p) = 3#64 →
    ∃ us, L (entD2 (readHash4 mem p)).toNat = .lst us ∧ E idx = .const (entD1 (readHash4 mem p)).toNat us
  app : entTag (readHash4 mem p) = 4#64 →
    E idx = .app (E (entK1 (readHash4 mem p)).toNat) (E (entK2 (readHash4 mem p)).toNat)
  lam : entTag (readHash4 mem p) = 5#64 →
    E idx = .lam (E (entK1 (readHash4 mem p)).toNat) (E (entK2 (readHash4 mem p)).toNat)
  forallE : entTag (readHash4 mem p) = 6#64 →
    E idx = .forallE (E (entK1 (readHash4 mem p)).toNat) (E (entK2 (readHash4 mem p)).toNat)
  letE : entTag (readHash4 mem p) = 7#64 → E idx = .letE (E (entK1 (readHash4 mem p)).toNat)
    (E (entK2 (readHash4 mem p)).toNat) (E (entK3 (readHash4 mem p)).toNat)
  lit : entTag (readHash4 mem p) = 8#64 → E idx = .lit (.natVal (entD1 (readHash4 mem p)).toNat)
  proj : entTag (readHash4 mem p) = 9#64 → E idx = .proj (entD1 (readHash4 mem p)).toNat
    (entD2 (readHash4 mem p)).toNat (E (entK1 (readHash4 mem p)).toNat)

/-- What a row assumes of the calls it made, for the bundle at `bundlePtr` and the row's own rank.
Each field is a statement about the callee that a run of the book has to establish; `facts` speaks
only of calls to `R_13` with this `rank`, so it is an induction hypothesis on rank. -/
structure CalleesOk (H : Sponge64) (QExpr : Block64 → Prop) (T : TCtx) (L : Nat → LEntry)
    (G : Nat → LCtx) (E : Nat → Expr) (S : Nat → Hash256)
    (mem : Heap) (CallOk : SRec → Prop) (bundlePtr rank : BitVec 64) : Prop where
  exprs : ∀ c : SRec, c.region = 12#64 → c.status = 0#64 → c.arg1 = bundlePtr → CallOk c →
    (c.arg0 >>> 32) = 0#64 → ExprEntryDenotes H QExpr L E mem (c.arg0 &&& 0xFFFFFFFF#64).toNat c.ret
  lvls : ∀ c : SRec, c.region = 12#64 → c.status = 0#64 → c.arg1 = bundlePtr → CallOk c →
    (c.arg0 >>> 32) = 1#64 → LvlEntryDenotes L mem (c.arg0 &&& 0xFFFFFFFF#64).toNat c.ret
  facts : ∀ c : SRec, c.region = 13#64 → c.status = 0#64 →
    c.arg1 = (bundlePtr &&& 0xFFFFFFFF#64) ||| (rank <<< 32) → CallOk c →
    FactRecDenotes T G E S (readHash4 mem c.ret)
  lvlLists : ∀ c : SRec, c.region = 16#64 → c.status = 0#64 → c.arg1 = bundlePtr → CallOk c →
    ∀ us vs, L (c.arg0 &&& 0xFFFFFFFF#64).toNat = .lst us → L (c.arg0 >>> 32).toNat = .lst vs →
      Level.equivList us vs = true
  natIds : (mem (bundlePtr + 11#64)).2 ≠ 0#64 → T.env.natIds =
    some ((mem (mem (bundlePtr + 11#64)).2).1.toNat, (mem (mem (bundlePtr + 11#64)).2).2.toNat,
      (mem ((mem (bundlePtr + 11#64)).2 + 1#64)).1.toNat)

section RowSound
variable {H : Sponge64} {QExpr : Block64 → Prop} {T : TCtx} {L : Nat → LEntry} {G : Nat → LCtx}
  {E : Nat → Expr} {S : Nat → Hash256} {mem : Heap} {CallOk : SRec → Prop} {advPtr bundlePtr : BitVec 64}

local notation "Callees" =>
  CalleesOk H QExpr T L G E S mem CallOk bundlePtr (hi32 (Prod.snd (mem advPtr)))
local notation "rd" => readHash4 mem
local notation "row" => rowFact mem advPtr
local notation "Denotes" => FactRecDenotes T G E S row

theorem CalleesOk.expr {rank x e : BitVec 64} (hc : CalleesOk H QExpr T L G E S mem CallOk bundlePtr rank)
    (o : OpenAt CallOk bundlePtr x e) (hx : x.toNat < 2 ^ 32) : ExprEntryDenotes H QExpr L E mem x.toNat e := by
  obtain ⟨f1, f2, o⟩ := o
  have h := hc.exprs _ rfl rfl rfl o (hi32_eq_zero hx)
  have hs : x &&& 0xFFFFFFFF#64 = x := lo32_eq_self hx
  dsimp only at h
  rwa [hs] at h

/-- The entry a call for the low half of a word returns. -/
theorem CalleesOk.exprLo {rank w e : BitVec 64} (hc : CalleesOk H QExpr T L G E S mem CallOk bundlePtr rank)
    (o : OpenAt CallOk bundlePtr (lo32 w) e) : ExprEntryDenotes H QExpr L E mem (lo32 w).toNat e :=
  hc.expr o (lo32_lt w)

/-- The entry a call for the high half of a word returns. -/
theorem CalleesOk.exprHi {rank w e : BitVec 64} (hc : CalleesOk H QExpr T L G E S mem CallOk bundlePtr rank)
    (o : OpenAt CallOk bundlePtr (hi32 w) e) : ExprEntryDenotes H QExpr L E mem (hi32 w).toNat e :=
  hc.expr o (hi32_lt w)

theorem CalleesOk.lvl {rank w e : BitVec 64} (hc : CalleesOk H QExpr T L G E S mem CallOk bundlePtr rank)
    (o : OpenLvlAt CallOk bundlePtr (hi32 w) e) : LvlEntryDenotes L mem (hi32 w).toNat e := by
  obtain ⟨f1, f2, o⟩ := o
  have h := hc.lvls _ rfl rfl rfl o (hi32_flag (hi32_lt w))
  have hs : (hi32 w ||| 0x100000000#64) &&& 0xFFFFFFFF#64 = hi32 w := lo32_flag (hi32_lt w)
  dsimp only at h
  rwa [hs] at h

theorem CalleesOk.prem (hc : Callees) {spec p : BitVec 64} (q : PremAt mem CallOk advPtr bundlePtr spec p) :
    FactRecDenotes T G E S (rd p) := by
  obtain ⟨f1, f2, q⟩ := q
  exact hc.facts _ rfl rfl rfl q

/-- An `instAt 0` premise. -/
theorem CalleesOk.inst (hc : Callees) {spec p : BitVec 64} (q : PremAt mem CallOk advPtr bundlePtr spec p)
    (h : IsOp (rd p) 0#64 0#64) :
    Expr.inst1 (E (factA (rd p)).toNat) (E (factC (rd p)).toNat) = E (factB (rd p)).toNat := by
  obtain ⟨h1, h2, h3⟩ := h
  have := ((hc.prem q).op h1).op (by rw [h2]; decide)
  rw [h2, h3] at this
  exact this

/-- An `abstractAt _ 0` premise. -/
theorem CalleesOk.abs (hc : Callees) {spec p : BitVec 64} (q : PremAt mem CallOk advPtr bundlePtr spec p)
    (h : IsOp (rd p) 2#64 0#64) :
    Expr.abstractAt (factLo (rd p)).toNat 0 (E (factA (rd p)).toNat) = E (factB (rd p)).toNat := by
  obtain ⟨h1, h2, h3⟩ := h
  have := ((hc.prem q).op h1).op (by rw [h2]; decide)
  rw [h2, h3] at this
  exact this

theorem CalleesOk.typesLeft (hc : Callees) {spec p : BitVec 64}
    (q : PremAt mem CallOk advPtr bundlePtr spec p) (h : TypesLeft row (rd p))
    (hctx : CtxWell T (G (factG row).toNat)) :
    LowTyped T (G (factG row).toNat) (E (factA row).toNat) (E (factC row).toNat) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [h2, h3, h4]
  rw [h2] at hctx
  exact (hc.prem q).typing h1 hctx

theorem CalleesOk.codomain (hc : Callees) {spec arg eBody res w : BitVec 64}
    (o : OpenAt CallOk bundlePtr (hi32 w) eBody)
    (h : InstCodomain mem CallOk advPtr bundlePtr spec arg (hi32 w) eBody res) :
    Expr.inst1 (E (hi32 w).toNat) (E arg.toNat) = E res.toNat := by
  obtain ⟨hf, hs, hr⟩ := h
  have sub : ∀ p, PremAt mem CallOk advPtr bundlePtr spec p → IsOp (rd p) 0#64 0#64 →
      factC (rd p) = arg → factA (rd p) = hi32 w → factB (rd p) = res →
      Expr.inst1 (E (hi32 w).toNat) (E arg.toNat) = E res.toNat := by
    intro p q i h1 h2 h3
    have := hc.inst q i
    rwa [h1, h2, h3] at this
  by_cases h0 : spec = 0#64
  · by_cases h1 : entRng (rd eBody) = 0#64
    · rw [hf h0 h1]
      refine Expr.instAt_of_range_le _ _ _ ?_
      rw [(hc.exprHi o).range, h1]; decide
    · obtain ⟨p, q, i, h1, h2, h3⟩ := hr h1; exact sub p q i h1 h2 h3
  · obtain ⟨p, q, i, h1, h2, h3⟩ := hs h0; exact sub p q i h1 h2 h3

theorem LvlEntryDenotes.equiv_zero {idx : Nat} {p : BitVec 64} (h : LvlEntryDenotes L mem idx p)
    (h0 : entBit8 (rd p) = 0#64) (hv : lvlVal (rd p) = 0#64) {u : Level} (hu : L idx = .lvl u) :
    Level.equiv u .zero = true ∧ u.params = [] := by
  obtain ⟨h1, h2⟩ := h.closed h0 u hu
  exact ⟨(Level.equiv_iff _ _).2 fun σ => by rw [h2, hv]; rfl, h1⟩

/-! ## 4. `R_11`: binders, `β`, `ζ`, proof irrelevance, literals and `ι` -/

section BindIotaRows
variable {sponge : SpongeRel} {fuelIn : BitVec 64} {rs : List Reply}
    (hok : (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr)
include hok hlog

theorem RowBeta.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 0#64) :
    Denotes := by
  obtain ⟨eL, eLam, p1, p2, p3, ePi, eBody, oL, oLam, q1, q2, q3, oPi, oBody, c0, tL, tLam, i1, a1, a2, a3,
    c2, g2, b1, tPi, dom, c3, g3, b2, b3, cod⟩ :=
    RowBeta.of_eval hok hlog hsub
  have hL := (hc.exprLo oL).app tL
  have hLam := (hc.exprLo oLam).lam tLam
  have hPi := (hc.exprHi oPi).forallE tPi
  have h1 := hc.inst q1 i1
  have hB := hc.codomain oBody cod
  rw [a1, a2, a3] at h1
  refine .ofConv c0 fun hctx => ?_
  have h2 := (hc.prem q2).typing c2 (by rw [← g2]; exact hctx)
  have h3 := (hc.prem q3).typing c3 (by rw [← g3]; exact hctx)
  rw [← g2, b1, hLam, hPi, dom] at h2
  rw [← g3, b2, b3] at h3
  rw [hL, hLam, ← h1, ← hB]
  exact .beta h2 h3

theorem RowZetaLet.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 1#64) :
    Denotes := by
  obtain ⟨eL, p1, p2, oL, q1, q2, c0, tL, i1, a1, a2, a3, ty⟩ :=
    RowZetaLet.of_eval hok hlog hsub
  have hL := (hc.exprLo oL).letE tL
  have h1 := hc.inst q1 i1
  rw [a1, a2, a3] at h1
  refine .ofConv c0 fun hctx => ?_
  have h2 := hc.typesLeft q2 ty hctx
  rw [hL] at h2
  rw [hL, ← h1]
  exact .zetaLet h2

theorem RowZetaFVar.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 2#64) :
    Denotes := by
  obtain ⟨eL, p1, oL, q1, c0, tL, c1, g1, x1, l1, b1, a1⟩ :=
    RowZetaFVar.of_eval hok hlog hsub
  have hL := (hc.exprLo oL).fvar tL
  obtain ⟨d, hd, _, hv⟩ := (hc.prem q1).mem c1
  rw [hv l1, ← g1, x1, a1, b1] at hd
  refine .ofConv c0 fun _ => ?_
  rw [hL]
  exact .zetaFVar hd

theorem RowCongBind.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 3#64) :
    Denotes := by
  obtain ⟨eL, eR, p1, p2, p3, p4, p5, eSA, eC, oL, oR, q1, q2, q3, q4, q5, oSA, oC, c0, tLR, _,
    c1, g1, a1, b1, tSA, c2, n2, g2, a2, c3, g3, i4, x4, a4, b4, i5, x5, a5, b5, hlam, hpi⟩ :=
    RowCongBind.of_eval hok hlog hsub
  obtain ⟨u, lA, hSA⟩ := (hc.exprHi oSA).sort tSA
  obtain ⟨hfr, hG⟩ := ((hc.prem q2).ctx c2).cdecl n2
  have h4 := hc.abs q4 i4
  have h5 := hc.abs q5 i5
  rw [g2] at hfr
  rw [x4, a4, b4] at h4
  rw [x5, a5, b5] at h5
  refine .ofConv c0 fun hctx => ?_
  have h1 := (hc.prem q1).conv c1 (by rw [← g1]; exact hctx)
  rw [← g1, ← a1, ← b1, hSA] at h1
  have hctx' : CtxWell T (G (factG (rd p3)).toNat) := by
    rw [g3, hG, a2, g2]; exact .cdecl hctx h1.left (.inr rfl)
  have h3 := (hc.prem q3).conv c3 hctx'
  rw [g3, hG, a2, g2] at h3
  by_cases t5 : entTag (rd eL) = 5#64
  · obtain ⟨p6, q6, tC, dC, i6, x6, a6, b6⟩ := hlam t5
    have h6 := hc.abs q6 i6
    rw [x6, a6, b6] at h6
    rw [(hc.exprLo oL).lam t5, (hc.exprHi oR).lam (tLR ▸ t5), (hc.exprHi oC).forallE tC, dC, ← h4, ← h5, ← h6]
    exact .congLam hfr h1 h3
  · have t6 : entTag (rd eL) = 6#64 := by rename_i t; exact t.resolve_left t5
    obtain ⟨eSB, lI, oSB, oI, tC, tSB, tI, k1, k2⟩ := hpi t6
    obtain ⟨v, lB, hSB⟩ := (hc.exprHi oSB).sort tSB
    obtain ⟨w, lC, hC⟩ := (hc.exprHi oC).sort tC
    obtain ⟨u', v', hu, hv, hw⟩ := (hc.lvl oI).imax tI
    rw [k1, lA] at hu
    rw [k2, lB] at hv
    rw [lC] at hw
    cases hu; cases hv; cases hw
    rw [hSB] at h3
    rw [(hc.exprLo oL).forallE t6, (hc.exprHi oR).forallE (tLR ▸ t6), hC, ← h4, ← h5]
    exact .congForall hfr h1 h3

theorem RowEtaLam.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 4#64) :
    Denotes := by
  obtain ⟨eL, eApp, p1, p2, ePi, eArg, oL, oApp, q1, q2, oPi, oArg, c0, tL, tApp, tArg, dArg,
    c1, g1, a1, cB, tPi, dom, ⟨c2, op2, n2⟩, k2, a2, b2⟩ :=
    RowEtaLam.of_eval hok hlog hsub
  have hArg := (hc.exprHi oArg).bvar tArg
  have hPi := (hc.exprHi oPi).forallE tPi
  have h2 := ((hc.prem q2).op c2).op (by rw [op2]; decide)
  rw [op2, n2, k2, a2, b2] at h2
  rw [dArg] at hArg
  refine .ofConv c0 fun hctx => ?_
  have h1 := (hc.prem q1).typing c1 (by rw [← g1]; exact hctx)
  rw [← g1, a1, hPi, dom] at h1
  rw [(hc.exprLo oL).lam tL, (hc.exprHi oApp).app tApp, hArg, cB, hPi, dom, ← h2]
  exact .etaLam h1

theorem RowProofIrrel.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 5#64) :
    Denotes := by
  obtain ⟨p1, p2, p3, eS, lS, q1, q2, q3, oS, olS, c0, c1, c2, c3, g1, g2, g3, a2, a3, b2, b3, hC, tS, hp, hv⟩ :=
    RowProofIrrel.of_eval hok hlog hsub
  obtain ⟨u, lu, hS⟩ := (hc.exprHi oS).sort tS
  obtain ⟨hz, hcl⟩ := (hc.lvl olS).equiv_zero hp hv lu
  refine .ofConv c0 fun hctx => ?_
  have h1 := (hc.prem q1).typing c1 (by rw [← g1]; exact hctx)
  have h2 := (hc.prem q2).typing c2 (by rw [← g2]; exact hctx)
  have h3 := (hc.prem q3).typing c3 (by rw [← g3]; exact hctx)
  rw [← g1, hS] at h1
  rw [← g2, a2, b2] at h2
  rw [← g3, a3, b3] at h3
  rw [hC]
  have low : LowSort u := by
    unfold LowSort
    rw [(Level.equiv_iff _ _).1 hz]; exact Nat.zero_lt_succ _
  exact .proofIrrel (h1.conv (.sortEq hz rfl (.sort low (level_paramsIn_of_closed hcl _)))) h2 h3

theorem RowNatLit.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 6#64) :
    Denotes := by
  obtain ⟨eL, p1, eR, oL, q1, oR, c0, tL, ty, hids, hzero, hsucc⟩ :=
    RowNatLit.of_eval hok hlog hsub
  have hL := (hc.exprLo oL).lit tL
  have hn := hc.natIds hids
  refine .ofConv c0 fun hctx => ?_
  have h1 := hc.typesLeft q1 ty hctx
  rw [hL] at h1 ⊢
  by_cases d0 : entD1 (rd eL) = 0#64
  · obtain ⟨lU, oU, tR, dR, tU⟩ := hzero d0
    obtain ⟨us, lus, hR⟩ := (hc.exprHi oR).const tR
    have := (hc.lvl oU).nil tU
    rw [lus] at this; cases this
    rw [d0] at h1 ⊢
    rw [hR, dR]
    exact .natLitZero hn h1
  · obtain ⟨eSc, lU, ePr, oSc, oU, oPr, tR, tSc, dSc, tU, tPr, dPr⟩ := hsucc d0
    obtain ⟨us, lus, hSc⟩ := (hc.exprLo oSc).const tSc
    have := (hc.lvl oU).nil tU
    rw [lus] at this; cases this
    have hd : (entD1 (rd eL)).toNat = (entD1 (rd ePr)).toNat + 1 := by
      have e := congrArg BitVec.toNat dPr
      have ne : (entD1 (rd eL)).toNat ≠ 0 := fun h => d0 (BitVec.eq_of_toNat_eq h)
      have := (entD1 (rd ePr)).isLt
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl] at e
      omega
    rw [hd] at h1 ⊢
    rw [(hc.exprHi oR).app tR, hSc, dSc, (hc.exprHi oPr).lit tPr]
    exact .natLitSucc hn h1

theorem RowTyLam.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 7#64) :
    Denotes := by
  obtain ⟨eL, eR, p1, p2, p3, p4, p5, eSA, oL, oR, q1, q2, q3, q4, q5, oSA, c0, tL, tR, dLR,
    c1, g1, a1, tSA, c2, n2, g2, a2, c3, g3, i4, x4, a4, b4, i5, x5, a5, b5⟩ :=
    RowTyLam.of_eval hok hlog hsub
  obtain ⟨u, _, hSA⟩ := (hc.exprHi oSA).sort tSA
  obtain ⟨hfr, hG⟩ := ((hc.prem q2).ctx c2).cdecl n2
  have h4 := hc.abs q4 i4
  have h5 := hc.abs q5 i5
  rw [g2] at hfr
  rw [x4, a4, b4] at h4
  rw [x5, a5, b5] at h5
  refine .ofTyping c0 fun hctx => ?_
  have h1 := (hc.prem q1).typing c1 (by rw [← g1]; exact hctx)
  rw [← g1, a1, hSA] at h1
  have hctx' : CtxWell T (G (factG (rd p3)).toNat) := by
    rw [g3, hG, a2, g2]; exact .cdecl hctx h1 (.inr rfl)
  have h3 := (hc.prem q3).typing c3 hctx'
  rw [g3, hG, a2, g2] at h3
  rw [(hc.exprLo oL).lam tL, (hc.exprHi oR).forallE tR, ← dLR, ← h4, ← h5]
  exact .lam hfr h1 h3

theorem RowTyPi.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 8#64) :
    Denotes := by
  obtain ⟨eL, eR, p1, p2, p3, p4, eSA, eSB, lI, oL, oR, q1, q2, q3, q4, oSA, oSB, oI, c0, tL, tR,
    c1, g1, a1, tSA, c2, n2, g2, a2, c3, g3, tSB, tI, k1, k2, i4, x4, a4, b4⟩ :=
    RowTyPi.of_eval hok hlog hsub
  obtain ⟨u, lA, hSA⟩ := (hc.exprHi oSA).sort tSA
  obtain ⟨v, lB, hSB⟩ := (hc.exprHi oSB).sort tSB
  obtain ⟨w, lC, hR⟩ := (hc.exprHi oR).sort tR
  obtain ⟨u', v', hu, hv, hw⟩ := (hc.lvl oI).imax tI
  rw [k1, lA] at hu
  rw [k2, lB] at hv
  rw [lC] at hw
  cases hu; cases hv; cases hw
  obtain ⟨hfr, hG⟩ := ((hc.prem q2).ctx c2).cdecl n2
  have h4 := hc.abs q4 i4
  rw [g2] at hfr
  rw [x4, a4, b4] at h4
  refine .ofTyping c0 fun hctx => ?_
  have h1 := (hc.prem q1).typing c1 (by rw [← g1]; exact hctx)
  rw [← g1, a1, hSA] at h1
  have hctx' : CtxWell T (G (factG (rd p3)).toNat) := by
    rw [g3, hG, a2, g2]; exact .cdecl hctx h1 (.inr rfl)
  have h3 := (hc.prem q3).typing c3 hctx'
  rw [g3, hG, a2, g2, hSB] at h3
  rw [(hc.exprLo oL).forallE tL, hR, ← h4]
  exact .forallE hfr h1 h3

theorem RowTyLet.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 9#64) :
    Denotes := by
  obtain ⟨eL, p1, p2, p3, p4, p5, p6, p7, eSA, oL, q1, q2, q3, q4, q5, q6, q7, oSA, c0, tL,
    c1, g1, a1, tSA, c2, g2, a2, b2, c3, n3, g3, a3, b3, c4, g4, i5, x5, a5, b5, i6, x6, a6,
    i7, v7, a7, b7⟩ :=
    RowTyLet.of_eval hok hlog hsub
  obtain ⟨u, _, hSA⟩ := (hc.exprHi oSA).sort tSA
  obtain ⟨hfr, hG⟩ := ((hc.prem q3).ctx c3).ldecl n3
  have h5 := hc.abs q5 i5
  have h6 := hc.abs q6 i6
  have h7 := hc.inst q7 i7
  rw [g3] at hfr
  rw [x5, a5, b5] at h5
  rw [x6, a6] at h6
  rw [v7, a7, b7, ← h6] at h7
  refine .ofTyping c0 fun hctx => ?_
  have h1 := (hc.prem q1).typing c1 (by rw [← g1]; exact hctx)
  have h2 := (hc.prem q2).typing c2 (by rw [← g2]; exact hctx)
  rw [← g1, a1, hSA] at h1
  rw [← g2, a2, b2] at h2
  have hctx' : CtxWell T (G (factG (rd p4)).toNat) := by
    rw [g4, hG, a3, b3, g3]; exact .ldecl hctx h2
  have h4 := (hc.prem q4).typing c4 hctx'
  rw [g4, hG, a3, b3, g3] at h4
  rw [(hc.exprLo oL).letE tL, ← h5, ← h7]
  exact .letE hfr h1 h2 h4

omit hok hlog in
theorem mkApps_snoc (f : Expr) (as : List Expr) (a : Expr) :
    Expr.mkApps f (as ++ [a]) = .app (Expr.mkApps f as) a := by
  rw [mkApps_append]; rfl

theorem RowIStart.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 10#64) :
    Denotes := by
  obtain ⟨p1, q1, c0, c1, g1, l0, a1, b1, c1'⟩ :=
    RowIStart.of_eval hok hlog hsub
  have hs := ((hc.prem q1).schema c1).1
  refine .ofWalk c0 ?_
  rw [g1, hs]
  refine ⟨[], [], ?_, ?_, by rw [a1]; rfl, by rw [c1']; rfl, by rw [b1]; simp [Expr.mkApps]⟩
  · rw [l0]; simp
  · rw [l0]; simp

theorem RowIStep.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 11#64) :
    Denotes := by
  obtain ⟨p1, p2, eL, eR, q1, q2, oL, oR, c0, c1, c2, g1, g2, l0, _, hpre, hpost, hkeep⟩ :=
    RowIStep.of_eval hok hlog hsub
  obtain ⟨hs, hsch⟩ := (hc.prem q1).schema c1
  have hw := (hc.prem q2).walk c2
  rw [← g2, g1, hs] at hw
  obtain ⟨pre, cargs, hl1, hl2, hA, hC, hB⟩ := hw
  have hKB : (schKeep (rd p1)).toNat ≤ (schBefore (rd p1)).toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hb, _, hk, _, _⟩ := hsch
    omega
  have hn : (factLo row).toNat = (factLo (rd p2)).toNat + 1 := by
    rw [l0, BitVec.toNat_add]
    have : (factLo (rd p2)).toNat < 2 ^ 32 := lo32_lt _
    simp only [BitVec.toNat_ofNat]; omega
  have hsum : (schBefore (rd p1) + schDrop (rd p1)).toNat =
      (schBefore (rd p1)).toNat + (schDrop (rd p1)).toNat :=
    toNat_add32 (Nat.lt_trans (and16_lt _) (by decide)) (Nat.lt_trans (shr16_lt (hi32_lt _)) (by decide))
  refine .ofWalk c0 ?_
  rw [g1, hs]
  by_cases hlt : (factLo (rd p2)).toNat < (schBefore (rd p1)).toNat
  · obtain ⟨tL, k1, k2, hc', hun⟩ := hpre hlt
    have hcn : cargs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hcn
    have eA : E (factA row).toNat =
        Expr.mkApps (E (factA (rd p1)).toNat) (pre ++ [E (entK2 (rd eL)).toNat]) := by
      rw [(hc.exprLo oL).app tL, k1, hA, mkApps_snoc]
    refine ⟨pre ++ [E (entK2 (rd eL)).toNat], [], ?_, ?_, eA, by rw [hc', hC], ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · simp only [List.length_nil]; omega
    · by_cases hk : (factLo (rd p2)).toNat < (schKeep (rd p1)).toNat
      · obtain ⟨tR, r1, r2⟩ := hkeep hk
        have e2 : pre.take (schKeep (rd p1)).toNat = pre := List.take_of_length_le (by omega)
        have e1 : (pre ++ [E (entK2 (rd eL)).toNat]).take (schKeep (rd p1)).toNat =
            pre ++ [E (entK2 (rd eL)).toNat] :=
          List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)
        rw [(hc.exprHi oR).app tR, r1, r2, ← k2, hB, e1, e2]
        simp [mkApps_snoc]
      · rw [hun hk, hB, List.take_append_of_le_length (by omega)]
  · obtain ⟨eC, oC, tC, k1, k2, hA', hdrop, hsel⟩ := hpost hlt
    rw [hsum] at hdrop hsel
    have eC' : E (factC row).toNat =
        Expr.mkApps (E (factC (rd p1)).toNat) (cargs ++ [E (entK2 (rd eC)).toNat]) := by
      rw [(hc.exprHi oC).app tC, k1, hC, mkApps_snoc]
    refine ⟨pre, cargs ++ [E (entK2 (rd eC)).toNat], by omega, ?_, by rw [hA', hA], eC', ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · by_cases hd : (factLo (rd p2)).toNat < (schBefore (rd p1)).toNat + (schDrop (rd p1)).toNat
      · have e1 : (cargs ++ [E (entK2 (rd eC)).toNat]).drop (schDrop (rd p1)).toNat = [] :=
          List.drop_eq_nil_of_le (by simp only [List.length_append, List.length_singleton]; omega)
        have e2 : cargs.drop (schDrop (rd p1)).toNat = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop hd, hB, e1, e2]
      · obtain ⟨tR, r1, r2⟩ := hsel hd
        rw [(hc.exprHi oR).app tR, r1, r2, ← k2, hB, List.drop_append_of_le_length (by omega),
          ← List.append_assoc, mkApps_snoc]

theorem RowIota.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 12#64) :
    Denotes := by
  obtain ⟨eL, p1, p2, p3, oL, q1, q2, q3, c0, c1, c2, g12, hj, tL, k1, k2, b1, ty⟩ :=
    RowIota.of_eval hok hlog hsub
  obtain ⟨hs, rn, kn, us, cus, lps, ri, rule, hrH, hkH, hri, hrule, hus, hnp, hnk, hm, hdp, hrhs⟩ :=
    (hc.prem q2).schema c2
  have hw := (hc.prem q1).walk c1
  rw [g12, hs] at hw
  obtain ⟨pre, cargs, hl1, hl2, hA, hC, hB⟩ := hw
  have hsum : (factLo (rd p1)).toNat = (schBefore (rd p2)).toNat + (schCargs (rd p2)).toNat := by
    rw [hj]
    exact toNat_add32 (Nat.lt_trans (and16_lt _) (by decide)) (Nat.lt_trans (shr16_lt (lo32_lt _)) (by decide))
  have eL' : E (factA row).toNat = Expr.app (Expr.mkApps (.const rn us) pre) (Expr.mkApps (.const kn cus) cargs) := by
    rw [(hc.exprLo oL).app tL, k1, k2, hA, hC, hrH, hkH]
  refine .ofConv c0 fun hctx => ?_
  have hy := hc.typesLeft q3 ty hctx
  rw [eL'] at hy
  have hiota := LowEq.iota (T := T) (Γ := G (factG row).toNat) (pre := pre) (cargs := cargs) (extra := [])
    (cus := cus) (A := E (factC row).toNat) hri hrule hus (by omega) (by omega)
    (by rw [List.append_nil, mkApps_append]; exact hy)
  rw [List.append_nil, List.append_nil, mkApps_append] at hiota
  rw [eL', b1, hB, hrhs, hm, hdp]
  exact hiota

end BindIotaRows

/-! ## 5. `R_10`: application, sorts, constants' universes, operations and hashes -/

section CongSubstAppRows
variable {sponge : SpongeRel} {fuelIn : BitVec 64} {rs : List Reply}
    (hok : (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr)
include hok hlog

theorem RowCongApp.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 0#64) :
    Denotes := by
  obtain ⟨eL, eR, p1, p2, ePi, eBody, oL, oR, q1, q2, oPi, oBody, c0, tL, tR, c1, c2, g1, g2,
    a1, b1, a2, b2, tPi, dom, cod⟩ :=
    RowCongApp.of_eval hok hlog hsub
  have hPi := (hc.exprHi oPi).forallE tPi
  have hB := hc.codomain oBody cod
  refine .ofConv c0 fun hctx => ?_
  have h1 := (hc.prem q1).conv c1 (by rw [← g1]; exact hctx)
  have h2 := (hc.prem q2).conv c2 (by rw [← g2]; exact hctx)
  rw [← g1, ← a1, ← b1, hPi, dom] at h1
  rw [← g2, ← a2, ← b2] at h2
  rw [(hc.exprLo oL).app tL, (hc.exprHi oR).app tR, ← hB]
  exact .congApp h1 h2

theorem RowLevels.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 2#64) :
    Denotes := by
  obtain ⟨eL, eR, p1, oL, oR, q1, c0, ty, tLR, lp, _, hsort, hconst⟩ :=
    RowLevels.of_eval hok hlog hsub
  have hlp := (hc.exprHi oR).noLParam lp
  refine .ofConv c0 fun hctx => ?_
  have h1 := hc.typesLeft q1 ty hctx
  by_cases t2 : entTag (rd eL) = 2#64
  · obtain ⟨lL, lR, olL, olR, heq⟩ := hsort t2
    obtain ⟨u, lu, hL⟩ := (hc.exprLo oL).sort t2
    obtain ⟨v, lv, hR⟩ := (hc.exprHi oR).sort (tLR ▸ t2)
    rw [hR] at hlp
    have hv := level_paramsIn_of_closed (hlp v (by simp [Expr.levels])) T.lps
    have huv : Level.equiv u v = true := by
      rcases heq with heq | ⟨⟨z1, z2⟩, e⟩
      · rw [heq, lv] at lu; cases lu; exact Level.equiv_refl _
      · refine (Level.equiv_iff _ _).2 fun σ => ?_
        rw [((hc.lvl olL).closed z1 u lu).2, ((hc.lvl olR).closed z2 v lv).2, e]
    rw [hL] at h1
    rw [hL, hR]
    exact .sortEq huv hv h1
  · have t3 : entTag (rd eL) = 3#64 := by rename_i t; exact t.resolve_left t2
    obtain ⟨d1, heq⟩ := hconst t3
    obtain ⟨us, lus, hL⟩ := (hc.exprLo oL).const t3
    obtain ⟨vs, lvs, hR⟩ := (hc.exprHi oR).const (tLR ▸ t3)
    rw [hR] at hlp
    have hv : vs.all (Level.paramsIn T.lps) = true :=
      List.all_eq_true.2 fun v hv => level_paramsIn_of_closed (hlp v hv) T.lps
    have huv : Level.equivList us vs = true := by
      by_cases hd : entD2 (rd eL) = entD2 (rd eR)
      · rw [hd, lvs] at lus; cases lus; exact equivList_refl _
      · obtain ⟨f1, q, f2, o⟩ := heq hd
        have hx : (entD2 (rd eL)).toNat < 2 ^ 32 := hi32_lt _
        have hy : (entD2 (rd eR)).toNat < 2 ^ 32 := hi32_lt _
        have e := pack32_split hx hy
        refine hc.lvlLists _ rfl rfl rfl o us vs ?_ ?_
        · dsimp only; exact (congrArg (fun w => L (BitVec.toNat w)) e.1).trans lus
        · dsimp only; exact (congrArg (fun w => L (BitVec.toNat w)) e.2).trans lvs
    rw [hL] at h1
    rw [hL, hR, ← d1]
    exact .constLevels huv hv h1

theorem RowTySort.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 3#64) :
    Denotes := by
  obtain ⟨eL, eR, lL, lR, oL, oR, olL, olR, c0, tL, lp, tR, tlR, k, _, b8, low⟩ :=
    RowTySort.of_eval hok hlog hsub
  obtain ⟨u, lu, hL⟩ := (hc.exprLo oL).sort tL
  obtain ⟨v, lv, hR⟩ := (hc.exprHi oR).sort tR
  obtain ⟨u', hu, hv⟩ := (hc.lvl olR).succ tlR
  have hlp := (hc.exprLo oL).noLParam lp
  rw [hL] at hlp
  have hlow : LowSort u := by
    unfold LowSort
    rw [((hc.lvl olL).closed b8 u lu).2 fun _ => 0]; exact low
  rw [k, lu] at hu
  rw [lv] at hv
  cases hu; cases hv
  refine .ofTyping c0 fun _ => ?_
  rw [hL, hR]
  exact .sort hlow (level_paramsIn_of_closed (hlp u (by simp [Expr.levels])) _)

theorem RowTyFVar.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 4#64) :
    Denotes := by
  obtain ⟨eL, p1, oL, q1, c0, tL, c1, g1, x1, b1⟩ :=
    RowTyFVar.of_eval hok hlog hsub
  obtain ⟨d, hd, hty, _⟩ := (hc.prem q1).mem c1
  rw [← g1, ← x1] at hd
  refine .ofTyping c0 fun _ => ?_
  rw [(hc.exprLo oL).fvar tL, b1, ← hty]
  exact .fvar hd

theorem RowTyLit.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 5#64) :
    Denotes := by
  obtain ⟨eL, eR, lR, oL, oR, olR, c0, tL, tR, tlR, hids, d1, _⟩ :=
    RowTyLit.of_eval hok hlog hsub
  obtain ⟨us, lus, hR⟩ := (hc.exprHi oR).const tR
  have := (hc.lvl olR).nil tlR
  rw [lus] at this; cases this
  refine .ofTyping c0 fun _ => ?_
  rw [(hc.exprLo oL).lit tL, hR, d1]
  exact .lit (hc.natIds hids)

theorem RowTyApp.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 6#64) :
    Denotes := by
  obtain ⟨eL, p1, p2, ePi, eBody, oL, q1, q2, oPi, oBody, c0, tL, c1, c2, g1, g2, a1, a2, tPi, dom, cod⟩ :=
    RowTyApp.of_eval hok hlog hsub
  have hPi := (hc.exprHi oPi).forallE tPi
  have hB := hc.codomain oBody cod
  refine .ofTyping c0 fun hctx => ?_
  have h1 := (hc.prem q1).typing c1 (by rw [← g1]; exact hctx)
  have h2 := (hc.prem q2).typing c2 (by rw [← g2]; exact hctx)
  rw [← g1, ← a1, hPi, dom] at h1
  rw [← g2, ← a2] at h2
  rw [(hc.exprLo oL).app tL, ← hB]
  exact .app h1 h2

theorem RowOpKeep.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 7#64) :
    Denotes := by
  obtain ⟨eL, oL, c0, hab, _, h01, h2, h3⟩ :=
    RowOpKeep.of_eval hok hlog hsub
  have hL := hc.exprLo oL
  refine .ofOp c0 ⟨fun hlt => ?_, fun h3' ps us => ?_⟩
  · rw [← hab]
    by_cases o0 : factOp row = 0#64
    · have := h01 (.inl o0)
      rw [← hL.range] at this
      rw [o0]
      exact Expr.instAt_of_range_le _ _ _ this
    by_cases o1 : factOp row = 1#64
    · have := h01 (.inr o1)
      rw [← hL.range] at this
      rw [o1]
      exact Expr.liftLoose_of_range_le _ _ _ this
    have o2 : factOp row = 2#64 := by
      apply BitVec.eq_of_toNat_eq
      have n0 : (factOp row).toNat ≠ 0 := fun h => o0 (BitVec.eq_of_toNat_eq h)
      have n1 : (factOp row).toNat ≠ 1 := fun h => o1 (BitVec.eq_of_toNat_eq h)
      show _ = 2
      omega
    rw [o2]
    rcases h2 o2 with h | h
    · exact abstractAt_of_hasFVar_false _ _ _ (hL.noFVar h)
    · rw [← hL.fvBound] at h
      exact abstractAt_of_fvBound_le _ _ _ h
  · rw [← hab]
    exact instLevels_of_closed _ _ _ (hL.noLParam (h3 h3').1)

theorem RowOpLeaf.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 8#64) :
    Denotes := by
  obtain ⟨eL, eR, oL, oR, c0, hlt, tags, hinst, hlift, habs⟩ :=
    RowOpLeaf.of_eval hok hlog hsub
  have hL := hc.exprLo oL
  have hR := hc.exprHi oR
  -- a leaf that is not a bound variable
  have other : entTag (rd eL) ≠ 0#64 → (∃ x, E (factA row).toNat = .fvar x) ∨ (∃ u, E (factA row).toNat = .sort u) ∨
      (∃ c us, E (factA row).toNat = .const c us) ∨ ∃ l, E (factA row).toNat = .lit l := by
    intro t0
    rcases tags with (t | t) | (t | (t | t))
    · exact absurd t t0
    · exact .inl ⟨_, hL.fvar t⟩
    · obtain ⟨u, _, h⟩ := hL.sort t; exact .inr (.inl ⟨u, h⟩)
    · obtain ⟨us, _, h⟩ := hL.const t; exact .inr (.inr (.inl ⟨_, us, h⟩))
    · exact .inr (.inr (.inr ⟨_, hL.lit t⟩))
  refine .ofOp c0 ⟨fun _ => ?_, fun h3 => absurd hlt (by rw [h3]; decide)⟩
  by_cases o0 : factOp row = 0#64
  · obtain ⟨hne, hlow, heq0, heqp, hhigh⟩ := hinst o0
    rw [o0]
    show Expr.instAt _ _ _ = _
    by_cases t0 : entTag (rd eL) = 0#64
    · by_cases l1 : (entD1 (rd eL)).toNat < (factN3 row).toNat
      · rw [← hlow t0 l1, hL.bvar t0]; simp only [Expr.instAt, l1, ↓reduceIte]
      by_cases e1 : entD1 (rd eL) = factN3 row
      · have hstep : Expr.instAt (factN3 row).toNat (E (factC row).toNat) (E (factA row).toNat) =
            Expr.liftLoose 0 (factN3 row).toNat (E (factC row).toNat) := by
          rw [hL.bvar t0, e1]; simp [Expr.instAt]
        rw [hstep]
        by_cases z : factN3 row = 0#64
        · rw [heq0 t0 e1 z, z]; exact liftLoose_zero _ _
        · obtain ⟨p1, q1, ⟨c1, op1, n1⟩, x1, a1, b1⟩ := heqp t0 e1 z
          have := ((hc.prem q1).op c1).op (by rw [op1]; decide)
          rw [op1, n1, x1, a1, b1] at this
          exact this
      · have hgt : (factN3 row).toNat < (entD1 (rd eL)).toNat := by
          have : (entD1 (rd eL)).toNat ≠ (factN3 row).toNat := fun h => e1 (BitVec.eq_of_toNat_eq h)
          omega
        obtain ⟨tR, hb, hs⟩ := hhigh t0 hgt
        have e := congrArg BitVec.toNat hs
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)] at e
        rw [hL.bvar t0, hR.bvar tR, ← e]
        have n1 : ¬ (entD1 (rd eR)).toNat + 1 < (factN3 row).toNat := by omega
        have n2 : ¬ (entD1 (rd eR)).toNat + 1 = (factN3 row).toNat := by omega
        simp only [Expr.instAt, n1, n2, ↓reduceIte, Nat.add_sub_cancel]
    · rw [← hne t0]
      rcases other t0 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl
  by_cases o1 : factOp row = 1#64
  · obtain ⟨hne, hlow, hhigh⟩ := hlift o1
    rw [o1]
    show Expr.liftLoose _ _ _ = _
    by_cases t0 : entTag (rd eL) = 0#64
    · by_cases l1 : (entD1 (rd eL)).toNat < (factN3 row).toNat
      · rw [← hlow t0 l1, hL.bvar t0]; simp only [Expr.liftLoose, l1, ↓reduceIte]
      · obtain ⟨tR, hb1, hb2, hs⟩ := hhigh t0 l1
        rw [hL.bvar t0, hR.bvar tR, hs, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        simp only [Expr.liftLoose, l1, ↓reduceIte]
    · rw [← hne t0]
      rcases other t0 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl
  have o2 : factOp row = 2#64 := by
    apply BitVec.eq_of_toNat_eq
    have n0 : (factOp row).toNat ≠ 0 := fun h => o0 (BitVec.eq_of_toNat_eq h)
    have n1 : (factOp row).toNat ≠ 1 := fun h => o1 (BitVec.eq_of_toNat_eq h)
    show _ = 2
    omega
  obtain ⟨hne, heq, hdiff⟩ := habs o2
  rw [o2]
  show Expr.abstractAt _ _ _ = _
  by_cases t1 : entTag (rd eL) = 1#64
  · by_cases e1 : entD1 (rd eL) = factLo row
    · obtain ⟨tR, dR⟩ := heq t1 e1
      rw [hL.fvar t1, hR.bvar tR, e1, dR]; simp [Expr.abstractAt]
    · have ne : (entD1 (rd eL)).toNat ≠ (factLo row).toNat := fun h => e1 (BitVec.eq_of_toNat_eq h)
      rw [← hdiff t1 e1, hL.fvar t1]; simp only [Expr.abstractAt, ne, ↓reduceIte]
  · rw [← hne t1]
    by_cases t0 : entTag (rd eL) = 0#64
    · rw [hL.bvar t0]; rfl
    · rcases tags with (t | t) | (t | (t | t))
      · exact absurd t t0
      · exact absurd t t1
      · obtain ⟨u, _, h⟩ := hL.sort t; rw [h]; rfl
      · obtain ⟨us, _, h⟩ := hL.const t; rw [h]; rfl
      · rw [hL.lit t]; rfl

theorem RowOpCong.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 9#64) :
    Denotes := by
  obtain ⟨eL, eR, p1, oL, oR, q1, c0, hlt, tLR, tags, hproj, i1, v1, k1, a1, b1, h2, h3⟩ :=
    RowOpCong.of_eval hok hlog hsub
  have hL := hc.exprLo oL
  have hR := hc.exprHi oR
  have cutS : (factN3 row + 1#64).toNat = (factN3 row).toNat + 1 := by
    have : (factN3 row).toNat < 2 ^ 16 := and16_lt _
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  -- a child premise with the row's operation, value and number
  have child : ∀ {spec p cut : BitVec 64}, PremAt mem CallOk advPtr bundlePtr spec p → IsOp (rd p) (factOp row) cut →
      factC (rd p) = factC row → factLo (rd p) = factLo row →
      opFn (factOp row).toNat (factLo row).toNat (E (factC row).toNat) cut.toNat (E (factA (rd p)).toNat) =
        E (factB (rd p)).toNat := by
    intro spec p cut q ⟨i1, i2, i3⟩ v k
    have := ((hc.prem q).op i1).op (by rw [i2]; exact hlt)
    rwa [i2, i3, v, k] at this
  have c1 := child q1 i1 v1 k1
  rw [← a1, ← b1] at c1
  refine .ofOp c0 ⟨fun _ => ?_, fun h3 => absurd hlt (by rw [h3]; decide)⟩
  by_cases t9 : entTag (rd eL) = 9#64
  · obtain ⟨d1, d2⟩ := hproj t9
    rw [hL.proj t9, hR.proj (tLR ▸ t9), opFn_proj, c1, d1, d2]
  obtain ⟨p2, q2, c2, op2, v2, k2, a2, b2, n5, n6, nn⟩ := h2 t9
  have child2 := fun cut n => child (cut := cut) q2 ⟨c2, op2, n⟩ v2 k2
  rw [← a2, ← b2] at child2
  by_cases t5 : entTag (rd eL) = 5#64
  · rw [hL.lam t5, hR.lam (tLR ▸ t5), opFn_lam, c1, ← cutS, child2 _ (n5 t5)]
  by_cases t6 : entTag (rd eL) = 6#64
  · rw [hL.forallE t6, hR.forallE (tLR ▸ t6), opFn_forallE, c1, ← cutS, child2 _ (n6 t6)]
  have cc := child2 _ (nn t5 t6)
  by_cases t7 : entTag (rd eL) = 7#64
  · obtain ⟨p3, q3, i3, v3, k3, a3, b3⟩ := h3 t7
    have c3 := child q3 i3 v3 k3
    rw [a3, b3] at c3
    rw [hL.letE t7, hR.letE (tLR ▸ t7), opFn_letE, c1, cc, ← cutS, c3]
  have t4 : entTag (rd eL) = 4#64 := by
    rcases tags with (t | t) | (t | (t | t))
    · exact t
    · exact absurd t t5
    · exact absurd t t6
    · exact absurd t t7
    · exact absurd t t9
  rw [hL.app t4, hR.app (tLR ▸ t4), opFn_app, c1, cc]

theorem RowHashEquiv.sound (hH : SpongeInjOn H QExpr) (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 10#64) :
    Denotes := by
  obtain ⟨eL, eR, p1, oL, oR, q1, c0, ty, heq⟩ :=
    RowHashEquiv.of_eval hok hlog hsub
  have h1 := (hc.exprLo oL).hash
  have h2 := (hc.exprHi oR).hash
  rw [heq] at h1
  have e : E (factA row).toNat = E (factB row).toNat := h1.inj hH h2
  refine .ofConv c0 fun hctx => ?_
  have ht := hc.typesLeft q1 ty hctx
  rw [← e]
  exact .refl ht

end CongSubstAppRows

/-! ## 6. `R_9`: the structural rules -/

section EqStructRows
variable {sponge : SpongeRel} {fuelIn : BitVec 64} {rs : List Reply}
    (hok : (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr)
include hok hlog

theorem RowRefl.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 0#64) :
    Denotes ∧ factCls row = 0#64 := by
  obtain ⟨p1, q1, c0, ty, hab⟩ :=
    RowRefl.of_eval hok hlog hsub
  refine ⟨?_, c0⟩
  refine .ofConv c0 fun hctx => ?_
  rw [← hab]
  exact .refl (hc.typesLeft q1 ty hctx)

theorem RowSymm.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 1#64) :
    Denotes ∧ factCls row = 0#64 := by
  obtain ⟨p1, q1, c0, c1, g1, a1, b1, t1⟩ :=
    RowSymm.of_eval hok hlog hsub
  refine ⟨?_, c0⟩
  refine .ofConv c0 fun hctx => ?_
  rw [g1, a1, b1, t1]
  rw [g1] at hctx
  exact .symm ((hc.prem q1).conv c1 hctx)

theorem RowTrans.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 2#64) :
    Denotes ∧ factCls row = 0#64 := by
  obtain ⟨p1, p2, q1, q2, c0, c1, c2, g1, g2, a1, m, b2, t1, t2⟩ :=
    RowTrans.of_eval hok hlog hsub
  refine ⟨?_, c0⟩
  refine .ofConv c0 fun hctx => ?_
  have h1 := (hc.prem q1).conv c1 (by rw [← g1]; exact hctx)
  have h2 := (hc.prem q2).conv c2 (by rw [← g2]; exact hctx)
  rw [← g1, ← a1, m, ← t1] at h1
  rw [← g2, ← b2, ← t2] at h2
  exact .trans h1 h2

theorem RowTyConv.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 3#64) :
    Denotes ∧ factCls row = 1#64 := by
  obtain ⟨p1, p2, eS, q1, q2, oS, c0, c1, c2, tS, g1, g2, a1, m, b2⟩ :=
    RowTyConv.of_eval hok hlog hsub
  refine ⟨?_, c0⟩
  obtain ⟨u, _, hS⟩ := (hc.exprHi oS).sort tS
  refine .ofTyping c0 fun hctx => ?_
  have h1 := (hc.prem q1).typing c1 (by rw [← g1]; exact hctx)
  have h2 := (hc.prem q2).conv c2 (by rw [← g2]; exact hctx)
  rw [← g1, ← a1, m] at h1
  rw [← g2, ← b2, hS] at h2
  exact .conv h1 h2

theorem RowCloseEmptyCtx.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 4#64) :
    Denotes ∧ factCls row = 1#64 := by
  obtain ⟨p1, p2, q1, q2, c0, g0, c1, a1, b1, c2, n2, g12⟩ :=
    RowCloseEmptyCtx.of_eval hok hlog hsub
  refine ⟨?_, c0⟩
  refine .ofTyping c0 fun hctx => ?_
  have hctx1 : CtxWell T (G (factG (rd p1)).toNat) := by
    rw [g12, ((hc.prem q2).ctx c2).nil n2, ← g0]; exact hctx
  have h1 := (hc.prem q1).typing c1 hctx1
  rw [g12, ((hc.prem q2).ctx c2).nil n2, ← a1, ← b1] at h1
  rw [g0]
  exact h1

theorem RowDelta.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 5#64) :
    Denotes ∧ factCls row = 0#64 := by
  obtain ⟨p1, p2, q1, q2, c0, c1, a1, b1, ty⟩ :=
    RowDelta.of_eval hok hlog hsub
  refine ⟨?_, c0⟩
  obtain ⟨c, us, lps, v, hA, hv, hus, hB⟩ := (hc.prem q1).delta c1
  rw [← a1] at hA
  rw [← b1] at hB
  refine .ofConv c0 fun hctx => ?_
  have h2 := hc.typesLeft q2 ty hctx
  rw [hA] at h2 ⊢
  rw [hB]
  exact .delta hv hus h2

theorem RowTyAxUse.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 6#64) :
    Denotes ∧ factCls row = 1#64 := by
  obtain ⟨p1, q1, c0, c1, a1, b1, _⟩ :=
    RowTyAxUse.of_eval hok hlog hsub
  refine ⟨?_, c0⟩
  refine .ofTyping c0 fun _ => ?_
  rw [a1, b1]
  exact (hc.prem q1).constTy c1 _

theorem RowConvType.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 7#64) :
    Denotes ∧ factCls row = 0#64 := by
  obtain ⟨p1, p2, eS, q1, q2, oS, c0, c1, c2, tS, g1, g2, a1, b1, m, t2⟩ :=
    RowConvType.of_eval hok hlog hsub
  refine ⟨?_, c0⟩
  obtain ⟨u, _, hS⟩ := (hc.exprHi oS).sort tS
  refine .ofConv c0 fun hctx => ?_
  have h1 := (hc.prem q1).conv c1 (by rw [← g1]; exact hctx)
  have h2 := (hc.prem q2).conv c2 (by rw [← g2]; exact hctx)
  rw [← g1, ← a1, ← b1, m] at h1
  rw [← g2, ← t2, hS] at h2
  exact .convType h1 h2

theorem RowTyOfConv.sound (hc : Callees) (hsub : (mem advPtr).1 &&& 0xFF#64 = 8#64) :
    Denotes ∧ factCls row = 1#64 := by
  obtain ⟨p1, q1, c0, c1, g1, a1, b1⟩ :=
    RowTyOfConv.of_eval hok hlog hsub
  refine ⟨?_, c0⟩
  refine .ofTyping c0 fun hctx => ?_
  rw [g1, a1, b1]
  rw [g1] at hctx
  exact .ofDefEq ((hc.prem q1).conv c1 hctx)

end EqStructRows

end RowSound

/-! ## 7. The regions -/

private theorem bv_of_toNat {x : BitVec 64} {k : Nat} (h : x.toNat = k) : x = BitVec.ofNat 64 k := by
  rw [← h]; exact (bv64_ofNat_toNat x).symm

section Regions
variable (H : Sponge64) (QExpr : Block64 → Prop) (T : TCtx) (L : Nat → LEntry) (G : Nat → LCtx)
  (E : Nat → Expr) (S : Nat → Hash256) (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
  (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)

/-- **`R_9` preserves the judgment.** A run of `zlCheckEqStructSrc` that does not trap returns a record
that denotes, on each of its nine rows, given `CalleesOk` at the row's rank. The sentinel names the ambient context. -/
theorem zlCheckEqStructSrc_refines_kernel
    (hc : CalleesOk H QExpr T L G E S mem CallOk bundlePtr ((mem advPtr).2 >>> 32))
    (hok : (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    FactRecDenotes T G E S (readHash4 mem (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).ret) := by
  obtain ⟨hle, hret, _⟩ :=
    zlCheckEqStructSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  rw [hret]
  match hs : ((mem advPtr).1 &&& 0xFF#64).toNat with
  | 0 =>
    obtain ⟨d, c⟩ := RowRefl.sound hok hlog hc (bv_of_toNat hs)
    exact d.last_word (.inl c)
  | 1 =>
    obtain ⟨d, c⟩ := RowSymm.sound hok hlog hc (bv_of_toNat hs)
    exact d.last_word (.inl c)
  | 2 =>
    obtain ⟨d, c⟩ := RowTrans.sound hok hlog hc (bv_of_toNat hs)
    exact d.last_word (.inl c)
  | 3 =>
    obtain ⟨d, c⟩ := RowTyConv.sound hok hlog hc (bv_of_toNat hs)
    exact d.last_word (.inr c)
  | 4 =>
    obtain ⟨d, c⟩ := RowCloseEmptyCtx.sound hok hlog hc (bv_of_toNat hs)
    exact d.last_word (.inr c)
  | 5 =>
    obtain ⟨d, c⟩ := RowDelta.sound hok hlog hc (bv_of_toNat hs)
    exact d.last_word (.inl c)
  | 6 =>
    obtain ⟨d, c⟩ := RowTyAxUse.sound hok hlog hc (bv_of_toNat hs)
    exact d.last_word (.inr c)
  | 7 =>
    obtain ⟨d, c⟩ := RowConvType.sound hok hlog hc (bv_of_toNat hs)
    exact d.last_word (.inl c)
  | 8 =>
    obtain ⟨d, c⟩ := RowTyOfConv.sound hok hlog hc (bv_of_toNat hs)
    exact d.last_word (.inr c)
  | n + 9 => rw [hs] at hle; omega

/-- **`R_10` preserves the judgment.** A run of `zlCheckCongSubstAppSrc` that does not trap returns a
record that denotes, on each of its ten rows, given `CalleesOk` at the row's rank. The application
rows cover a closed codomain and a substituted one: the region decides which. `hH` is used by the
row that compares hashes. -/
theorem zlCheckCongSubstAppSrc_refines_kernel (hH : SpongeInjOn H QExpr)
    (hc : CalleesOk H QExpr T L G E S mem CallOk bundlePtr ((mem advPtr).2 >>> 32))
    (hok : (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    FactRecDenotes T G E S
      (readHash4 mem (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).ret) := by
  obtain ⟨⟨hle, hne⟩, hret, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  rw [hret]
  match hs : ((mem advPtr).1 &&& 0xFF#64).toNat with
  | 0 => exact RowCongApp.sound hok hlog hc (bv_of_toNat hs)
  | 1 => exact absurd (bv_of_toNat hs) hne
  | 2 => exact RowLevels.sound hok hlog hc (bv_of_toNat hs)
  | 3 => exact RowTySort.sound hok hlog hc (bv_of_toNat hs)
  | 4 => exact RowTyFVar.sound hok hlog hc (bv_of_toNat hs)
  | 5 => exact RowTyLit.sound hok hlog hc (bv_of_toNat hs)
  | 6 => exact RowTyApp.sound hok hlog hc (bv_of_toNat hs)
  | 7 => exact RowOpKeep.sound hok hlog hc (bv_of_toNat hs)
  | 8 => exact RowOpLeaf.sound hok hlog hc (bv_of_toNat hs)
  | 9 => exact RowOpCong.sound hok hlog hc (bv_of_toNat hs)
  | 10 => exact RowHashEquiv.sound hok hlog hH hc (bv_of_toNat hs)
  | n + 11 => rw [hs] at hle; omega

/-- **`R_11` preserves the judgment.** A run of `zlCheckBindIotaSrc` that does not trap returns a record
that denotes, on each of its thirteen rows, given `CalleesOk` at the row's rank. -/
theorem zlCheckBindIotaSrc_refines_kernel
    (hc : CalleesOk H QExpr T L G E S mem CallOk bundlePtr ((mem advPtr).2 >>> 32))
    (hok : (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    FactRecDenotes T G E S (readHash4 mem (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).ret) := by
  obtain ⟨hle, hret, _⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  rw [hret]
  match hs : ((mem advPtr).1 &&& 0xFF#64).toNat with
  | 0 => exact RowBeta.sound hok hlog hc (bv_of_toNat hs)
  | 1 => exact RowZetaLet.sound hok hlog hc (bv_of_toNat hs)
  | 2 => exact RowZetaFVar.sound hok hlog hc (bv_of_toNat hs)
  | 3 => exact RowCongBind.sound hok hlog hc (bv_of_toNat hs)
  | 4 => exact RowEtaLam.sound hok hlog hc (bv_of_toNat hs)
  | 5 => exact RowProofIrrel.sound hok hlog hc (bv_of_toNat hs)
  | 6 => exact RowNatLit.sound hok hlog hc (bv_of_toNat hs)
  | 7 => exact RowTyLam.sound hok hlog hc (bv_of_toNat hs)
  | 8 => exact RowTyPi.sound hok hlog hc (bv_of_toNat hs)
  | 9 => exact RowTyLet.sound hok hlog hc (bv_of_toNat hs)
  | 10 => exact RowIStart.sound hok hlog hc (bv_of_toNat hs)
  | 11 => exact RowIStep.sound hok hlog hc (bv_of_toNat hs)
  | 12 => exact RowIota.sound hok hlog hc (bv_of_toNat hs)
  | n + 13 => rw [hs] at hle; omega

end Regions

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlCheckEqStructSrc_refines_kernel
  PanZk.ZkLean.SemVmBookSound.zlCheckCongSubstAppSrc_refines_kernel
  PanZk.ZkLean.SemVmBookSound.zlCheckBindIotaSrc_refines_kernel
