-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileAluMul
import Dsig.Tooth

/-!
# Both directions of the overflow test at region 20

Cut the emitted operations at the two traps. Read each condition from the
interpreter before taking that trap. The high partial products and the
seven carry bits belong at or above weight 2^256.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (low high)

set_option autoImplicit false

private def badHigh (x y : Dg) : Word :=
  low x.b y.d ||| high x.b y.d ||| low x.c y.c ||| high x.c y.c |||
  low x.d y.b ||| high x.d y.b ||| low x.c y.d ||| high x.c y.d |||
  low x.d y.c ||| high x.d y.c ||| low x.d y.d ||| high x.d y.d |||
  high x.a y.d ||| high x.b y.c ||| high x.c y.b ||| high x.d y.a

private def carry (a b : Word) : Word :=
  if (maskOf (decide ((a + b).toNat < a.toNat))).getLsbD 0 then 1#64 else 0#64

private def badCarry (x y : Dg) : Word :=
  let a := high x.a y.a
  let b := low x.a y.b
  let c := low x.b y.a
  let d := high x.a y.b
  let e := high x.b y.a
  let m := carry a b + carry (a+b) c
  let k := d + e + m
  let u := low x.a y.c
  let v := low x.b y.b
  let w := low x.c y.a
  let bits := (carry d e + carry (d+e) m) + (carry k u + carry (k+u) v + carry (k+u+v) w)
  let f := high x.a y.c
  let h := high x.b y.b
  let j := high x.c y.a
  let z := f + h + j + bits
  let p := low x.a y.d
  let q := low x.b y.c
  let r := low x.c y.b
  let s := low x.d y.a
  carry f h ||| carry (f+h) j ||| carry (f+h+j) bits |||
    carry z p ||| carry (z+p) q ||| carry (z+p+q) r ||| carry (z+p+q+r) s

-- The two stretches of arithmetic between the effects are straight-line.
-- Check their output expressions once, without reducing BitVec arithmetic
-- on symbolic inputs. Unsupported operations give no certificate.
private inductive Expr where
  | input (n : Nat)
  | lit (c : Word)
  | lo (a b : Expr)
  | hi (a b : Expr)
  | plus (a b : Expr)
  | lt (a b : Expr)
  | mux (m a b : Expr)
  | bor (a b : Expr)
  | band (a b : Expr)
  | bxor (a b : Expr)
  | inv (a : Expr)
  | zero (a : Expr)
  deriving DecidableEq

private def valE (xs : List Word) : Expr → Word
  | .input n => xs.getD n 0#64
  | .lit c => c
  | .lo a b => low (valE xs a) (valE xs b)
  | .hi a b => high (valE xs a) (valE xs b)
  | .plus a b => valE xs a + valE xs b
  | .lt a b => maskOf (decide ((valE xs a).toNat < (valE xs b).toNat))
  | .mux m a b => if (valE xs m).getLsbD 0 then valE xs a else valE xs b
  | .bor a b => valE xs a ||| valE xs b
  | .band a b => valE xs a &&& valE xs b
  | .bxor a b => valE xs a ^^^ valE xs b
  | .inv a => ~~~(valE xs a)
  | .zero a => maskOf (decide (valE xs a = 0#64))

private def wire (vs : List Expr) (i : Nat) : Expr := vs.getD i (.lit 0#64)

private def outputs (vs : List Expr) : SOp → Option (List Expr)
  | .const c => some [.lit c]
  | .mul i j => some [.lo (wire vs i) (wire vs j), .hi (wire vs i) (wire vs j)]
  | .add i j => some [.plus (wire vs i) (wire vs j)]
  | .ltu i j => some [.lt (wire vs i) (wire vs j)]
  | .mux i j k => some [.mux (wire vs i) (wire vs j) (wire vs k)]
  | .or i j => some [.bor (wire vs i) (wire vs j)]
  | .and i j => some [.band (wire vs i) (wire vs j)]
  | .xor i j => some [.bxor (wire vs i) (wire vs j)]
  | .not i => some [.inv (wire vs i)]
  | .isZero i => some [.zero (wire vs i)]
  | _ => none

private def traceOps : List SOp → List Expr → Option (List Expr)
  | [], vs => some vs
  | op :: ops, vs => (outputs vs op).bind fun ws => traceOps ops (vs ++ ws)

private abbrev MulAcc := ESt × List Dsig.BinField.BinExt320

private theorem read_wire (xs : List Word) (vs : List Expr) (i : Nat) :
    (vs.map (valE xs)).getD i 0#64 = valE xs (wire vs i) := by
  simp only [wire, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases vs[i]? <;> rfl

private theorem outputs_sound (xs : List Word) (p : MulAcc) (op : SOp) (vs ws : List Expr)
    (h : p.1.vals = vs.map (valE xs)) (e : outputs vs op = some ws) :
    (estepX p op).1.vals = (vs ++ ws).map (valE xs) ∧ (estepX p op).1.status = p.1.status := by
  cases op <;> simp only [outputs, reduceCtorEq, Option.some.injEq] at e <;> try contradiction
  all_goals
    subst ws
    simp only [estepX, estep, ESt.push, ESt.pushAll, ESt.v, h, List.map_append, List.map_cons,
      List.map_nil, read_wire, valE, low, high, and_self]

private theorem trace_sound (xs : List Word) (ops : List SOp) (p : MulAcc) (vs ws : List Expr)
    (h : p.1.vals = vs.map (valE xs)) (e : traceOps ops vs = some ws) :
    (ops.foldl estepX p).1.vals = ws.map (valE xs) ∧ (ops.foldl estepX p).1.status = p.1.status := by
  induction ops generalizing p vs with
  | nil =>
    have E : vs = ws := Option.some.inj e
    exact ⟨E ▸ h, rfl⟩
  | cons op ops ih =>
    rw [traceOps] at e
    cases E : outputs vs op with
    | none => simp [E] at e
    | some add =>
      rw [E] at e
      change traceOps ops (vs ++ add) = some ws at e
      have ⟨v, s⟩ := outputs_sound xs p op vs add h E
      have ⟨v', s'⟩ := ih _ _ v e
      exact ⟨v', s'.trans s⟩

private def firstOps := mul256Src.ops.take 37
private def nextOps := (mul256Src.ops.drop 38).take 58

private theorem cut_ops :
    mul256Src.ops = firstOps ++ .trap 62 :: (nextOps ++ [.trap 120, .hashAlloc 10 12 67 83 108]) := by
  decide +kernel

private def condition (v : Word) : Word :=
  BitVec.allOnes 64 &&& ~~~(maskOf (decide ((v ^^^ 0#64) = 0#64)))

private def gate (e : Expr) : Expr :=
  .band (.lit (BitVec.allOnes 64)) (.inv (.zero (.bxor e (.lit 0#64))))

private def cbit (a b : Expr) : Expr := .mux (.lt (.plus a b) a) (.lit 1#64) (.lit 0#64)
private def lowE (i j : Nat) : Expr := .lo (.input (2+i)) (.input (6+j))
private def highE (i j : Nat) : Expr := .hi (.input (2+i)) (.input (6+j))

private def gateA : Expr :=
  gate ([highE 1 3, lowE 2 2, highE 2 2, lowE 3 1, highE 3 1,
    lowE 2 3, highE 2 3, lowE 3 2, highE 3 2, lowE 3 3, highE 3 3,
    highE 0 3, highE 1 2, highE 2 1, highE 3 0].foldl Expr.bor (lowE 1 3))

private def gateB : Expr :=
  let a := highE 0 0
  let b := lowE 0 1
  let c := lowE 1 0
  let d := highE 0 1
  let e := highE 1 0
  let m := Expr.plus (cbit a b) (cbit (.plus a b) c)
  let k := Expr.plus (.plus d e) m
  let u := lowE 0 2
  let v := lowE 1 1
  let w := lowE 2 0
  let bits := Expr.plus (.plus (cbit d e) (cbit (.plus d e) m))
    (.plus (.plus (cbit k u) (cbit (.plus k u) v)) (cbit (.plus (.plus k u) v) w))
  let f := highE 0 2
  let h := highE 1 1
  let j := highE 2 0
  let z := Expr.plus (.plus (.plus f h) j) bits
  let p := lowE 0 3
  let q := lowE 1 2
  let r := lowE 2 1
  let s := lowE 3 0
  gate ([cbit (.plus f h) j, cbit (.plus (.plus f h) j) bits, cbit z p,
    cbit (.plus z p) q, cbit (.plus (.plus z p) q) r, cbit (.plus (.plus (.plus z p) q) r) s].foldl
    Expr.bor (cbit f h))

private def probe (ops : List SOp) (i : Nat) : Option Expr :=
  (traceOps ops ((List.range 10).map Expr.input)).map fun vs => wire vs i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem gateA_checked : probe firstOps 62 = some gateA := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem gateB_checked : probe (firstOps ++ nextOps) 120 = some gateB := by decide +kernel

private def inputs (a b : Word) (x y : Dg) := [a,b] ++ (x.words ++ y.words)

private theorem gateA_val (a b : Word) (x y : Dg) :
    valE (inputs a b x y) gateA = condition (badHigh x y) := by
  simp only [gateA, gate, lowE, highE, List.foldl_cons, List.foldl_nil, valE,
    inputs, Dg.words, List.cons_append, List.nil_append, Nat.reduceAdd,
    List.getD_cons_zero, List.getD_cons_succ, condition, badHigh]
  rfl

set_option maxHeartbeats 800000 in
private theorem gateB_val (a b : Word) (x y : Dg) :
    valE (inputs a b x y) gateB = condition (badCarry x y) := by
  simp only [gateB, gate, lowE, highE, cbit, List.foldl_cons, List.foldl_nil, valE,
    inputs, Dg.words, List.cons_append, List.nil_append, Nat.reduceAdd,
    List.getD_cons_zero, List.getD_cons_succ, condition, badCarry, carry]
  rfl

private def start (src : SemSrc) (a b fuel : Word) (x y : Dg) (rs : List Reply) : MulAcc :=
  (einit src a b fuel (x.words ++ y.words) rs, [])

private theorem eval_status (src : SemSrc) (a b fuel : Word) (x y : Dg) (rs : List Reply) :
    (evalSrc src a b fuel (x.words ++ y.words) rs).status =
      (src.ops.foldl estepX (start src a b fuel x y rs)).1.status := rfl

private theorem probe_sound {ops : List SOp} {i : Nat} {out : Expr} (pr : probe ops i = some out)
    (a b fuel : Word) (x y : Dg) (rs : List Reply) :
    let acc := ops.foldl estepX (start mul256Src a b fuel x y rs)
    acc.1.v i = valE (inputs a b x y) out ∧
    acc.1.status = if fuel.toNat < 1 then 1#64 else 0#64 := by
  unfold probe at pr
  cases t : traceOps ops ((List.range 10).map Expr.input) with
  | none => simp [t] at pr
  | some vs =>
    rw [t] at pr
    have hw : wire vs i = out := Option.some.inj pr
    have h := trace_sound (inputs a b x y) ops (start mul256Src a b fuel x y rs) _ _ (by rfl) t
    refine ⟨?_, h.2⟩
    simp only [ESt.v, h.1, read_wire, hw]

private theorem skip_trap (p : MulAcc) (i : Nat) (h : p.1.v i = condition 0#64) :
    estepX p (.trap i) = p := by
  have off : (condition 0#64).getLsbD 0 = false := by decide
  simp only [estepX, estep, ESt.runs, h, off, Bool.and_false, trapOp, Bool.false_eq_true, ite_false]

private theorem finish (init : MulAcc) (ops pre post : List SOp) (status : Word)
    (cut : ops = pre ++ SOp.trap 62 :: (post ++ [SOp.trap 120, SOp.hashAlloc 10 12 67 83 108]))
    (h : (pre.foldl estepX init).1.v 62 = condition 0#64)
    (k : ((pre ++ post).foldl estepX init).1.v 120 = condition 0#64)
    (s : ((pre ++ post).foldl estepX init).1.status = status) :
    (ops.foldl estepX init).1.status = status := by
  rw [List.foldl_append] at k s
  rw [cut, List.foldl_append, List.foldl_cons, skip_trap _ _ h, List.foldl_append,
    List.foldl_cons, skip_trap _ _ k, List.foldl_cons, List.foldl_nil]
  simp only [estepX, estep, allocOp]
  split <;> exact s

private theorem expand_left (x : Dg) (m : Nat) :
    x.nat * m = x.a.toNat * m + 2^64 * (x.b.toNat * m + 2^64 *
      (x.c.toNat * m + 2^64 * (x.d.toNat * m))) := by
  simp only [Dg.nat, Nat.add_mul, Nat.mul_assoc]

private theorem expand_right (m : Nat) (y : Dg) :
    m * y.nat = m * y.a.toNat + 2^64 * (m * y.b.toNat + 2^64 *
      (m * y.c.toNat + 2^64 * (m * y.d.toNat))) := by
  rw [Nat.mul_comm, expand_left, Nat.mul_comm _ m, Nat.mul_comm y.b.toNat m,
    Nat.mul_comm y.c.toNat m, Nat.mul_comm y.d.toNat m]

private theorem high_clear (a b : Word) (h : a.toNat * b.toNat < 2^64) : high a b = 0#64 := by
  have := mul64_split a b
  apply BitVec.eq_of_toNat_eq
  change (high a b).toNat = 0
  omega

private theorem pair_clear (a b : Word) (h : a.toNat * b.toNat = 0) :
    low a b = 0#64 ∧ high a b = 0#64 := by
  simp [low, high, h]

set_option maxHeartbeats 800000 in
private theorem first_clear (x y : Dg) (fit : x.nat * y.nat < 2^256) : badHigh x y = 0#64 := by
  rw [expand_left] at fit
  simp only [expand_right, Nat.reducePow] at fit
  have bounds :=
    And.intro (pair_clear x.b y.d (by omega)) <|
    And.intro (pair_clear x.c y.c (by omega)) <|
    And.intro (pair_clear x.d y.b (by omega)) <|
    And.intro (pair_clear x.c y.d (by omega)) <|
    And.intro (pair_clear x.d y.c (by omega)) <|
    And.intro (pair_clear x.d y.d (by omega)) <|
    And.intro (high_clear x.a y.d (by omega)) <|
    And.intro (high_clear x.b y.c (by omega)) <|
    And.intro (high_clear x.c y.b (by omega)) <|
    high_clear x.d y.a (by omega)
  obtain ⟨h13, h22, h31, h23, h32, h33, h03, h12, h21, h30⟩ := bounds
  simp only [badHigh, h13.1, h13.2, h22.1, h22.2, h31.1, h31.2, h23.1, h23.2, h32.1,
    h32.2, h33.1, h33.2, h03, h12, h21, h30, BitVec.or_zero]

private theorem carry_cost (a b : Word) :
    (a + b).toNat + 2^64 * (carry a b).toNat = a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [carry, maskOf_getLsbD_zero, decide_eq_true_eq, BitVec.toNat_add, Nat.reducePow] at *
  split <;> simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] <;> omega

private theorem add_bound (a b : Word) : (a + b).toNat ≤ a.toNat + b.toNat := by
  rw [BitVec.toNat_add]
  exact Nat.mod_le _ _

private theorem carry_clear (a b : Word) (h : a.toNat + b.toNat < 2^64) : carry a b = 0#64 := by
  have := carry_cost a b
  apply BitVec.eq_of_toNat_eq
  change (carry a b).toNat = 0
  omega

private theorem bits_bound (a b c d e : Word) :
    (a + b + (c + d + e)).toNat ≤ a.toNat + b.toNat + c.toNat + d.toNat + e.toNat := by
  have := add_bound a b
  have := add_bound c d
  have := add_bound (c+d) e
  have := add_bound (a+b) (c+d+e)
  omega

-- Drop the two output digits as soon as their columns have been paid.
set_option maxHeartbeats 400000 in
private theorem column_bound (a b c d e u v w : Word) :
    let m := carry a b + carry (a+b) c
    let k := d + e + m
    let bits := (carry d e + carry (d+e) m) + (carry k u + carry (k+u) v + carry (k+u+v) w)
    2^128 * bits.toNat ≤ a.toNat + b.toNat + c.toNat +
      2^64 * (d.toNat + e.toNat + u.toNat + v.toNat + w.toNat) := by
  intro m k bits
  have first : 2^64 * m.toNat ≤ a.toNat + b.toNat + c.toNat := by
    have := carry_cost a b
    have := carry_cost (a+b) c
    have h : m.toNat ≤ (carry a b).toNat + (carry (a+b) c).toNat := add_bound _ _
    omega
  have second : k.toNat + 2^64 * ((carry d e).toNat + (carry (d+e) m).toNat) =
      d.toNat + e.toNat + m.toNat := by
    have := carry_cost d e
    have := carry_cost (d+e) m
    unfold k
    omega
  have third : 2^64 * ((carry k u).toNat + (carry (k+u) v).toNat + (carry (k+u+v) w).toNat) ≤
      k.toNat + u.toNat + v.toNat + w.toNat := by
    have := carry_cost k u
    have := carry_cost (k+u) v
    have := carry_cost (k+u+v) w
    omega
  have bound := bits_bound (carry d e) (carry (d+e) m) (carry k u) (carry (k+u) v) (carry (k+u+v) w)
  unfold bits
  omega

private theorem final_clear (f h j bits p q r s : Word)
    (fit : f.toNat + h.toNat + j.toNat + bits.toNat + p.toNat + q.toNat + r.toNat + s.toNat < 2^64) :
    let z := f + h + j + bits
    carry f h ||| carry (f+h) j ||| carry (f+h+j) bits |||
      carry z p ||| carry (z+p) q ||| carry (z+p+q) r ||| carry (z+p+q+r) s = 0#64 := by
  intro z
  have := add_bound f h
  have := add_bound (f+h) j
  have hz : z.toNat ≤ (f+h+j).toNat + bits.toNat := add_bound _ _
  have := add_bound z p
  have := add_bound (z+p) q
  have := add_bound (z+p+q) r
  simp only [BitVec.or_eq_zero_iff, and_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply carry_clear <;> omega

private theorem top_bound (x y : Dg) (bits : Word)
    (fit : x.nat * y.nat < 2^256)
    (bound : 2^128 * bits.toNat ≤ (high x.a y.a).toNat + (low x.a y.b).toNat + (low x.b y.a).toNat +
      2^64 * ((high x.a y.b).toNat + (high x.b y.a).toNat + (low x.a y.c).toNat +
        (low x.b y.b).toNat + (low x.c y.a).toNat)) :
    (high x.a y.c).toNat + (high x.b y.b).toNat + (high x.c y.a).toNat + bits.toNat +
      (low x.a y.d).toNat + (low x.b y.c).toNat + (low x.c y.b).toNat + (low x.d y.a).toNat < 2^64 := by
  rw [expand_left] at fit
  simp only [expand_right, ← mul64_split, Nat.reducePow] at fit
  omega

private theorem last_clear (x y : Dg) (fit : x.nat * y.nat < 2^256) : badCarry x y = 0#64 := by
  have h := column_bound (high x.a y.a) (low x.a y.b) (low x.b y.a) (high x.a y.b)
    (high x.b y.a) (low x.a y.c) (low x.b y.b) (low x.c y.a)
  unfold badCarry
  dsimp only at h ⊢
  apply final_clear
  exact top_bound x y _ fit h

set_option maxRecDepth 8192 in
/-- Every pair of fitting inputs clears both gates, independently of the
reply to the final allocation. Only the initial fuel test can fail. -/
theorem mul256_fits (a b fuel : Word) (x y : Dg) (rs : List Reply)
    (fit : x.nat * y.nat < 2^256) :
    (evalSrc mul256Src a b fuel (x.words ++ y.words) rs).status =
      if fuel.toNat < 1 then 1#64 else 0#64 := by
  have h := probe_sound gateA_checked a b fuel x y rs
  have k := probe_sound gateB_checked a b fuel x y rs
  refine (eval_status mul256Src a b fuel x y rs).trans ?_
  exact finish (start mul256Src a b fuel x y rs) mul256Src.ops firstOps nextOps
    (if fuel.toNat < 1 then 1#64 else 0#64) cut_ops
    (h.1.trans ((gateA_val a b x y).trans (congrArg condition (first_clear x y fit))))
    (k.1.trans ((gateB_val a b x y).trans (congrArg condition (last_clear x y fit)))) k.2

private theorem eight_words (cs : List Word) (hlen : cs.length = 8) :
    (dgAt cs 0).words ++ (dgAt cs 4).words = cs := by
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | rfl | simp at hlen

/-- Status of every region 20 record. A funded call traps exactly on overflow. -/
theorem mul256_status {mem : Heap} {sponge : SpongeRel} {r : SRec}
    (sem : BookSem agileBook mem sponge r) (hr : r.region = BitVec.ofNat 64 mul256Id) :
    r.status = if r.fuelIn.toNat < 1 then 1#64 else
      if (dgAt r.carry 0).nat * (dgAt r.carry 4).nat < 2^256 then 0#64 else 2#64 := by
  by_cases fit : (dgAt r.carry 0).nat * (dgAt r.carry 4).nat < 2^256
  · rw [ite_eq_left fit]
    cases sem with
    | mk r calls run _ =>
      obtain ⟨src, hs, hid, len, rs, _, _, st, _⟩ := run
      have eq := agile_lookup mul256Id mul256Src rfl src hs (hid.trans hr)
      subst src
      have h := mul256_fits r.arg0 r.arg1 r.fuelIn _ _ rs fit
      rw [eight_words _ len, st] at h
      exact h
  · rw [ite_eq_right fit]
    exact mul256_overflow_status sem hr (Nat.le_of_not_lt fit)

/-- Reject a claimed arithmetic trap on a product that fits, even with no fuel. -/
#tooth mul_no_false_trap : ∀ {mem : Heap} {sponge : SpongeRel} {r : SRec},
    r.region = 20#64 → (dgAt r.carry 0).nat * (dgAt r.carry 4).nat < 2^256 →
    r.status = 2#64 → ¬ BookSem agileBook mem sponge r := by
  intro mem sponge r region fit trap sem
  have h := mul256_status sem region
  rw [trap, ite_eq_left fit] at h
  split at h <;> exact absurd h (by decide)

-- At the first overflowing square, an empty budget takes priority over the trap.
#guard (evalSrc mul256Src 0#64 0#64 0#64
  ((dgOf (2^128)).words ++ (dgOf (2^128)).words) []) == ⟨0#64, 0#64, 1#64, []⟩
#guard (evalSrc mul256Src 0#64 0#64 1#64
  ((dgOf (2^128)).words ++ (dgOf (2^128)).words) []) == ⟨0#64, 0#64, 2#64, []⟩

#assert_std_axioms mul256_fits mul256_status mul_no_false_trap

end PanZk.Zkvm.SolanaSquared.Agile
