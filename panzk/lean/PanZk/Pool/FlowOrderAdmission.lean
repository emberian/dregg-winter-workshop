-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowSelfSettle
import PanZk.Pool.FlowReserve

/-!
# An order of a flow curve is the one it encrypts

An order that nobody but its owner reads is summed as a ciphertext and settled from its escrow note (`FlowSelfSettle`). `admitCircuit` ties the two: the
order in the note is funded, and it satisfies linear equations modulo the two primes together with the short words of its encryption.
The statement also binds the third output used to pay for clearing on accounts with a reserve. It has the escrow commitment as its
tag and the same private owner and salt. The output commits to zero for a sale, so neither the side nor the fee is public.

**The equations are drawn after the short words are fixed.** `chain` is a digest of the words, which are blinded, and the note fixes the order
(`Order.note_inj`). Whoever checks draws a random combination of the ciphertext's coefficient equations from the digest, the note and the ciphertext,
and hands the circuit its coefficients (`Equation`). So no transform is in the circuit: an equation is one inner product.

**Over the integers.** A coefficient is two limbs of 31 bits, a short word has at most 19, and `equation_of_limbs` joins the limbs by two carries. No
word is reduced in the circuit.

* `admitCircuit_sound`: what a satisfying trace says (`Admitted`).
* `chain_inj`: one digest, one list of short words, or two of the hashed blocks collide.
-/

namespace PanZk.Pool.FlowOrderAdmission

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Pool.PoolSpend (hash32Lo poolDomain SpongeQuery TraceCollision TraceCollision.pair TraceCollision.mono)
open PanZk.Pool.Pool5Spend (note5Tag note5Words note5Commit)
open PanZk.Pool.CoReceiptFill (selectMaskVec selectMaskVec_sound turboShake1Block32_eq_hash32Lo)
open PanZk.Pool.SwapClear (Word)
open PanZk.Pool.FlowKeeperSettle

set_option autoImplicit false

/-! ## The digest of the short words -/

/-- `"DRGFADM"`. -/
def chainTag : List UInt8 := [0x44, 0x52, 0x47, 0x46, 0x41, 0x44, 0x4D]

def chain : List Word → List (List Word) → List Word
  | s, [] => s
  | s, b :: l => chain (hash32Lo chainTag (s ++ b)) l

def chainQueries : List Word → List (List Word) → List SpongeQuery
  | _, [] => []
  | s, b :: l => (chainTag, s ++ b) :: chainQueries (hash32Lo chainTag (s ++ b)) l

/-- **One digest, one list of blocks**, or two of the hashed blocks collide. -/
theorem chain_inj : ∀ {l l' : List (List Word)} {s s' : List Word}, l.length = l'.length → s.length = 4 → s'.length = 4 →
    (∀ b ∈ l, b.length = 12) → (∀ b ∈ l', b.length = 12) → chain s l = chain s' l' →
    (s = s' ∧ l = l') ∨ TraceCollision (chainQueries s l ++ chainQueries s' l')
  | [], [], _, _, _, _, _, _, _, h => .inl ⟨h, rfl⟩
  | b :: l, b' :: l', s, s', len, hs, hs', hl, hl', h => by
    have hb := hl b List.mem_cons_self
    have hb' := hl' b' List.mem_cons_self
    rcases chain_inj (Nat.succ.inj len) rfl rfl (fun x m => hl x (List.mem_cons_of_mem _ m)) (fun x m => hl' x (List.mem_cons_of_mem _ m)) h with ⟨e, el⟩ | t
    · by_cases same : s ++ b = s' ++ b'
      · obtain ⟨e₁, e₂⟩ := List.append_inj same (hs.trans hs'.symm)
        exact .inl ⟨e₁, by rw [e₂, el]⟩
      · have tl : chainTag.length = 7 := rfl
        refine .inr ((TraceCollision.pair (tag := chainTag) (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) same e).mono
          fun q hq => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp [chainQueries]
    · refine .inr (t.mono fun q hq => ?_)
      simp only [chainQueries, List.mem_append, List.mem_cons] at hq ⊢
      rcases hq with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h)

def chainM : WVec 4 → List (WVec 12) → SlabM (WVec 4)
  | s, [] => pure s
  | s, b :: l => do
    let s' ← turboShake1BlockW chainTag (s ++w b) poolDomain
    chainM s' l

theorem chainM_pub : ∀ (l : List (WVec 12)) (s : WVec 4) (st : SlabSt), ((chainM s l).run st).2.pubIoRev = st.pubIoRev
  | [], _, _ => rfl
  | b :: l, s, st => by simp [chainM, chainM_pub l]

theorem chainM_sound (w : Nat → Word) : ∀ (l : List (WVec 12)) (s : WVec 4),
    SlabSound w (chainM s l) (fun d => d.vals w = chain (s.vals w) (l.map fun b => b.vals w))
  | [], s => SlabSound.pure w _ rfl
  | b :: l, s => by
    unfold chainM
    apply (turboShake1BlockW_sound w chainTag _ poolDomain).step; intro s' h
    refine (chainM_sound w l s').weaken fun d hd => ?_
    rw [hd, h, WVec.vals_append, turboShake1Block32_eq_hash32Lo]
    rfl

def allocBlocks : Nat → SlabM (List (WVec 12))
  | 0 => pure []
  | n + 1 => do
    let b ← allocPrivVec 12
    let l ← allocBlocks n
    return b :: l

theorem allocBlocks_pub : ∀ (n : Nat) (st : SlabSt), ((allocBlocks n).run st).2.pubIoRev = st.pubIoRev
  | 0, _ => rfl
  | n + 1, st => by simp [allocBlocks, allocBlocks_pub n]

theorem allocBlocks_sound (w : Nat → Word) : ∀ n, SlabSound w (allocBlocks n) (fun l => l.length = n)
  | 0 => SlabSound.pure w _ rfl
  | n + 1 => by
    unfold allocBlocks
    apply (allocPrivVec_sound w 12).step; intro b _
    apply (allocBlocks_sound w n).step; intro l h
    exact SlabSound.pure w _ (by simp [h])

/-! ## The short words -/

/-- Where a short word is: the word it is in, how far up, and the mask of its width. -/
structure Cut where
  word : Nat
  up : UInt8
  mask : Word

def Cut.of (ws : List Word) (c : Cut) : Word := (SlabShiftOp.srl c.up).eval (ws.getD c.word 0#64) &&& c.mask

theorem Cut.of_le (ws : List Word) (c : Cut) : (c.of ws).toNat ≤ c.mask.toNat := by
  unfold Cut.of; rw [BitVec.toNat_and]; exact Nat.and_le_right

/-- `n` short words of `bits` each, `per` to a word, from the word `base`. -/
def cutsFrom (base bits per n : Nat) : List Cut :=
  (List.range n).map fun k => ⟨base + k / per, UInt8.ofNat (bits * (k % per)), BitVec.ofNat 64 (2 ^ bits - 1)⟩

/-- The randomness, 25 polynomials (`6,400` coefficients, each with 8 added, 16 per word in words `0..399`);
what is left of the first 25 parts of the ciphertext (`6,400` coefficients with `2^16` added, 3 per word in words `400..2533`);
and what is left of the last (`256` coefficients with `2^18` added, 3 per word in words `2534..2619`). -/
def cuts : List Cut := cutsFrom 0 4 16 6400 ++ cutsFrom 400 17 3 6400 ++ cutsFrom 2534 19 3 256

/-- Blocks of the digest: 2,620 words that are cut, and twenty that blind them (`220 * 12 = 2,640`). -/
def blocks : Nat := 220

def cutsM (ws : Array WWord) (zero : WWord) : List Cut → SlabM (List WWord)
  | [] => pure []
  | c :: l => do
    let x ← allocPrivWord
    emitRow ⟨(ws.getD c.word zero).shift (.srl c.up), SlabLin.const c.mask, x.lin⟩
    let r ← cutsM ws zero l
    return x :: r

theorem cutsM_pub (ws : Array WWord) (zero : WWord) : ∀ (l : List Cut) (st : SlabSt), ((cutsM ws zero l).run st).2.pubIoRev = st.pubIoRev
  | [], _ => rfl
  | c :: l, st => by simp [cutsM, cutsM_pub ws zero l]

def vals (w : Nat → Word) (l : List WWord) : List Word := l.map fun x => x.val w
def nats (l : List Word) : List Nat := l.map BitVec.toNat

theorem getD_vals (w : Nat → Word) (zero : WWord) (hz : zero.val w = 0#64) : ∀ (l : List WWord) (i : Nat),
    (l.getD i zero).val w = (vals w l).getD i 0#64
  | [], i => by simpa [vals] using hz
  | x :: l, 0 => rfl
  | x :: l, i + 1 => by simpa [vals] using getD_vals w zero hz l i

theorem cutsM_sound (w : Nat → Word) (ws : List WWord) (zero : WWord) (hz : zero.val w = 0#64) : ∀ l : List Cut,
    SlabSound w (cutsM ws.toArray zero l) (fun r => vals w r = l.map (Cut.of (vals w ws)))
  | [] => SlabSound.pure w _ rfl
  | c :: l => by
    unfold cutsM
    apply (allocPrivWord_sound w).step; intro x _
    apply (emitRow_sound w _).step; intro _ h
    apply (cutsM_sound w ws zero hz l).step; intro r hr
    apply SlabSound.pure
    rw [SlabAndRow.Sat, BitVec.xor_eq_zero_iff, WWord.eval_lin, WWord.eval_shift, eval_const, Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD, getD_vals w zero hz] at h
    show x.val w :: vals w r = _
    rw [hr, ← h]; rfl

/-! ## Inner products -/

def dot : List Nat → List Nat → Nat
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0

/-- One wire per product, in coefficient order. -/
def productsM : List WWord → List WWord → SlabM (List WWord)
  | a :: l, b :: m => do
    let p ← mulW a b
    let ps ← productsM l m
    return p :: ps
  | _, _ => pure []

theorem productsM_pub : ∀ (l m : List WWord) (st : SlabSt), ((productsM l m).run st).2.pubIoRev = st.pubIoRev
  | a :: l, b :: m, st => by simp [productsM, productsM_pub l m]
  | [], _, _ => by simp [productsM]
  | _ :: _, [], _ => by simp [productsM]

theorem productsM_sound (w : Nat → Word) : ∀ (l m : List WWord),
    SlabSound w (productsM l m) (fun ps => ps.length ≤ m.length ∧
      (nats (vals w ps)).sum = dot (nats (vals w l)) (nats (vals w m)))
  | a :: l, b :: m => by
    unfold productsM
    apply (mulW_sound w a b).step; intro p hp
    apply (productsM_sound w l m).step; intro ps h
    apply SlabSound.pure
    refine ⟨Nat.succ_le_succ h.1, ?_⟩
    simp only [nats, vals, List.map_cons, List.sum_cons, dot, hp]
    exact congrArg (_ + ·) h.2
  | [], m => by simp only [productsM]; exact SlabSound.pure w _ (by simp [nats, vals, dot])
  | _ :: _, [] => by simp only [productsM]; exact SlabSound.pure w _ (by simp [nats, vals, dot])

/-- A level of the addition tree. An unpaired last word passes through unchanged. -/
def pairAddM : List WWord → SlabM (List WWord)
  | a :: b :: ps => do
    let s ← addNoOverflowW a b
    let ss ← pairAddM ps
    return s :: ss
  | ps => pure ps

theorem pairAddM_pub : ∀ (ps : List WWord) (st : SlabSt), ((pairAddM ps).run st).2.pubIoRev = st.pubIoRev
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: ps, st => by simp [pairAddM, pairAddM_pub ps]

theorem pairAddM_sound (w : Nat → Word) : ∀ ps, SlabSound w (pairAddM ps) (fun ss =>
    2 * ss.length ≤ ps.length + 1 ∧ (nats (vals w ss)).sum = (nats (vals w ps)).sum)
  | [] => SlabSound.pure w _ ⟨by decide, rfl⟩
  | [_] => SlabSound.pure w _ ⟨by simp, rfl⟩
  | a :: b :: ps => by
    unfold pairAddM
    apply (addNoOverflowW_sound w a b).step; intro s hs
    apply (pairAddM_sound w ps).step; intro ss h
    apply SlabSound.pure
    constructor
    · simp only [List.length_cons]; omega
    · simp only [nats, vals, List.map_cons, List.sum_cons, ← hs, Nat.add_assoc]
      exact congrArg (_ + ·) (congrArg (_ + ·) h.2)

def treeSumM (zero : WWord) : Nat → List WWord → SlabM WWord
  | _, [] => pure zero
  | _, [r] => pure r
  | 0, _ :: _ :: _ => pure zero -- unreachable under the size bound below
  | d + 1, a :: b :: ps => do
    let ss ← pairAddM (a :: b :: ps)
    treeSumM zero d ss

theorem treeSumM_pub (zero : WWord) : ∀ (d : Nat) (ps : List WWord) (st : SlabSt),
    ((treeSumM zero d ps).run st).2.pubIoRev = st.pubIoRev
  | _, [], _ => by simp [treeSumM]
  | _, [_], _ => by simp [treeSumM]
  | 0, _ :: _ :: _, _ => rfl
  | d + 1, a :: b :: ps, st => by simp [treeSumM, treeSumM_pub zero d, pairAddM_pub]

theorem treeSumM_sound (w : Nat → Word) (zero : WWord) (hz : zero.val w = 0#64) :
    ∀ d ps, ps.length ≤ 2 ^ d → SlabSound w (treeSumM zero d ps) (fun r => (r.val w).toNat = (nats (vals w ps)).sum)
  | _, [], _ => by simp only [treeSumM]; exact SlabSound.pure w _ (by simp [hz, nats, vals])
  | _, [r], _ => by simp only [treeSumM]; exact SlabSound.pure w _ (by simp [nats, vals])
  | 0, _ :: _ :: _, h => by simp at h
  | d + 1, a :: b :: ps, h => by
    unfold treeSumM
    apply (pairAddM_sound w _).step; intro ss hs
    rw [Nat.pow_succ] at h
    exact (treeSumM_sound w zero hz d ss (by omega)).weaken fun _ hr => hr.trans hs.2

/-- The two coefficient vectors of each equation have 13,056 entries, hence fourteen levels suffice. -/
def dotM (l m : List WWord) (zero : WWord) : SlabM WWord := do
  let ps ← productsM l m
  treeSumM zero 14 ps

theorem dotM_pub (l m : List WWord) (zero : WWord) (st : SlabSt) :
    ((dotM l m zero).run st).2.pubIoRev = st.pubIoRev := by simp [dotM, treeSumM_pub, productsM_pub]

theorem dotM_sound (w : Nat → Word) (l m : List WWord) (zero : WWord) (hz : zero.val w = 0#64) (hm : m.length ≤ 2 ^ 14) :
    SlabSound w (dotM l m zero) (fun r => (r.val w).toNat = dot (nats (vals w l)) (nats (vals w m))) := by
  unfold dotM
  apply (productsM_sound w l m).step; intro ps h
  exact (treeSumM_sound w zero hz 14 ps (Nat.le_trans h.1 hm)).weaken fun _ hr => hr.trans h.2

/-! ## An entry of a table -/

/-- The number with these digits, the highest first. -/
def ofBits : List Bool → Nat
  | [] => 0
  | b :: l => (if b then 2 ^ l.length else 0) + ofBits l

theorem ofBits_lt : ∀ l : List Bool, ofBits l < 2 ^ l.length
  | [] => by simp [ofBits]
  | b :: l => by
    have := ofBits_lt l
    simp only [ofBits, List.length_cons, Nat.pow_succ]
    split <;> omega

def pickM (zero : WWord) : List WWord → List WWord → SlabM WWord
  | [], t => pure (t.getD 0 zero)
  | b :: bs, t => do
    let lo ← pickM zero bs (t.take (2 ^ bs.length))
    let hi ← pickM zero bs (t.drop (2 ^ bs.length))
    selectMaskW b hi lo

theorem pickM_pub (zero : WWord) : ∀ (bs t : List WWord) (st : SlabSt), ((pickM zero bs t).run st).2.pubIoRev = st.pubIoRev
  | [], _, _ => rfl
  | b :: bs, t, st => by simp [pickM, pickM_pub zero bs]

theorem pickM_sound (w : Nat → Word) (zero : WWord) : ∀ (bs t : List WWord) (gs : List Bool), vals w bs = gs.map maskOf →
    SlabSound w (pickM zero bs t) (fun r => r.val w = (t.getD (ofBits gs) zero).val w)
  | [], t, gs, h => by
    obtain rfl : gs = [] := by simpa [vals] using h.symm
    exact SlabSound.pure w _ rfl
  | b :: bs, t, [], h => by simp [vals] at h
  | b :: bs, t, g :: gs, h => by
    simp only [vals, List.map_cons, List.cons.injEq] at h
    obtain ⟨hb, h⟩ := h
    have len : bs.length = gs.length := by simpa using congrArg List.length h
    have lt := ofBits_lt gs
    unfold pickM
    apply (pickM_sound w zero bs _ gs h).step; intro lo hlo
    apply (pickM_sound w zero bs _ gs h).step; intro hi hhi
    refine (selectMaskW_sound w b hi lo).weaken fun r ⟨_, r₁, r₀⟩ => ?_
    cases g with
    | false =>
      rw [r₀ hb, hlo]
      simp only [ofBits, List.getD_eq_getElem?_getD, List.getElem?_take, len, Bool.false_eq_true, ite_false, Nat.zero_add]
      rw [ite_eq_left lt]
    | true =>
      rw [r₁ hb, hhi]
      simp only [ofBits, List.getD_eq_getElem?_getD, List.getElem?_drop, len, ite_true]

def bitsM : Nat → SlabM (List WWord)
  | 0 => pure []
  | n + 1 => do
    let b ← allocPrivWord
    assertBoolW b
    let l ← bitsM n
    return b :: l

theorem bitsM_pub : ∀ (n : Nat) (st : SlabSt), ((bitsM n).run st).2.pubIoRev = st.pubIoRev
  | 0, _ => rfl
  | n + 1, st => by simp [bitsM, bitsM_pub n]

theorem bitsM_sound (w : Nat → Word) : ∀ n, SlabSound w (bitsM n) (fun l => ∃ gs : List Bool, gs.length = n ∧ vals w l = gs.map maskOf)
  | 0 => SlabSound.pure w _ ⟨[], rfl, rfl⟩
  | n + 1 => by
    unfold bitsM
    apply (allocPrivWord_sound w).step; intro b _
    apply (assertBoolW_sound w b).step; intro _ hb
    apply (bitsM_sound w n).step; intro l ⟨gs, len, h⟩
    apply SlabSound.pure
    rcases hb with hb | hb
    · exact ⟨false :: gs, by simp [len], by show b.val w :: vals w l = _; rw [hb, h]; rfl⟩
    · exact ⟨true :: gs, by simp [len], by show b.val w :: vals w l = _; rw [hb, h]; rfl⟩

def litW (n : Nat) : SlabM WWord := do
  let x ← allocPrivWord
  assertEqConstW x (BitVec.ofNat 64 n)
  return x

@[simp] theorem litW_pub (n : Nat) (st : SlabSt) : ((litW n).run st).2.pubIoRev = st.pubIoRev := by simp [litW]

theorem litW_sound (w : Nat → Word) (n : Nat) (h : n < 2 ^ 64) : SlabSound w (litW n) (fun x => (x.val w).toNat = n) := by
  unfold litW
  apply (allocPrivWord_sound w).step; intro x _
  apply (assertEqConstW_sound w x _).step; intro _ e
  exact SlabSound.pure w _ (by rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h])

/-- The number whose digits are the masks. -/
def weighM (zero : WWord) : List WWord → SlabM WWord
  | [] => pure zero
  | b :: l => do
    let c ← litW (2 ^ l.length)
    let x ← selectMaskW b c zero
    let r ← weighM zero l
    addNoOverflowW x r

theorem weighM_pub (zero : WWord) : ∀ (l : List WWord) (st : SlabSt), ((weighM zero l).run st).2.pubIoRev = st.pubIoRev
  | [], _ => rfl
  | b :: l, st => by simp [weighM, weighM_pub zero l]

theorem weighM_sound (w : Nat → Word) (zero : WWord) (hz : zero.val w = 0#64) : ∀ (l : List WWord) (gs : List Bool), l.length ≤ 64 →
    vals w l = gs.map maskOf → SlabSound w (weighM zero l) (fun r => (r.val w).toNat = ofBits gs)
  | [], gs, _, h => by
    obtain rfl : gs = [] := by simpa [vals] using h.symm
    exact SlabSound.pure w _ (by rw [hz]; rfl)
  | b :: l, [], _, h => by simp [vals] at h
  | b :: l, g :: gs, hl, h => by
    simp only [vals, List.map_cons, List.cons.injEq] at h
    obtain ⟨hb, h⟩ := h
    have len : l.length = gs.length := by simpa using congrArg List.length h
    simp only [List.length_cons] at hl
    unfold weighM
    apply (litW_sound w _ (Nat.pow_lt_pow_right (by omega) (by omega))).step; intro c hc
    apply (selectMaskW_sound w b c zero).step; intro x ⟨_, x₁, x₀⟩
    apply (weighM_sound w zero hz l gs (by omega) h).step; intro r hr
    refine (addNoOverflowW_sound w x r).weaken fun t ht => ?_
    rw [← ht, hr]
    cases g with
    | false => rw [x₀ hb, hz]; simp [ofBits]
    | true => rw [x₁ hb, hc]; simp [ofBits, len]

/-! ## An equation -/

def limb : Nat := 2 ^ 31

/-- A combination of the ciphertext's equations: the short words' coefficients, those of a lot at each place of the schedule, and the right side, in
limbs. -/
structure Equation where
  lo : List Word
  hi : List Word
  lotLo : List Word
  lotHi : List Word
  sideLo : Word
  sideHi : Word

def Equation.words (e : Equation) : List Word := e.lo ++ e.hi ++ e.lotLo ++ e.lotHi ++ [e.sideLo, e.sideHi]

/-- What the equation has on the left, of the short words `xs` and an order of `qty` lots at the place `at_`. -/
def Equation.left (e : Equation) (xs : List Nat) (at_ qty : Nat) : Nat :=
  dot xs (nats e.lo) + limb * dot xs (nats e.hi) +
    ((e.lotLo.getD at_ 0#64).toNat + limb * (e.lotHi.getD at_ 0#64).toNat) * qty

def Equation.right (e : Equation) : Nat := e.sideLo.toNat + limb * e.sideHi.toNat

def Equation.Holds (q : Nat) (e : Equation) (xs : List Nat) (at_ qty : Nat) : Prop := e.left xs at_ qty % q = e.right % q

/-- Two sums in limbs that differ by carries are one number. -/
theorem equation_of_limbs {a b c d x y k : Nat} (h : a + k * x = c + k * y) (h' : b + y = d + x) : a + k * b = c + k * d := by
  have := congrArg (k * ·) h'
  simp only [Nat.mul_add] at this
  omega

structure EqWires where
  lo : WVec 13056
  hi : WVec 13056
  lotLo : WVec 256
  lotHi : WVec 256
  sideLo : WWord
  sideHi : WWord

def EqWires.read (e : EqWires) (w : Nat → Word) : Equation :=
  ⟨e.lo.vals w, e.hi.vals w, e.lotLo.vals w, e.lotHi.vals w, e.sideLo.val w, e.sideHi.val w⟩

def equationM (zero : WWord) (q : Nat) (e : EqWires) (xs bs : List WWord) (qty : WWord) : SlabM Unit := do
  let sLo ← dotM xs e.lo.words zero
  let sHi ← dotM xs e.hi.words zero
  let gLo ← pickM zero bs e.lotLo.words
  let gHi ← pickM zero bs e.lotHi.words
  let mLo ← mulW gLo qty
  let mHi ← mulW gHi qty
  let lLo ← addNoOverflowW sLo mLo
  let lHi ← addNoOverflowW sHi mHi
  let times ← allocPrivWord
  let qLo ← litW (q % limb)
  let qHi ← litW (q / limb)
  let nLo ← mulW qLo times
  let nHi ← mulW qHi times
  let rLo ← addNoOverflowW e.sideLo nLo
  let rHi ← addNoOverflowW e.sideHi nHi
  let x ← allocPrivWord
  let y ← allocPrivWord
  let k ← litW limb
  let kx ← mulW k x
  let ky ← mulW k y
  let a ← addNoOverflowW lLo kx
  let b ← addNoOverflowW rLo ky
  assertEqW a b
  let c ← addNoOverflowW lHi y
  let d ← addNoOverflowW rHi x
  assertEqW c d

@[simp] theorem equationM_pub (zero : WWord) (q : Nat) (e : EqWires) (xs bs : List WWord) (qty : WWord) (st : SlabSt) :
    ((equationM zero q e xs bs qty).run st).2.pubIoRev = st.pubIoRev := by simp [equationM, dotM_pub, pickM_pub]

theorem equationM_sound (w : Nat → Word) (zero : WWord) (hz : zero.val w = 0#64) {q : Nat} (hq : q < 2 ^ 64) (e : EqWires) (xs bs : List WWord)
    (qty : WWord) (gs : List Bool) (hb : vals w bs = gs.map maskOf) :
    SlabSound w (equationM zero q e xs bs qty) (fun _ => (e.read w).Holds q (nats (vals w xs)) (ofBits gs) (qty.val w).toNat) := by
  unfold equationM
  apply (dotM_sound w xs e.lo.words zero hz (by rw [e.lo.len_eq]; decide)).step; intro sLo h₁
  apply (dotM_sound w xs e.hi.words zero hz (by rw [e.hi.len_eq]; decide)).step; intro sHi h₂
  apply (pickM_sound w zero bs _ gs hb).step; intro gLo h₃
  apply (pickM_sound w zero bs _ gs hb).step; intro gHi h₄
  apply (mulW_sound w gLo qty).step; intro mLo h₅
  apply (mulW_sound w gHi qty).step; intro mHi h₆
  apply (addNoOverflowW_sound w sLo mLo).step; intro lLo h₇
  apply (addNoOverflowW_sound w sHi mHi).step; intro lHi h₈
  apply (allocPrivWord_sound w).step; intro times _
  apply (litW_sound w _ (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hq)).step; intro qLo h₉
  apply (litW_sound w _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hq)).step; intro qHi h₁₀
  apply (mulW_sound w qLo times).step; intro nLo h₁₁
  apply (mulW_sound w qHi times).step; intro nHi h₁₂
  apply (addNoOverflowW_sound w e.sideLo nLo).step; intro rLo h₁₃
  apply (addNoOverflowW_sound w e.sideHi nHi).step; intro rHi h₁₄
  apply (allocPrivWord_sound w).step; intro x _
  apply (allocPrivWord_sound w).step; intro y _
  apply (litW_sound w limb (by decide)).step; intro k h₁₅
  apply (mulW_sound w k x).step; intro kx h₁₆
  apply (mulW_sound w k y).step; intro ky h₁₇
  apply (addNoOverflowW_sound w lLo kx).step; intro a h₁₈
  apply (addNoOverflowW_sound w rLo ky).step; intro b h₁₉
  apply (assertEqW_sound w a b).step; intro _ h₂₀
  apply (addNoOverflowW_sound w lHi y).step; intro c h₂₁
  apply (addNoOverflowW_sound w rHi x).step; intro d h₂₂
  refine (assertEqW_sound w c d).weaken fun _ h₂₃ => ?_
  rw [h₂₀, ← h₁₉, h₁₆, h₁₇, h₁₅] at h₁₈
  rw [h₂₃, ← h₂₂] at h₂₁
  have j := equation_of_limbs h₁₈ h₂₁
  rw [← h₇, ← h₈, ← h₁₃, ← h₁₄, h₅, h₆, h₁₁, h₁₂, h₁, h₂, h₃, h₄, h₉, h₁₀, getD_vals w zero hz, getD_vals w zero hz] at j
  have split_ : q % limb * (times.val w).toNat + limb * (q / limb * (times.val w).toNat) = q * (times.val w).toNat := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]
  have e' : (e.read w).left (nats (vals w xs)) (ofBits gs) (qty.val w).toNat = (e.read w).right + q * (times.val w).toNat := by
    show dot _ (nats (vals w e.lo.words)) + limb * dot _ (nats (vals w e.hi.words)) + (((vals w e.lotLo.words).getD _ 0#64).toNat +
      limb * ((vals w e.lotHi.words).getD _ 0#64).toNat) * _ = (e.sideLo.val w).toNat + limb * (e.sideHi.val w).toNat + _
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at j split_ ⊢
    omega
  unfold Equation.Holds
  rw [e', Nat.add_mul_mod_self_left]

/-! ## The order -/

/-- The prices of a venue, and the most lots of an order. -/
structure Ladder where
  base : Word
  step : Word
  size : Word
  most : Word

/-- What a grain takes of the escrow, at the order's limit. -/
def Ladder.unit (l : Ladder) (o : Order) : Nat := if o.sell then l.size.toNat else l.base.toNat + l.step.toNat * o.tick.toNat

/-- The order's place in a schedule: the 128 ticks of the buyers, then those of the sellers. -/
def place (o : Order) : Nat := (if o.sell then 128 else 0) + o.tick.toNat

/-- **What an accepted admission says**, of short words cut by `cs` from `n` blocks. -/
structure AdmittedOf (cs : List Cut) (n : Nat) (m : Market) (l : Ladder) (cm feeCm digest : List Word) (eqs : List (Nat × Equation)) (o : Order) (bs : List (List Word)) : Prop where
  shaped : o.Shaped
  note : cm = o.note m
  fee : ∃ amount : Word, amount.toNat = FlowReserve.feeOf o ∧
    feeCm = note5Commit (m.pick o.sell) amount o.owner cm o.saltIn
  tick : o.tick.toNat < 128
  some_ : o.qty ≠ 0#64
  most : o.qty.toNat ≤ l.most.toNat
  least : grains * l.unit o ≤ o.collateral.toNat
  funded : o.qty.toNat * o.collateral.toNat ≤ o.amount.toNat
  count : bs.length = n
  sized : ∀ b ∈ bs, b.length = 12
  digest : digest = chain (List.replicate 4 0#64) bs
  each : ∀ e ∈ eqs, e.2.Holds e.1 (nats (cs.map (Cut.of bs.flatten))) (place o) o.qty.toNat

abbrev Admitted := AdmittedOf cuts blocks

structure PubWires where
  venue : WVec 4
  money : WVec 4
  goods : WVec 4
  base : WWord
  step : WWord
  size : WWord
  most : WWord
  cm : WVec 4
  feeCm : WVec 4
  digest : WVec 4

def PubWires.words (p : PubWires) (w : Nat → Word) : List Word :=
  p.venue.vals w ++ p.money.vals w ++ p.goods.vals w ++ [p.base.val w, p.step.val w, p.size.val w, p.most.val w] ++ p.cm.vals w ++ p.feeCm.vals w ++ p.digest.vals w
def PubWires.market (p : PubWires) (w : Nat → Word) : Market := ⟨p.venue.vals w, p.money.vals w, p.goods.vals w⟩
def PubWires.ladder (p : PubWires) (w : Nat → Word) : Ladder := ⟨p.base.val w, p.step.val w, p.size.val w, p.most.val w⟩

def allocPub : SlabM PubWires := do
  let venue ← allocPubVec 4
  let money ← allocPubVec 4
  let goods ← allocPubVec 4
  let base ← allocPubWord
  let step ← allocPubWord
  let size ← allocPubWord
  let most ← allocPubWord
  let cm ← allocPubVec 4
  let feeCm ← allocPubVec 4
  let digest ← allocPubVec 4
  return { venue, money, goods, base, step, size, most, cm, feeCm, digest }

def allocEq : SlabM EqWires := do
  let lo ← allocPubVec 13056
  let hi ← allocPubVec 13056
  let lotLo ← allocPubVec 256
  let lotHi ← allocPubVec 256
  let sideLo ← allocPubWord
  let sideHi ← allocPubWord
  return { lo, hi, lotLo, lotHi, sideLo, sideHi }

def allocEqs : List Nat → SlabM (List (Nat × EqWires))
  | [] => pure []
  | q :: l => do
    let e ← allocEq
    let r ← allocEqs l
    return (q, e) :: r

def equationsM (zero : WWord) (xs bs : List WWord) (qty : WWord) : List (Nat × EqWires) → SlabM Unit
  | [] => pure ()
  | e :: l => do
    equationM zero e.1 e.2 xs bs qty
    equationsM zero xs bs qty l

theorem equationsM_pub (zero : WWord) (xs bs : List WWord) (qty : WWord) : ∀ (l : List (Nat × EqWires)) (st : SlabSt),
    ((equationsM zero xs bs qty l).run st).2.pubIoRev = st.pubIoRev
  | [], _ => rfl
  | e :: l, st => by simp [equationsM, equationsM_pub zero xs bs qty l]

theorem equationsM_sound (w : Nat → Word) (zero : WWord) (hz : zero.val w = 0#64) (xs bs : List WWord) (qty : WWord) (gs : List Bool)
    (hb : vals w bs = gs.map maskOf) : ∀ l : List (Nat × EqWires), (∀ e ∈ l, e.1 < 2 ^ 64) → SlabSound w (equationsM zero xs bs qty l)
      (fun _ => ∀ e ∈ l, (e.2.read w).Holds e.1 (nats (vals w xs)) (ofBits gs) (qty.val w).toNat)
  | [], _ => SlabSound.pure w _ fun _ h => absurd h (by simp)
  | e :: l, hq => by
    unfold equationsM
    apply (equationM_sound w zero hz (hq e List.mem_cons_self) e.2 xs bs qty gs hb).step; intro _ h
    refine (equationsM_sound w zero hz xs bs qty gs hb l fun x m => hq x (List.mem_cons_of_mem _ m)).weaken fun _ h' x m => ?_
    rcases List.mem_cons.1 m with rfl | m
    · exact h
    · exact h' x m

/-- The order's words, and its side as a mask. -/
structure OrderWires where
  zero : WWord
  none4 : WVec 4
  sell : WWord
  ticks : List WWord
  qty : WWord

/-- The order: its note, and that its escrow pays for it. -/
def orderM (p : PubWires) : SlabM OrderWires := do
  let zero ← litW 0
  let none4 ← allocPrivVec 4
  assertZeroVec none4
  let sell ← allocPrivWord
  assertBoolW sell
  let ticks ← bitsM 7
  let tick ← weighM zero ticks
  let qty ← allocPrivWord
  assertNonZeroW qty
  assertLeW qty p.most
  let amount ← allocPrivWord
  let collateral ← allocPrivWord
  let owner ← allocPrivVec 4
  let saltIn ← allocPrivVec 3
  let moneyOwner ← allocPrivVec 4
  let goodsOwner ← allocPrivVec 4
  let saltOut ← allocPrivVec 3
  let steps ← mulW p.step tick
  let price ← addNoOverflowW p.base steps
  let unit ← selectMaskW sell p.size price
  let full ← litW grains
  let least ← mulW full unit
  assertLeW least collateral
  let need ← mulW qty collateral
  assertLeW need amount
  let asset ← selectMaskVec sell p.goods p.money
  let terms ← turboShake1BlockW termsTagBytes
    (moneyOwner ++w goodsOwner ++w saltOut ++w WVec.ofSingle sell ++w WVec.ofSingle tick ++w WVec.ofSingle qty) poolDomain
  let tag ← turboShake1BlockW flowTagBytes (p.venue ++w terms ++w WVec.ofSingle collateral) poolDomain
  let cm ← turboShake1BlockW note5Tag (asset ++w WVec.ofSingle amount ++w owner ++w tag ++w saltIn) poolDomain
  assertEqVec p.cm cm
  let rate ← litW FlowReserve.clearingFee
  let buyLots ← selectMaskW sell zero qty
  let fee ← mulW buyLots rate
  let feeCm ← turboShake1BlockW note5Tag (asset ++w WVec.ofSingle fee ++w owner ++w p.cm ++w saltIn) poolDomain
  assertEqVec p.feeCm feeCm
  return { zero, none4, sell, ticks, qty }

@[simp] theorem orderM_pub (p : PubWires) (st : SlabSt) : ((orderM p).run st).2.pubIoRev = st.pubIoRev := by simp [orderM, bitsM_pub, weighM_pub]

/-- What `orderM` says. -/
structure OrderOk (w : Nat → Word) (m : Market) (l : Ladder) (cm feeCm : List Word) (x : OrderWires) (o : Order) (gs : List Bool) : Prop where
  shaped : o.Shaped
  note : cm = o.note m
  fee : ∃ amount : Word, amount.toNat = FlowReserve.feeOf o ∧
    feeCm = note5Commit (m.pick o.sell) amount o.owner cm o.saltIn
  tick : o.tick.toNat = ofBits gs
  some_ : o.qty ≠ 0#64
  most : o.qty.toNat ≤ l.most.toNat
  least : grains * l.unit o ≤ o.collateral.toNat
  funded : o.qty.toNat * o.collateral.toNat ≤ o.amount.toNat
  len : gs.length = 7
  zero : x.zero.val w = 0#64
  none4 : x.none4.vals w = List.replicate 4 0#64
  sell : x.sell.val w = maskOf o.sell
  ticks : vals w x.ticks = gs.map maskOf
  qty : x.qty.val w = o.qty

theorem orderM_sound (w : Nat → Word) (p : PubWires) :
    SlabSound w (orderM p) (fun x => ∃ o gs, OrderOk w (p.market w) (p.ladder w) (p.cm.vals w) (p.feeCm.vals w) x o gs) := by
  unfold orderM
  apply (litW_sound w 0 (by decide)).step; intro zero hz
  have hz : zero.val w = 0#64 := BitVec.eq_of_toNat_eq hz
  apply (allocPrivVec_sound w 4).step; intro none4 _
  apply (assertZeroVec_sound w none4).step; intro _ hn
  apply (allocPrivWord_sound w).step; intro sell _
  apply (assertBoolW_sound w sell).step; intro _ hs
  apply (bitsM_sound w 7).step; intro ticks ⟨gs, len, ht⟩
  have tl : ticks.length = 7 := by simpa [vals, len] using congrArg List.length ht
  apply (weighM_sound w zero hz ticks gs (by omega) ht).step; intro tick htick
  apply (allocPrivWord_sound w).step; intro qty _
  apply (assertNonZeroW_sound w qty).step; intro _ hq
  apply (assertLeW_sound w qty p.most).step; intro _ hmost
  apply (allocPrivWord_sound w).step; intro amount _
  apply (allocPrivWord_sound w).step; intro collateral _
  apply (allocPrivVec_sound w 4).step; intro owner _
  apply (allocPrivVec_sound w 3).step; intro saltIn _
  apply (allocPrivVec_sound w 4).step; intro moneyOwner _
  apply (allocPrivVec_sound w 4).step; intro goodsOwner _
  apply (allocPrivVec_sound w 3).step; intro saltOut _
  apply (mulW_sound w p.step tick).step; intro steps hsteps
  apply (addNoOverflowW_sound w p.base steps).step; intro price hprice
  apply (selectMaskW_sound w sell p.size price).step; intro unit ⟨_, u₁, u₀⟩
  apply (litW_sound w grains (by decide)).step; intro full hfull
  apply (mulW_sound w full unit).step; intro least hleast
  apply (assertLeW_sound w least collateral).step; intro _ hcol
  apply (mulW_sound w qty collateral).step; intro need hneed
  apply (assertLeW_sound w need amount).step; intro _ hamount
  apply (selectMaskVec_sound w sell p.goods p.money).step; intro asset ⟨a₁, a₀⟩
  apply (turboShake1BlockW_sound w termsTagBytes _ poolDomain).step; intro terms hterms
  apply (turboShake1BlockW_sound w flowTagBytes _ poolDomain).step; intro tag htag
  apply (turboShake1BlockW_sound w note5Tag _ poolDomain).step; intro cm hcm
  apply (assertEqVec_sound w p.cm cm).step; intro _ e
  apply (litW_sound w FlowReserve.clearingFee (by decide)).step; intro rate hr
  apply (selectMaskW_sound w sell zero qty).step; intro lots ⟨_, ly, ln⟩
  apply (mulW_sound w lots rate).step; intro fee hf
  apply (turboShake1BlockW_sound w note5Tag _ poolDomain).step; intro feeCm hfee
  apply (assertEqVec_sound w p.feeCm feeCm).step; intro _ ef
  apply SlabSound.pure
  simp only [WVec.vals_append, WVec.vals_ofSingle, turboShake1Block32_eq_hash32Lo] at hterms htag hcm hfee
  rw [hterms] at htag
  rw [htag] at hcm
  obtain ⟨g, side⟩ : ∃ g, sell.val w = maskOf g := by
    rcases hs with s | s
    · exact ⟨false, s⟩
    · exact ⟨true, s⟩
  have as : asset.vals w = (p.market w).pick g := by
    cases g with
    | false => exact a₀ side
    | true => exact a₁ side
  have un : (unit.val w).toNat = if g then (p.size.val w).toNat else (p.base.val w).toNat + (p.step.val w).toNat * (tick.val w).toNat := by
    cases g with
    | false => rw [u₀ side, ← hprice, hsteps]; rfl
    | true => rw [u₁ side]; rfl
  refine ⟨⟨g, amount.val w, qty.val w, tick.val w, collateral.val w, owner.vals w, saltIn.vals w, moneyOwner.vals w, goodsOwner.vals w, saltOut.vals w⟩, gs,
    ⟨owner.vals_length w, saltIn.vals_length w, moneyOwner.vals_length w, goodsOwner.vals_length w, saltOut.vals_length w⟩,
    ?_, ?_, htick, hq, hmost, ?_, ?_, len, hz, hn, side, ht, rfl⟩
  · rw [e, hcm, as, side]
    simp only [Order.note, Order.flowTag, Order.terms, Order.termWords, note5Commit, note5Words, PubWires.market, List.append_assoc, List.cons_append,
      List.nil_append]
  · refine ⟨fee.val w, ?_, ?_⟩
    · rw [hf, hr]
      cases g with
      | false => rw [ln side]; rfl
      | true => rw [ly side, hz]; rfl
    · rw [ef, hfee, as]
      simp only [note5Commit, note5Words, List.append_assoc, List.cons_append, List.nil_append]
  · rw [hleast, hfull, un] at hcol
    exact hcol
  · rw [hneed] at hamount
    exact hamount

def bodyOf (cs : List Cut) (n : Nat) (p : PubWires) (eqs : List (Nat × EqWires)) : SlabM Unit := do
  let x ← orderM p
  let bs ← allocBlocks n
  let d ← chainM x.none4 bs
  assertEqVec p.digest d
  let wsArr := (bs.flatMap fun b => b.words).toArray
  let xs ← cutsM wsArr x.zero cs
  equationsM x.zero xs (x.sell :: x.ticks) x.qty eqs

theorem bodyOf_pub (cs : List Cut) (n : Nat) (p : PubWires) (eqs : List (Nat × EqWires)) (st : SlabSt) :
    ((bodyOf cs n p eqs).run st).2.pubIoRev = st.pubIoRev := by
  simp [bodyOf, allocBlocks_pub, chainM_pub, cutsM_pub, equationsM_pub]

def readEqs (w : Nat → Word) (l : List (Nat × EqWires)) : List (Nat × Equation) := l.map fun e => (e.1, e.2.read w)

theorem flat_vals (w : Nat → Word) : ∀ l : List (WVec 12), vals w (l.flatMap fun b => b.words) = (l.map fun b => b.vals w).flatten
  | [] => rfl
  | b :: l => by
    rw [List.flatMap_cons, List.map_cons, List.flatten_cons, ← flat_vals w l]
    exact List.map_append

theorem bodyOf_sound (w : Nat → Word) (cs : List Cut) (n : Nat) (p : PubWires) (eqs : List (Nat × EqWires)) (hq : ∀ e ∈ eqs, e.1 < 2 ^ 64) :
    SlabSound w (bodyOf cs n p eqs) (fun _ => ∃ o bs, AdmittedOf cs n (p.market w) (p.ladder w) (p.cm.vals w) (p.feeCm.vals w) (p.digest.vals w) (readEqs w eqs) o bs) := by
  unfold bodyOf
  apply (orderM_sound w p).step; intro x ⟨o, gs, ok⟩
  apply (allocBlocks_sound w n).step; intro bs hbs
  apply (chainM_sound w bs x.none4).step; intro d hd
  apply (assertEqVec_sound w p.digest d).step; intro _ e
  apply (cutsM_sound w _ x.zero ok.zero cs).step; intro xs hxs
  have masks : vals w (x.sell :: x.ticks) = (o.sell :: gs).map maskOf := by
    show x.sell.val w :: vals w x.ticks = _
    rw [ok.sell, ok.ticks]; rfl
  refine (equationsM_sound w x.zero ok.zero xs _ x.qty (o.sell :: gs) masks eqs hq).weaken fun _ h => ?_
  have at_ : ofBits (o.sell :: gs) = place o := by
    simp only [ofBits, place, ok.len, ok.tick]
  refine ⟨o, bs.map fun b => b.vals w, ok.shaped, ok.note, ok.fee, ?_, ok.some_, ok.most, ok.least, ok.funded, by simp [hbs], ?_, by rw [e, hd, ok.none4], ?_⟩
  · have := ofBits_lt gs; rw [ok.len] at this; rw [ok.tick]; exact this
  · intro b m; obtain ⟨v, _, rfl⟩ := List.mem_map.1 m; exact v.vals_length w
  · intro r m
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 m
    have := h v hv
    rwa [hxs, flat_vals, at_, ok.qty] at this

def bodyM (p : PubWires) (eqs : List (Nat × EqWires)) : SlabM Unit := bodyOf cuts blocks p eqs

theorem bodyM_pub (p : PubWires) (eqs : List (Nat × EqWires)) (st : SlabSt) : ((bodyM p eqs).run st).2.pubIoRev = st.pubIoRev :=
  bodyOf_pub cuts blocks p eqs st

theorem bodyM_sound (w : Nat → Word) (p : PubWires) (eqs : List (Nat × EqWires)) (hq : ∀ e ∈ eqs, e.1 < 2 ^ 64) :
    SlabSound w (bodyM p eqs) (fun _ => ∃ o bs, Admitted (p.market w) (p.ladder w) (p.cm.vals w) (p.feeCm.vals w) (p.digest.vals w) (readEqs w eqs) o bs) :=
  bodyOf_sound w cuts blocks p eqs hq

def admitM (qs : List Nat) : SlabM (PubWires × List (Nat × EqWires)) := do
  let p ← allocPub
  let eqs ← allocEqs qs
  bodyM p eqs
  return (p, eqs)

def admitCircuitOf (qs : List Nat) : SlabCircuit := SlabM.build (admitM qs)

/-- Two combinations modulo each prime. -/
def moduli : List Nat := [FlowCurve.q0, FlowCurve.q0, FlowCurve.q1, FlowCurve.q1]
def admitCircuit : SlabCircuit := admitCircuitOf moduli

def eqWords (l : List (Nat × Equation)) : List Word := l.flatMap fun e => e.2.words

/-- The public words, in order. -/
def publics (m : Market) (l : Ladder) (cm feeCm digest : List Word) (eqs : List (Nat × Equation)) : List Word :=
  m.venue ++ m.money ++ m.goods ++ [l.base, l.step, l.size, l.most] ++ cm ++ feeCm ++ digest ++ eqWords eqs

theorem allocPub_sound (w : Nat → Word) : SlabSoundPub w allocPub (fun p => p.words w) (fun _ => True) where
  pub_map s := by simp [allocPub, allocPubVec, allocPubWord, PubWires.words, WWord.val, List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

theorem allocEq_pub (w : Nat → Word) (s : SlabSt) :
    (((allocEq).run s).2.pubIoRev.reverse).map w = (s.pubIoRev.reverse).map w ++ ((allocEq.run s).1.read w).words := by
  simp only [allocEq, SlabM.run_bind, SlabM.run_pure]
  rw [(allocPubWord_pubSound w).pub_map, (allocPubWord_pubSound w).pub_map, (allocPubVec_pubSound w 256).pub_map, (allocPubVec_pubSound w 256).pub_map,
    (allocPubVec_pubSound w 13056).pub_map, (allocPubVec_pubSound w 13056).pub_map]
  simp only [EqWires.read, Equation.words, List.append_assoc, List.cons_append, List.nil_append]

theorem allocEqs_pub (w : Nat → Word) : ∀ (qs : List Nat) (s : SlabSt),
    (((allocEqs qs).run s).2.pubIoRev.reverse).map w = (s.pubIoRev.reverse).map w ++ eqWords (readEqs w ((allocEqs qs).run s).1)
  | [], s => by simp [allocEqs, eqWords, readEqs]
  | q :: qs, s => by
    simp only [allocEqs, SlabM.run_bind, SlabM.run_pure]
    rw [allocEqs_pub w qs, allocEq_pub]
    simp only [eqWords, readEqs, List.map_cons, List.flatMap_cons, List.append_assoc]

theorem allocEqs_moduli : ∀ (qs : List Nat) (s : SlabSt), ((allocEqs qs).run s).1.map Prod.fst = qs
  | [], _ => rfl
  | q :: qs, s => by simp [allocEqs, allocEqs_moduli qs]

structure Equation.Shaped (e : Equation) : Prop where
  lo : e.lo.length = 13056
  hi : e.hi.length = 13056
  lotLo : e.lotLo.length = 256
  lotHi : e.lotHi.length = 256

theorem Equation.words_inj {a b : Equation} (ha : a.Shaped) (hb : b.Shaped) {r r' : List Word} (h : a.words ++ r = b.words ++ r') : a = b ∧ r = r' := by
  simp only [Equation.words, List.append_assoc] at h
  obtain ⟨e₁, h⟩ := List.append_inj h (ha.lo.trans hb.lo.symm)
  obtain ⟨e₂, h⟩ := List.append_inj h (ha.hi.trans hb.hi.symm)
  obtain ⟨e₃, h⟩ := List.append_inj h (ha.lotLo.trans hb.lotLo.symm)
  obtain ⟨e₄, h⟩ := List.append_inj h (ha.lotHi.trans hb.lotHi.symm)
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  cases a; cases b
  simp only at e₁ e₂ e₃ e₄ h
  exact ⟨by rw [e₁, e₂, e₃, e₄, h.1, h.2.1], h.2.2⟩

theorem eqs_inj : ∀ {l m : List (Nat × Equation)}, l.map Prod.fst = m.map Prod.fst → (∀ e ∈ l, e.2.Shaped) → (∀ e ∈ m, e.2.Shaped) →
    eqWords l = eqWords m → l = m
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | (q, a) :: l, (r, b) :: m, hq, hl, hm, h => by
    simp only [List.map_cons, List.cons.injEq] at hq
    obtain ⟨e, h⟩ := Equation.words_inj (hl _ List.mem_cons_self) (hm _ List.mem_cons_self) (by simpa only [eqWords, List.flatMap_cons] using h)
    rw [hq.1, show a = b from e, eqs_inj hq.2 (fun x m => hl x (List.mem_cons_of_mem _ m)) (fun x m => hm x (List.mem_cons_of_mem _ m)) h]

/-- **A satisfying trace is an order that satisfies the equations it was given.** No hash is assumed anything of. -/
theorem admitCircuit_sound {m : Market} {l : Ladder} {cm feeCm digest : List Word} {eqs : List (Nat × Equation)} (hm : m.Shaped) (hc : cm.length = 4) (hf : feeCm.length = 4)
    (hd : digest.length = 4) (hq : eqs.map Prod.fst = moduli) (he : ∀ e ∈ eqs, e.2.Shaped) {w : Nat → Word}
    (sat : admitCircuit.Sat (publics m l cm feeCm digest eqs) w) : ∃ o bs, Admitted m l cm feeCm digest eqs o bs := by
  have key : SlabSoundPub w (admitM moduli) (fun x => x.1.words w ++ eqWords (readEqs w x.2)) (fun x => x.2.map Prod.fst = moduli ∧
      ∃ o bs, Admitted (x.1.market w) (x.1.ladder w) (x.1.cm.vals w) (x.1.feeCm.vals w) (x.1.digest.vals w) (readEqs w x.2) o bs) := {
    pub_map := fun s => by
      simp only [admitM, SlabM.run_bind, SlabM.run_pure, bodyM_pub]
      rw [allocEqs_pub w, (allocPub_sound w).pub_map, List.append_assoc]
    sound := by
      unfold admitM
      apply (allocPub_sound w).sound.step; intro p _
      apply (show SlabSound w (allocEqs moduli) (fun r => r.map Prod.fst = moduli) from ⟨fun s _ => allocEqs_moduli moduli s⟩).step
      intro r hr
      apply (bodyM_sound w p r fun e h => ?_).step
      · intro _ h
        exact SlabSound.pure w _ ⟨hr, h⟩
      · have : e.1 ∈ moduli := hr ▸ List.mem_map_of_mem h
        exact (show ∀ q ∈ moduli, q < 2 ^ 64 by decide) _ this }
  obtain ⟨hio, hr, o, bs, ok⟩ := SlabM.run_sound key sat
  generalize ((admitM moduli).run SlabSt.empty).1 = x at hio hr ok
  simp only [publics, PubWires.words, List.append_assoc] at hio
  obtain ⟨e₁, hio⟩ := List.append_inj hio (by simp [hm.venue])
  obtain ⟨e₂, hio⟩ := List.append_inj hio (by simp [hm.money])
  obtain ⟨e₃, hio⟩ := List.append_inj hio (by simp [hm.goods])
  obtain ⟨e₄, hio⟩ := List.append_inj hio rfl
  obtain ⟨e₅, hio⟩ := List.append_inj hio (by simp [hc])
  obtain ⟨ef, hio⟩ := List.append_inj hio (by simp [hf])
  obtain ⟨e₆, hio⟩ := List.append_inj hio (by simp [hd])
  simp only [List.cons.injEq, and_true] at e₄
  obtain ⟨q₁, q₂, q₃, q₄⟩ := e₄
  have e₇ : eqs = readEqs w x.2 := by
    refine eqs_inj ?_ he ?_ hio
    · rw [hq]; simp only [readEqs, List.map_map]; exact hr.symm
    · intro e h; obtain ⟨v, _, rfl⟩ := List.mem_map.1 h
      exact ⟨v.2.lo.vals_length w, v.2.hi.vals_length w, v.2.lotLo.vals_length w, v.2.lotHi.vals_length w⟩
  obtain ⟨mv, mm, mg⟩ := m; obtain ⟨lb, ls, lz, lm⟩ := l
  simp only at e₁ e₂ e₃ q₁ q₂ q₃ q₄
  subst e₁ e₂ e₃ q₁ q₂ q₃ q₄ e₅ ef e₆ e₇
  exact ⟨o, bs, ok⟩

/-! ## The circuit that is proved -/

/-- `c` without the words that are linear in others, and for each of its words the word of `c` it is. -/
def elimBase (c : SlabCircuit) : Option (SlabCircuit × Array Nat) :=
  match Dsig.Compiler.SlabLinElim.elimCompact [] ⟨c, []⟩ with
  | some (r, kept) => if r.calls.isEmpty then some (r.base, kept) else none
  | none => none

theorem elimBase_spec {c key : SlabCircuit} {kept : Array Nat} (h : elimBase c = some (key, kept)) :
    Dsig.Compiler.SlabLinElim.elimCompact [] ⟨c, []⟩ = some (⟨key, []⟩, kept) := by
  unfold elimBase at h
  split at h
  · next r k e =>
    split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨base, calls⟩ := r
      obtain rfl : calls = [] := by simpa using hc
      exact e
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- `admitCircuit` without the words that are linear in others, and for each of its words the word of `admitCircuit` it is. -/
def admitKey : Option (SlabCircuit × Array Nat) := elimBase admitCircuit

theorem admitKey_spec {key : SlabCircuit} {kept : Array Nat} (h : admitKey = some (key, kept)) :
    Dsig.Compiler.SlabLinElim.elimCompact [] ⟨admitCircuit, []⟩ = some (⟨key, []⟩, kept) :=
  elimBase_spec h

theorem admitKey_sound {key : SlabCircuit} {kept : Array Nat} (h : admitKey = some (key, kept)) {pubIo : List Word} {w : Nat → Word}
    (sat : key.Sat pubIo w) : ∃ v, admitCircuit.Sat pubIo v :=
  ⟨_, (Dsig.Compiler.SlabLinElim.elimCompact_sound (admitKey_spec h) pubIo w ⟨sat, by simp⟩).1⟩

/-- A trace of `admitCircuit`, read at the kept words, satisfies the key: what the prover does. -/
theorem admitKey_complete {key : SlabCircuit} {kept : Array Nat} (h : admitKey = some (key, kept)) {pubIo : List Word}
    {w : Nat → Word} (sat : admitCircuit.Sat pubIo w) : key.Sat pubIo fun k => w (kept.getD k 0) :=
  (Dsig.Compiler.SlabLinElim.elimCompact_complete (admitKey_spec h) pubIo w ⟨sat, by simp⟩).1

/-- **An accepted key's trace is an admitted order.** -/
theorem admitKey_admits {key : SlabCircuit} {kept : Array Nat} (h : admitKey = some (key, kept))
    {m : Market} {l : Ladder} {cm feeCm digest : List Word} {eqs : List (Nat × Equation)} (hm : m.Shaped) (hc : cm.length = 4) (hf : feeCm.length = 4)
    (hd : digest.length = 4) (hq : eqs.map Prod.fst = moduli) (he : ∀ e ∈ eqs, e.2.Shaped) {w : Nat → Word}
    (sat : key.Sat (publics m l cm feeCm digest eqs) w) : ∃ o bs, Admitted m l cm feeCm digest eqs o bs :=
  let ⟨_, v⟩ := admitKey_sound h sat
  admitCircuit_sound hm hc hf hd hq he v

end PanZk.Pool.FlowOrderAdmission

#assert_std_axioms
  PanZk.Pool.FlowOrderAdmission.cutsM_sound
  PanZk.Pool.FlowOrderAdmission.dotM_sound
  PanZk.Pool.FlowOrderAdmission.chain_inj
  PanZk.Pool.FlowOrderAdmission.equation_of_limbs
  PanZk.Pool.FlowOrderAdmission.admitCircuit_sound
  PanZk.Pool.FlowOrderAdmission.admitKey_admits
  PanZk.Pool.FlowOrderAdmission.admitKey_complete
