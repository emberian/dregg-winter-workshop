-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowOrderDraw
import Dsig.Compiler.SlabSum

/-!
# Flow order admission with verifier-supplied SLBC4 weights

Only the two note commitments and the blinded commitment to the short words
are public wires. The verifier fixes the market and ladder and uses the two sets of
three folded equations as weights of sum rows. The order, fee and hash chain
use the same gadgets as FlowOrderAdmission. Each dot product uses 13 partial
sums and a last row with the order's step. No product trace per coefficient.
-/

namespace PanZk.Pool.FlowOrderAdmission.Compact

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabSum
open PanZk.Pool.SwapClear (Word)
open PanZk.Pool.FlowKeeperSettle
open PanZk.Pool.FlowOrderCombine
open PanZk.Pool.FlowCurve (q0 q1)

set_option autoImplicit false
set_option exponentiation.threshold 512

/-- The value shifted by its packing bias must lie in this inclusive interval. -/
def Within (lo hi : Nat) (l : List Nat) : Prop := ∀ x ∈ l, lo ≤ x ∧ x ≤ hi

def checkM (lo hi : WWord) : List WWord → SlabM Unit
  | [] => pure ()
  | x :: xs => do
    assertLeW lo x
    assertLeW x hi
    checkM lo hi xs

@[simp] theorem checkM_pub (lo hi : WWord) : ∀ (xs : List WWord) (s : SlabSt),
    ((checkM lo hi xs).run s).2.pubIoRev = s.pubIoRev
  | [], _ => rfl
  | x :: xs, s => by simp [checkM, checkM_pub lo hi xs]

def read (w : Nat → Word) (xs : List WWord) := nats (vals w xs)

theorem checkM_sound (w : Nat → Word) (lo hi : WWord) : ∀ xs,
    SlabSound w (checkM lo hi xs) (fun _ => Within (lo.val w).toNat (hi.val w).toNat (read w xs))
  | [] => SlabSound.pure w _ (by simp [Within, read, vals, nats])
  | x :: xs => by
    unfold checkM
    apply (assertLeW_sound w lo x).step; intro _ h
    apply (assertLeW_sound w x hi).step; intro _ k
    refine (checkM_sound w lo hi xs).weaken fun _ ok y hy => ?_
    rcases List.mem_cons.mp (show y ∈ (x.val w).toNat :: read w xs from hy) with rfl | hm
    · exact ⟨h,k⟩
    · exact ok y hm

def segmentM (ws : Array WWord) (z : WWord) (cs : List Cut) (a b : Nat) : SlabM (List WWord) := do
  let xs ← cutsM ws z cs
  let lo ← litW a
  let hi ← litW b
  checkM lo hi xs
  return xs

@[simp] theorem segmentM_pub (ws : Array WWord) (z : WWord) (cs : List Cut) (a b : Nat) (s : SlabSt) :
    ((segmentM ws z cs a b).run s).2.pubIoRev = s.pubIoRev := by simp [segmentM, cutsM_pub]

theorem segmentM_sound (w : Nat → Word) (ws : List WWord) (z : WWord) (hz : z.val w = 0#64)
    (cs : List Cut) (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    SlabSound w (segmentM ws.toArray z cs a b) (fun xs =>
      read w xs = nats (cs.map (Cut.of (vals w ws))) ∧ Within a b (read w xs)) := by
  unfold segmentM
  apply (cutsM_sound w ws z hz cs).step; intro xs hx
  apply (litW_sound w a ha).step; intro lo hl
  apply (litW_sound w b hb).step; intro hi hh
  apply (checkM_sound w lo hi xs).step; intro _ ok
  rw [hl, hh] at ok
  exact SlabSound.pure w _ ⟨congrArg nats hx, ok⟩

/-- Split the quantity along the eight side and tick bits, most significant first. -/
def stepsM (z qty : WWord) : List WWord → SlabM (List WWord)
  | [] => pure [qty]
  | b :: bs => do
    let l ← selectMaskW b z qty
    let r ← selectMaskW b qty z
    let ls ← stepsM z l bs
    let rs ← stepsM z r bs
    return ls ++ rs

@[simp] theorem stepsM_pub (z : WWord) : ∀ (bs : List WWord) (qty : WWord) (s : SlabSt),
    ((stepsM z qty bs).run s).2.pubIoRev = s.pubIoRev
  | [], _, _ => rfl
  | b :: bs, qty, s => by simp [stepsM, stepsM_pub z bs]

theorem weigh_append (l r : List Nat) (f : Nat → Nat) :
    weigh (l ++ r) f = weigh l f + weigh r (fun i => f (i + l.length)) := by
  induction l generalizing f with
  | nil => simp [weigh]
  | cons a l ih => simp only [List.cons_append, weigh, ih, List.length_cons, Nat.add_assoc]

theorem read_append (w : Nat → Word) (l r : List WWord) :
    read w (l ++ r) = read w l ++ read w r := by simp [read, vals, nats]

theorem stepsM_sound (w : Nat → Word) (z : WWord) (hz : z.val w = 0#64) :
    ∀ (bs : List WWord) (qty : WWord) (gs : List Bool), vals w bs = gs.map maskOf →
    SlabSound w (stepsM z qty bs) (fun xs =>
      (read w xs).length = 2^gs.length ∧
      (∀ x ∈ read w xs, x ≤ (qty.val w).toNat) ∧
      ∀ f, weigh (read w xs) f = f (ofBits gs) * (qty.val w).toNat)
  | [], qty, gs, h => by
    obtain rfl : gs = [] := by simpa [vals] using h.symm
    exact SlabSound.pure w _ (by simp [read, vals, nats, weigh, ofBits, Nat.mul_comm])
  | _ :: _, _, [], h => by simp [vals] at h
  | b :: bs, qty, g :: gs, h => by
    simp only [vals, List.map_cons, List.cons.injEq] at h
    unfold stepsM
    apply (selectMaskW_sound w b z qty).step; intro l ⟨_,ly,ln⟩
    apply (selectMaskW_sound w b qty z).step; intro r ⟨_,ry,rn⟩
    apply (stepsM_sound w z hz bs l gs h.2).step; intro ls ⟨ll,lb,lv⟩
    apply (stepsM_sound w z hz bs r gs h.2).step; intro rs ⟨rl,rb,rv⟩
    apply SlabSound.pure
    rw [read_append]
    refine ⟨by simp [ll, rl, Nat.pow_succ, Nat.mul_two], ?_, ?_⟩
    · intro x hx
      cases g <;> rcases List.mem_append.mp hx with e | e
      · simpa [ln h.1] using lb x e
      · have := rb x e; rw [rn h.1, hz] at this; simp at this; simp [this]
      · have := lb x e; rw [ly h.1, hz] at this; simp at this; simp [this]
      · simpa [ry h.1] using rb x e
    · intro f
      rw [weigh_append, ll, lv, rv]
      cases g
      · simp [ln h.1, rn h.1, hz, ofBits]
      · simp [ly h.1, ry h.1, hz, ofBits, Nat.add_comm]

structure Aux where
  sums : List (WVec 5)
  a : WWord
  b : WWord
  c : WWord

def partialsM : Nat → SlabM (List (WVec 5))
  | 0 => pure []
  | n+1 => do
    let p ← allocPrivVec 5
    let ps ← partialsM n
    return p :: ps

@[simp] theorem partialsM_pub : ∀ n (s : SlabSt), ((partialsM n).run s).2.pubIoRev = s.pubIoRev
  | 0, _ => rfl
  | n+1, s => by simp [partialsM, partialsM_pub n]

def auxM : SlabM Aux := do
  let sums ← partialsM 13
  let a ← allocPrivWord
  let b ← allocPrivWord
  let c ← allocPrivWord
  return { sums, a, b, c }

@[simp] theorem auxM_pub (s : SlabSt) : (auxM.run s).2.pubIoRev = s.pubIoRev := by simp [auxM]

structure Ports where
  p : PubWires
  one : WWord
  r : List WWord
  u : List WWord
  v : List WWord
  lots : List WWord
  low : Aux
  high : Aux

def portsOf (n : Nat) (cr cu cv : List Cut) : SlabM Ports := do
  let cm ← allocPubVec 4
  let feeCm ← allocPubVec 4
  let digest ← allocPubVec 4
  let venue ← allocPrivVec 4
  let money ← allocPrivVec 4
  let goods ← allocPrivVec 4
  let base ← allocPrivWord
  let step ← allocPrivWord
  let size ← allocPrivWord
  let most ← allocPrivWord
  let p : PubWires := { venue, money, goods, base, step, size, most, cm, feeCm, digest }
  let one ← litW 1
  let x ← orderM p
  let bs ← allocBlocks n
  let d ← chainM x.none4 bs
  assertEqVec p.digest d
  let ws := (bs.flatMap fun b => b.words).toArray
  let r ← segmentM ws x.zero cr 4 12
  let u ← segmentM ws x.zero cu 32764 98308
  let v ← segmentM ws x.zero cv 131068 393220
  let lots ← stepsM x.zero x.qty (x.sell :: x.ticks)
  let low ← auxM
  let high ← auxM
  return { p, one, r, u, v, lots, low, high }

def portsM := portsOf blocks (cutsFrom 0 4 16 6400) (cutsFrom 400 17 3 6400) (cutsFrom 2534 19 3 256)

-- A draw is already folded and reduced by the verifier.
structure Triple where
  a : Row
  b : Row
  c : Row

def pack (a b c : Nat) := a + 2^100 * b + 2^200 * c

def terms (width : Nat) : List WWord → (Nat → Nat) → List LinTerm
  | [], _ => []
  | x :: xs, f => ⟨f 0, ⟨[x.idx], width⟩⟩ :: terms width xs (fun i => f (i+1))

def weights (p : Ports) (f g : Nat → Nat) :=
  terms 4 p.r f ++ terms 17 p.u (fun i => f (i+6400)) ++
    terms 19 p.v (fun i => f (i+12800)) ++ terms 31 p.lots g

def bit (one : WWord) : BitRun := ⟨[one.idx], 1⟩
def constant (one : WWord) (n : Nat) : ProdTerm := ⟨n, bit one, bit one⟩
def times (one x : WWord) (n : Nat) : ProdTerm := ⟨n, ⟨[x.idx], 35⟩, bit one⟩

/-- A 300-bit running total. Limit each row to 960 new short terms. -/
def chunks (one : WWord) (last : List ProdTerm) :
    List (WVec 5) → List LinTerm → List LinTerm → List SumRow
  | [], prev, ts => [⟨last, prev ++ ts⟩]
  | s :: ss, prev, ts =>
    let r : BitRun := ⟨s.indices, 300⟩
    ⟨[⟨1, r, bit one⟩], prev ++ ts.take 960⟩ ::
      chunks one last ss [⟨1, r⟩] (ts.drop 960)

def group (p : Ports) (aux : Aux) (q : Nat) (f g : Nat → Nat) (rhs : Nat) : List SumRow :=
  chunks p.one [constant p.one rhs, times p.one aux.a q,
    times p.one aux.b (2^100*q), times p.one aux.c (2^200*q)] aux.sums [] (weights p f g)

def tripleRows (p : Ports) (aux : Aux) (q : Nat) (t : Triple) :=
  group p aux q
    (fun i => pack (t.a.coef i % q) (t.b.coef i % q) (t.c.coef i % q))
    (fun i => pack (t.a.lot i % q) (t.b.lot i % q) (t.c.lot i % q))
    (pack (t.a.side % q) (t.b.side % q) (t.c.side % q))

def fixed (p : Ports) : List WWord :=
  p.p.venue.words ++ p.p.money.words ++ p.p.goods.words ++ [p.p.base,p.p.step,p.p.size,p.p.most]

def settings (m : Market) (l : Ladder) := m.venue ++ m.money ++ m.goods ++ [l.base,l.step,l.size,l.most]

def pins : List WWord → List Word → SlabM Unit
  | x :: xs, y :: ys => do
    assertEqConstW x y
    pins xs ys
  | _, _ => pure ()

@[simp] theorem pins_pub : ∀ xs ys (s : SlabSt),
    ((pins xs ys).run s).2.pubIoRev = s.pubIoRev
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, _ => by simp [pins, pins_pub xs ys]

def pinned (params : List Word) : SlabM Ports := do
  let p ← portsM
  pins (fixed p) params
  return p

def rows (p : Ports) (t u : Triple) :=
  tripleRows p p.low q0 t ++ tripleRows p p.high q1 u

/-- Exactly 16 market/ladder constants in the binary circuit, then the 320-bit
weights in the sum rows. The second encoding marks only those positions. -/
def template (n : Nat) :=
  let (p, c) := SlabM.buildWith (pinned (List.replicate 16 (BitVec.ofNat 64 n)))
  encodeSlbc4 c (group p p.low q0 (fun _ => n) (fun _ => n) n ++
    group p p.high q1 (fun _ => n) (fun _ => n) n)

def emitTemplate (_ : Unit) : ByteArray × ByteArray := Id.run do
  let raw := template 0
  let marks := template 1
  let mut off := ByteArray.empty
  for i in [0:raw.size] do
    if raw[i]! != marks[i]! then off := pushU32LE off i
  return (raw, off)

end PanZk.Pool.FlowOrderAdmission.Compact
