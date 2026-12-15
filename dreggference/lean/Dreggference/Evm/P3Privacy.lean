-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std

/-!
Exact distribution of the algebraic view at a fixed public tape.
An unrestricted random table is sufficient for the opening observations.
The simulator samples the gate fields and free wiring fields independently.
No assertion about the distribution of the tape, commitments or seeds.
-/
namespace Dreggference.Evm.P3Privacy
set_option autoImplicit false

private theorem cancel {n : Nat} (a b : BitVec n) : a ^^^ b ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem cancelLeft {n : Nat} (a b : BitVec n) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

-- The endpoint transform uses the nonzero first-coordinate factor.
-- The 68 coefficient masks then translate the rest by a known offset.
structure Gate (m n : Nat) where
  forward : BitVec m → BitVec m
  back : BitVec m → BitVec m
  left : ∀ x, back (forward x) = x
  right : ∀ x, forward (back x) = x
  shift : BitVec m → BitVec n

variable {m n b v h q : Nat}
abbrev Fields (m n : Nat) := BitVec m × BitVec n

def Gate.send (a : Gate m n) (g : Fields m n) : Fields m n :=
  (a.forward g.1, g.2 ^^^ a.shift g.1)

def Gate.undo (a : Gate m n) (g : Fields m n) : Fields m n :=
  (a.back g.1, g.2 ^^^ a.shift (a.back g.1))

theorem Gate.undo_send (a : Gate m n) (g : Fields m n) : a.undo (a.send g) = g := by
  simp [Gate.undo,Gate.send,a.left,cancel]

theorem Gate.send_undo (a : Gate m n) (g : Fields m n) : a.send (a.undo g) = g := by
  simp [Gate.undo,Gate.send,a.right,cancel]

-- H combines all high and low measurements. W contains the first 43
-- wire elements. The two right inverses need not be linear or unique.
structure Maps (b v h q : Nat) where
  embed : BitVec b → BitVec v
  H : BitVec v → BitVec h
  W : BitVec v → BitVec q
  embXor : ∀ x y, embed (x ^^^ y) = embed x ^^^ embed y
  hXor : ∀ x y, H (x ^^^ y) = H x ^^^ H y
  wXor : ∀ x y, W (x ^^^ y) = W x ^^^ W y
  liftH : BitVec v → BitVec b
  covers : ∀ x, H (embed (liftH x)) = H x
  liftW : BitVec q → BitVec b
  quiet : ∀ y, H (embed (liftW y)) = 0
  free : ∀ y, W (embed (liftW y)) = y

variable (a : Gate m n) (d : Maps b v h q)
variable (offset : Fields m n → BitVec v)

def Maps.liftBoth (x : BitVec v) (y : BitVec q) :=
  d.liftH x ^^^ d.liftW (d.W (d.embed (d.liftH x)) ^^^ y)

theorem Maps.hitH (x : BitVec v) (y : BitVec q) :
    d.H (d.embed (d.liftBoth x y)) = d.H x := by
  rw [Maps.liftBoth,d.embXor,d.hXor,d.quiet,d.covers]; exact BitVec.xor_zero

theorem Maps.hitW (x : BitVec v) (y : BitVec q) :
    d.W (d.embed (d.liftBoth x y)) = y := by
  rw [Maps.liftBoth,d.embXor,d.wXor,d.free,cancelLeft]

-- Pad each experiment with the unused independent uniforms from the other.
abbrev Coins (m n b v q : Nat) := Fields m n × BitVec b × BitVec v × BitVec q
abbrev View (m n h q : Nat) := Fields m n × BitVec h × BitVec q

def real (r : Coins m n b v q) : View m n h q :=
  let z := offset r.1 ^^^ d.embed r.2.1
  (a.send r.1, d.H z, d.W z)

def sim (r : Coins m n b v q) : View m n h q :=
  (r.1, d.H r.2.2.1, r.2.2.2)

-- Two reversible XOR translations. First shift the spare masks using
-- unrestricted simulator coins, then use the translated masks to shift
-- those coins. Reverse in the opposite order.
def pair (r : Coins m n b v q) : Coins m n b v q :=
  let u := r.2.1 ^^^ d.liftBoth r.2.2.1 r.2.2.2
  let z := offset r.1 ^^^ d.embed u
  (a.send r.1, u, r.2.2.1 ^^^ z, r.2.2.2 ^^^ d.W z)

def unpair (r : Coins m n b v q) : Coins m n b v q :=
  let g := a.undo r.1
  let z := offset g ^^^ d.embed r.2.1
  let x := r.2.2.1 ^^^ z
  let y := r.2.2.2 ^^^ d.W z
  (g, r.2.1 ^^^ d.liftBoth x y, x, y)

theorem left (r : Coins m n b v q) : unpair a d offset (pair a d offset r) = r := by
  simp only [unpair,pair,Gate.undo_send,cancel]

theorem right (r : Coins m n b v q) : pair a d offset (unpair a d offset r) = r := by
  simp only [unpair,pair,Gate.send_undo,cancel]

private theorem cross {k : Nat} (x y z : BitVec k) :
    x ^^^ (y ^^^ (z ^^^ x)) = y ^^^ z := by
  rw [← BitVec.xor_assoc y, BitVec.xor_comm x, cancel]

theorem match_view (r : Coins m n b v q) :
    sim d (pair a d offset r) = real a d offset r := by
  simp only [sim,pair,real,d.embXor,d.hXor,d.wXor,d.hitH,d.hitW,cross]

-- Full enumeration is a specification of a finite uniform distribution,
-- never a computation the wallet should perform.
theorem exact {O : Type} (observe : View m n h q → O)
    (coins : List (Coins m n b v q)) (distinct : coins.Nodup) (full : ∀ r, r ∈ coins) :
    List.Perm (coins.map (observe ∘ real a d offset)) (coins.map (observe ∘ sim d)) := by
  have nd : (coins.map (pair a d offset)).Nodup := by
    apply List.Pairwise.map _ _ distinct
    intro x y hxy eq
    apply hxy
    simpa only [left] using congrArg (unpair a d offset) eq
  have all : List.Perm (coins.map (pair a d offset)) coins := by
    rw [List.perm_ext_iff_of_nodup nd distinct]
    intro r
    exact ⟨fun _ => full r,fun _ => List.mem_map.mpr ⟨_,full _,right a d offset r⟩⟩
  simpa only [List.map_map,Function.comp_def,match_view] using all.map (observe ∘ sim d)

end Dreggference.Evm.P3Privacy
#print axioms Dreggference.Evm.P3Privacy.exact
