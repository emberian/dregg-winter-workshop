import Dsig.Curves.ChordAffine

/-! # Soundness of the cubic no-root certificates over Fin p
Port of DsigReal.Weierstrass.eval_qmul through no_root. -/

namespace Dsig.Curves.Chord
open Dsig.Emit.P256 Dsig.Bls12381 Dsig.Sidecar.Prime Dsig.Curves.OrderCert Lean.Grind
set_option autoImplicit false
attribute [local instance] finInv

section
variable {p : Nat} [NeZero p]

theorem cast_mod (x : Nat) : Fin.ofNat p (x%p) = Fin.ofNat p x :=
  Fin.ext (Nat.mod_mod _ _)

theorem cast_add (x y : Nat) : Fin.ofNat p (x+y) = Fin.ofNat p x + Fin.ofNat p y :=
  Fin.ext (Nat.add_mod _ _ _)

theorem cast_mul (x y : Nat) : Fin.ofNat p (x*y) = Fin.ofNat p x * Fin.ofNat p y :=
  Fin.ext (Nat.mul_mod _ _ _)

theorem cast_sub {x y : Nat} (h : y ≤ x) :
    Fin.ofNat p (x-y) = Fin.ofNat p x - Fin.ofNat p y := by
  have e := cast_add (p := p) (x-y) y
  rw [Nat.sub_add_cancel h] at e
  grind

theorem cast_self : Fin.ofNat p p = 0 := Fin.ext (Nat.mod_self _)

theorem cast_neg (x : Nat) : Fin.ofNat p (p-x%p) = -Fin.ofNat p x := by
  rw [cast_sub (Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p)))), cast_self, cast_mod]
  grind

theorem prime_pow (hp : IsPrime p) (x : Fin p) : x^p = x := by
  have e : ∀ k : Nat, x^k = Fin.ofNat p (x.val^k) := by
    intro k
    induction k with
    | zero => rw [Nat.pow_zero, Semiring.pow_zero]; rfl
    | succ k ih => rw [Nat.pow_succ, Semiring.pow_succ, ih, cast_mul, Fin.ofNat_val_eq_self]
  rw [e]
  exact Fin.ext ((hp.pow_mod_self _).trans (Nat.mod_eq_of_lt x.isLt))

def evalRes (x : Fin p) (A : Res) : Fin p :=
  Fin.ofNat p A.1 + Fin.ofNat p A.2.1*x + Fin.ofNat p A.2.2*x*x
end

variable {C : Curve} [NeZero C.p]

theorem eval_qmul {x : Fin C.p} (hx : x*x*x + Fin.ofNat C.p C.a*x + Fin.ofNat C.p C.b = 0)
    (A B : Res) : evalRes x (qmul C A B) = evalRes x A * evalRes x B := by
  simp only [evalRes, qmul, cast_mod, cast_add, cast_mul, cast_neg]
  grind

theorem eval_qpow {x : Fin C.p} (hx : x*x*x + Fin.ofNat C.p C.a*x + Fin.ofNat C.p C.b = 0) :
    ∀ fuel e base acc, e < 2 ^ fuel →
      evalRes x (qpow C fuel e base acc) = evalRes x acc * evalRes x base ^ e
  | 0, e, _, _, he => by
    have : e = 0 := by simp at he; omega
    subst e
    rw [qpow, Semiring.pow_zero, Semiring.mul_one]
  | fuel+1, e, base, acc, he => by
    rw [qpow]
    split
    · next h0 => subst h0; rw [Semiring.pow_zero, Semiring.mul_one]
    · rw [eval_qpow hx fuel (e/2) _ _ (by rw [Nat.pow_succ] at he; omega), eval_qmul hx]
      have he2 := Nat.div_add_mod e 2
      rcases Nat.mod_two_eq_zero_or_one e with h|h
      · rw [ite_eq_right (by omega : e%2 ≠ 1)]
        conv => rhs; rw [← he2, h, Nat.add_zero, pow_mul', Semiring.pow_two]
      · rw [ite_eq_left h, eval_qmul hx]
        conv => rhs; rw [← he2, h, Semiring.pow_succ, pow_mul', Semiring.pow_two]
        grind

theorem noRoot (hp : IsPrime C.p) (hb : C.p < 2^257) {u : Res}
    (hc : NoRootCert C u = true) (x : Fin C.p) :
    x*x*x + Fin.ofNat C.p C.a*x + Fin.ofNat C.p C.b ≠ 0 := by
  intro hx
  unfold NoRootCert at hc
  have h := congrArg (evalRes x) (beq_iff_eq.mp hc)
  rw [eval_qmul hx] at h
  have z : Fin.ofNat C.p 0 = 0 := by apply Fin.ext; simp [Fin.ofNat]
  have o : Fin.ofNat C.p 1 = 1 := rfl
  have hf : evalRes x (frob C) = x := by
    rw [frob, eval_qpow hx _ _ _ _ hb]
    have e : evalRes x (0,1,0) = x := by simp only [evalRes, z, o]; grind
    rw [e, prime_pow hp]
    simp only [evalRes, o, z]
    grind
  have hd : evalRes x ((frob C).1, ((frob C).2.1+C.p-1)%C.p, (frob C).2.2) =
      evalRes x (frob C) - x := by
    have h1 : 1 ≤ (frob C).2.1+C.p := by have := hp.two_le; omega
    simp only [evalRes, cast_mod, cast_sub h1, cast_add, cast_self, o]
    grind
  rw [hd, hf] at h
  apply (field hp).zero_ne_one
  simp only [evalRes, o, z] at h
  grind

end Dsig.Curves.Chord
