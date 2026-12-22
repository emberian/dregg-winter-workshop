-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ShardedProof

/-!
# PanZk.ZkLean.PaymentGoal — a statement about circuits of every size, proved in the kernel

`goalE k`, over `Teeth.E`: `k + 1` payments of one lamport or more never total zero. Three certificates, checked once, prove it for
every `k` (`every_size_proved`). `PanZk.ZkLean.PaymentMeaning` reads what it says in a set model.
-/

namespace PanZk.ZkLean.NextSizeUpgrade

open PanZk.ZkLean PanZk.ZkLean.Teeth PanZk.ZkLean.KernelModel PanZk.ZkLean.KernelConsistency

set_option autoImplicit false

attribute [local irreducible] E

/-! ## Payments, in the kernel's language -/

def one : Level := .succ .zero
def sucE (a : Expr) : Expr := .app (.const 3 []) a
/-- Recursion on a number into numbers; in `s`, variable `0` is the value so far and `1` the index. -/
def recN (z s n : Expr) : Expr := Expr.mkApps (.const 4 [one]) [.lam natT natT, z, .lam natT (.lam natT s), n]
def addE (a b : Expr) : Expr := recN a (sucE (.bvar 0)) b
def eqN (a b : Expr) : Expr := Expr.mkApps (.const 10 [one]) [natT, a, b]
def posP (t : Expr) : Expr := .lam natT (eqN (sucE (.bvar 0)) t)
/-- `∃ q, q + 1 = t`. -/
def posE (t : Expr) : Expr := Expr.mkApps (.const 30 [one]) [natT, posP t]

/-- Every row of the circuit: `∀ j, T j + w j + 1 = T (j + 1)`, below the binders of `w`, `T` and one more. -/
def rowE : Expr := .forallE natT (eqN (sucE (addE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.bvar 0)))) (.app (.bvar 2) (sucE (.bvar 0))))

/-- `∀ w T o, (∀ j, T j + w j + 1 = T (j + 1)) → T (n + 1) = o → ∃ q, q + 1 = o`: payments `w`, running totals `T`. -/
def goalOf (n : Expr) : Expr :=
  .forallE (.forallE natT natT) (.forallE (.forallE natT natT) (.forallE natT (.forallE rowE
    (.forallE (eqN (.app (.bvar 2) (sucE n)) (.bvar 1)) (posE (.bvar 3))))))

/-- The statement about the circuit of `k + 1` payments. -/
def goalE (k : Nat) : Expr := goalOf (.lit (.natVal k))
/-- The statement about all sizes. -/
def allE : Expr := .forallE natT (goalOf (.bvar 4))
/-- `∀ a b o, a + 1 = b → b = o → ∃ q, q + 1 = o`. -/
def lemE : Expr := .forallE natT (.forallE natT (.forallE natT (.forallE (eqN (sucE (.bvar 2)) (.bvar 1))
  (.forallE (eqN (.bvar 2) (.bvar 1)) (posE (.bvar 3))))))

/-! ### The certificates -/

/-- `h ▸ m : ∃ q, q + 1 = b`, from `h : a = b` and `m : ∃ q, q + 1 = a`; `a'` is `a` below one binder. -/
def castPos (a a' m b h : Expr) : Expr :=
  Expr.mkApps (.const 12 [.zero, one]) [natT, a, .lam natT (.lam (eqN a' (.bvar 0)) (posE (.bvar 2))), m, b, h]

def lemPf : Expr := .lam natT (.lam natT (.lam natT (.lam (eqN (sucE (.bvar 2)) (.bvar 1)) (.lam (eqN (.bvar 2) (.bvar 1))
  (castPos (.bvar 3) (.bvar 4) (castPos (sucE (.bvar 4)) (sucE (.bvar 5))
    (Expr.mkApps (.const 31 [one]) [natT, posP (sucE (.bvar 5)), .bvar 4, Expr.mkApps (.const 11 [one]) [natT, sucE (.bvar 4)]])
    (.bvar 3) (.bvar 1)) (.bvar 2) (.bvar 0))))))

def allPf : Expr := .lam lemE (.lam natT (.lam (.forallE natT natT) (.lam (.forallE natT natT) (.lam natT (.lam rowE
  (.lam (eqN (.app (.bvar 2) (sucE (.bvar 4))) (.bvar 1))
    (Expr.mkApps (.bvar 6) [addE (.app (.bvar 3) (.bvar 5)) (.app (.bvar 4) (.bvar 5)), .app (.bvar 3) (sucE (.bvar 5)), .bvar 2,
      .app (.bvar 1) (.bvar 5), .bvar 0])))))))

/-- `E`, written out: the kernel reads its entries without running the declaration checker again. -/
def E' : Env := ⟨entries, some (1, 2, 3)⟩

theorem E_eq : E' = E := by
  have h := E_entries
  cases e : E with
  | mk c n => rw [e] at h; obtain ⟨rfl, rfl⟩ := h; rfl

/-- The certificate that search finds is accepted for `pf : A` and lists only sorts below three. -/
def certified (fuel : Nat) (pf A : Expr) : Bool :=
  match Prover.proveL E' [] true fuel [] pf A with
  | some c => checkTy ⟨E', []⟩ [] c == some (pf, A) && sortsT (fun u => decide (Below 3 u)) c
  | none => false

theorem of_certified {fuel : Nat} {pf A : Expr} (h : certified fuel pf A = true) : EqIn (Below 3) ⟨E, []⟩ [] pf pf A := by
  rw [← E_eq]
  unfold certified at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact (checkTy_in _ _ _ _ _ h.2 h.1).mono fun _ hu => of_decide_eq_true hu
  · contradiction

theorem lem_certified : certified 20 lemPf lemE = true := by decide +kernel
theorem all_certified : certified 24 allPf (.forallE lemE allE) = true := by decide +kernel
/-- `allE` is a proposition: as the type of a bound variable it needs its sort. -/
theorem all_sort : certified 24 allE propS = true := by decide +kernel

/-- `fun h : allE => h k`. -/
theorem goal_from_all (k : Nat) : EqIn (Below 3) ⟨E, []⟩ [] (.lam allE (.app (.bvar 0) (.lit (.natVal k))))
    (.lam allE (.app (.bvar 0) (.lit (.natVal k)))) (.forallE allE (goalE k)) := by
  have v : EqIn (Below 3) ⟨E, []⟩ [.cdecl 0 allE] (.fvar 0) (.fvar 0) allE := EqIn.fvar (d := .cdecl 0 allE) rfl
  have l : EqIn (Below 3) ⟨E, []⟩ [.cdecl 0 allE] (.lit (.natVal k)) (.lit (.natVal k)) natT :=
    EqIn.lit (z := 2) (sc := 3) E_entries.2
  exact EqIn.lam (x := 0) rfl (of_certified all_sort) (EqIn.app v l)

/-- The shards of the upgrade to `k + 1` payments. The first two do not mention `k`. -/
def shards (k : Nat) : List Shard := [⟨[], lemE⟩, ⟨[lemE], allE⟩, ⟨[allE], goalE k⟩]

theorem shards_linked (k : Nat) : Linked [] (shards k) := by
  have : (goalE k).bvarRange = 0 := rfl
  have a : allE.bvarRange = 0 := by decide
  have l : lemE.bvarRange = 0 := by decide
  simp [shards, Linked, this, a, l]

theorem shards_proved (k : Nat) : ∀ s ∈ shards k, Proved 3 s.stmt := by
  intro s hs
  simp only [shards, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨_, of_certified lem_certified⟩
  · exact ⟨_, of_certified all_certified⟩
  · exact ⟨_, goal_from_all k⟩

/-- **The statement about every size is proved**, from three certificates that do not mention the size. -/
theorem every_size_proved (k : Nat) : Proved 3 (goalE k) :=
  shards_sound (by simp) (shards_linked k) (shards_proved k) ⟨[allE], goalE k⟩ (by simp [shards])

#assert_std_axioms lem_certified all_certified all_sort every_size_proved

end PanZk.ZkLean.NextSizeUpgrade
