/-
# PanZk.ZkLean.VkRefinement — a verifier key admitted by a proof that its circuit refines a program

A **canonical program** (`CanonProg`) is a loop program over three registers: assignments of
arithmetic expressions, sequencing, a comparison branch, an assertion that stops the run, and
`loop n body`, which runs `body` as many times as `n` evaluates to on entry. `ExecCanon p input`
runs it from `(input, 0, 0)` and returns the value of its output expression, or `none` when an
assertion failed.

A **circuit** (`CircuitDesc.mk rows gates`) is a uniform constraint system: `rows` copies of one
block of gates, each gate `a * b = c` or `a + b = c` over wires that are the row's input pin, its
output pin, a private witness wire of that row, or a constant. Row `0` reads the public input, each
later row reads the row before it, and the last row's output is the public output.
`CircuitSat vk input output wit` says the assignment `wit` (row, wire) satisfies every gate.

The public statement about a program and a circuit is

    VkRefinesStatement p vk := VkSound p vk ∧ VkComplete p vk

`VkSound`: every satisfying assignment's output is the program's output on that input.
`VkComplete`: every output of the program has a satisfying assignment. Soundness alone admits a
circuit nobody can satisfy (`deadVk`); completeness alone admits one that accepts wrong outputs
(`underVk`).

`VkAdmits (Claim.mk p vk)` is the same statement with the pair as one closed constructor term, so
a verifier reads the program and the circuit off the statement's public words. The proofs stay
private when exported through `PanZk.ZkLean.LeanExport`: every lemma in the namespace `Proofs` is
bound by a `let` inside the proof term.

* **Integer square root.** `isqrtProg` counts `y` up from `0`, `x` times, stepping while
  `(y + 1)² ≤ x`. `isqrtVk` is one row of six gates over six private wires: `y² + s₁ = x` and
  `(y + 1)² = x + s₂ + 1`. `isqrt_admitted` proves the pair; the loop invariants, the
  monotonicity of squaring and the arithmetic are private.
* **Batch debit.** `debitProg k amt` subtracts `amt` from the balance `k` times, stopping if the
  balance is short. `debitNaiveVk k amt` is the loop unrolled, `k` rows of one gate;
  `debitVk k amt` is one row of two gates, `amt * k + out = input`. Both are admitted for the same
  program (`debit_naive_admitted`, `debit_admitted`), for every `k` and `amt`.
* `underVk` drops the upper bound of the square root. It is complete and not sound
  (`under_complete`, `under_not_sound`), so `WeakVkAdmits`, the statement without soundness, has a
  genuine proof about it (`under_weak_admitted`) that must be refused for `VkAdmits`.
* `deadVk` has the unsatisfiable gate `1 + 0 = 0`: sound and not complete (`dead_sound`,
  `dead_not_complete`).
* The square-root circuit does not refine the debit program, nor the debit circuit the
  square-root program (`isqrtVk_not_debit`, `debitVk_not_isqrt`).

Everything exported is written with recursors applied directly (no `match`, no projections, no
numerals, no `η`), so the kernel terms use only inductive types, their recursors and definitions.
-/
import Dsig.Tactics.StdAxioms

namespace PanZk.ZkLean.VkRefinement

set_option autoImplicit false

/-! ## Canonical programs -/

inductive Reg where
  | r0
  | r1
  | r2

inductive Exp where
  | reg (r : Reg)
  | lit (n : Nat)
  | add (a b : Exp)
  | mul (a b : Exp)
  /-- Subtraction that stops at zero. -/
  | sub (a b : Exp)

inductive Cmd where
  | skip
  | set (r : Reg) (e : Exp)
  | seq (c d : Cmd)
  /-- `c` when `a ≤ b`, otherwise `d`. -/
  | ifLe (a b : Exp) (c d : Cmd)
  /-- The run stops with no output unless `a ≤ b`. -/
  | assertLe (a b : Exp)
  /-- `body`, as many times as `n` evaluates to on entry. -/
  | loop (n : Exp) (body : Cmd)

/-- A program: its body, run from `(input, 0, 0)`, and its output expression. -/
inductive CanonProg where
  | mk (body : Cmd) (out : Exp)

inductive St where
  | mk (a b c : Nat)

/-! ## Circuits -/

inductive Wire where
  /-- The row's input pin. -/
  | inp
  /-- The row's output pin. -/
  | out
  /-- Private witness wire `i` of the row. -/
  | wit (i : Nat)
  | lit (n : Nat)

inductive Gate where
  /-- `a * b = c`. -/
  | mul (a b c : Wire)
  /-- `a + b = c`. -/
  | add (a b c : Wire)

inductive Gates where
  | nil
  | cons (g : Gate) (rest : Gates)

/-- `rows` copies of `gates`, chained from the public input to the public output. -/
inductive CircuitDesc where
  | mk (rows : Nat) (gates : Gates)

/-- A program and the circuit offered for it. -/
inductive Claim where
  | mk (prog : CanonProg) (vk : CircuitDesc)

noncomputable section

/-! ## Semantics (public) -/

def add (a b : Nat) : Nat := Nat.rec (motive := fun _ => Nat) a (fun _ r => Nat.succ r) b

def mul (a b : Nat) : Nat := Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ r => add r a) b

def pred (a : Nat) : Nat := Nat.rec (motive := fun _ => Nat) Nat.zero (fun n _ => n) a

/-- `a - b`, stopping at zero: `a ≤ b` exactly when `sub a b` is zero. -/
def sub (a b : Nat) : Nat := Nat.rec (motive := fun _ => Nat) a (fun _ r => pred r) b

def getReg (r : Reg) (s : St) : Nat :=
  St.rec (motive := fun _ => Nat) (fun a b c => Reg.rec (motive := fun _ => Nat) a b c r) s

def setReg (r : Reg) (v : Nat) (s : St) : St :=
  St.rec (motive := fun _ => St)
    (fun a b c => Reg.rec (motive := fun _ => St) (St.mk v b c) (St.mk a v c) (St.mk a b v) r) s

def evalE (e : Exp) (s : St) : Nat :=
  Exp.rec (motive := fun _ => Nat) (fun r => getReg r s) (fun n => n)
    (fun _ _ va vb => add va vb) (fun _ _ va vb => mul va vb) (fun _ _ va vb => sub va vb) e

/-- Run a command. `none`: an assertion failed. -/
def exec (c : Cmd) : St → Option St :=
  Cmd.rec (motive := fun _ => St → Option St)
    (fun s => Option.some s)
    (fun r e s => Option.some (setReg r (evalE e s) s))
    (fun _ _ ec ed s => Option.rec (motive := fun _ => Option St) Option.none ed (ec s))
    (fun a b _ _ ec ed s =>
      Nat.rec (motive := fun _ => Option St) (ec s) (fun _ _ => ed s) (sub (evalE a s) (evalE b s)))
    (fun a b s =>
      Nat.rec (motive := fun _ => Option St) (Option.some s) (fun _ _ => Option.none)
        (sub (evalE a s) (evalE b s)))
    (fun n _ eb s =>
      Nat.rec (motive := fun _ => Option St) (Option.some s)
        (fun _ r => Option.rec (motive := fun _ => Option St) Option.none eb r) (evalE n s))
    c

/-- **The canonical semantics**: the output of `p` on `input`. -/
def ExecCanon (p : CanonProg) (input : Nat) : Option Nat :=
  CanonProg.rec (motive := fun _ => Option Nat)
    (fun body out =>
      Option.rec (motive := fun _ => Option Nat) Option.none (fun s => Option.some (evalE out s))
        (exec body (St.mk input Nat.zero Nat.zero))) p

/-- The value of a wire in a row with input pin `i`, output pin `o` and private wires `w`. -/
def wireVal (i o : Nat) (w : Nat → Nat) (x : Wire) : Nat :=
  Wire.rec (motive := fun _ => Nat) i o w (fun n => n) x

def gateSat (i o : Nat) (w : Nat → Nat) (g : Gate) : Prop :=
  Gate.rec (motive := fun _ => Prop)
    (fun a b c => mul (wireVal i o w a) (wireVal i o w b) = wireVal i o w c)
    (fun a b c => add (wireVal i o w a) (wireVal i o w b) = wireVal i o w c) g

def gatesSat (i o : Nat) (w : Nat → Nat) (gs : Gates) : Prop :=
  Gates.rec (motive := fun _ => Prop) True (fun g _ ih => And (gateSat i o w g) ih) gs

/-- `k` chained rows take `a` to `b`: row `j` reads the output of row `j - 1`. -/
def rowsSat (gs : Gates) (w : Nat → Nat → Nat) (k : Nat) (a : Nat) : Nat → Prop :=
  Nat.rec (motive := fun _ => Nat → Prop) (fun b => a = b)
    (fun j ih b => Exists (fun m => And (ih m) (gatesSat m b (w j) gs))) k

/-- **The constraint semantics**: `wit j i` is private wire `i` of row `j`. -/
def CircuitSat (vk : CircuitDesc) (input output : Nat) (wit : Nat → Nat → Nat) : Prop :=
  CircuitDesc.rec (motive := fun _ => Prop) (fun rows gs => rowsSat gs wit rows input output) vk

/-- No forged output: a satisfying assignment's output is the program's. -/
def VkSound (p : CanonProg) (vk : CircuitDesc) : Prop :=
  ∀ (input output : Nat) (wit : Nat → Nat → Nat),
    CircuitSat vk input output wit → ExecCanon p input = Option.some output

/-- No dead circuit: every output of the program has a satisfying assignment. -/
def VkComplete (p : CanonProg) (vk : CircuitDesc) : Prop :=
  ∀ (input output : Nat), ExecCanon p input = Option.some output →
    Exists (fun wit : Nat → Nat → Nat => CircuitSat vk input output wit)

/-- **The public statement about a program and a circuit.** -/
def VkRefinesStatement (p : CanonProg) (vk : CircuitDesc) : Prop := And (VkSound p vk) (VkComplete p vk)

/-- The statement about a claim: the head of every goal over this interface. -/
def VkAdmits (c : Claim) : Prop :=
  Claim.rec (motive := fun _ => Prop) (fun p vk => VkRefinesStatement p vk) c

/-- The statement without soundness: the head of every goal over the weakened interface. -/
def WeakVkAdmits (c : Claim) : Prop :=
  Claim.rec (motive := fun _ => Prop) (fun p vk => VkComplete p vk) c

end

local notation "Z" => Nat.zero
local notation "S" => Nat.succ
local notation "one" => Nat.succ Nat.zero

/-! ## The programs and circuits (closed constructor terms) -/

/-- `y + 1` for the register `y = r1`. -/
local notation "y1E" => Exp.add (Exp.reg Reg.r1) (Exp.lit one)
/-- One step of the square-root search: `if (y + 1)² ≤ x then y := y + 1`. -/
local notation "isqrtBody" =>
  Cmd.ifLe (Exp.mul y1E y1E) (Exp.reg Reg.r0) (Cmd.set Reg.r1 y1E) Cmd.skip
/-- `y := 0; x times: if (y + 1)² ≤ x then y := y + 1; output y`. -/
local notation "isqrtProg" => CanonProg.mk (Cmd.loop (Exp.reg Reg.r0) isqrtBody) (Exp.reg Reg.r1)

/-- `out² = w0`, `w0 + w1 = x`, `out + 1 = w2`, `w2² = w3`, `x + w4 = w5`, `w5 + 1 = w3`. -/
local notation "isqrtGates" =>
  Gates.cons (Gate.mul Wire.out Wire.out (Wire.wit Z))
    (Gates.cons (Gate.add (Wire.wit Z) (Wire.wit one) Wire.inp)
      (Gates.cons (Gate.add Wire.out (Wire.lit one) (Wire.wit (S one)))
        (Gates.cons (Gate.mul (Wire.wit (S one)) (Wire.wit (S one)) (Wire.wit (S (S one))))
          (Gates.cons (Gate.add Wire.inp (Wire.wit (S (S (S one)))) (Wire.wit (S (S (S (S one))))))
            (Gates.cons (Gate.add (Wire.wit (S (S (S (S one))))) (Wire.lit one) (Wire.wit (S (S one))))
              Gates.nil)))))
local notation "isqrtVk" => CircuitDesc.mk one isqrtGates

/-- The square-root circuit without its upper bound: `out² = w0`, `w0 + w1 = x`. -/
local notation "underGates" =>
  Gates.cons (Gate.mul Wire.out Wire.out (Wire.wit Z))
    (Gates.cons (Gate.add (Wire.wit Z) (Wire.wit one) Wire.inp) Gates.nil)
local notation "underVk" => CircuitDesc.mk one underGates

/-- `1 + 0 = 0`. -/
local notation "deadVk" =>
  CircuitDesc.mk one (Gates.cons (Gate.add (Wire.lit one) (Wire.lit Z) (Wire.lit Z)) Gates.nil)

/-- One debit: `assert amt ≤ bal; bal := bal - amt`. -/
local notation "debitBody(" amt ")" =>
  Cmd.seq (Cmd.assertLe (Exp.lit amt) (Exp.reg Reg.r0))
    (Cmd.set Reg.r0 (Exp.sub (Exp.reg Reg.r0) (Exp.lit amt)))
local notation "debitProg(" k ", " amt ")" =>
  CanonProg.mk (Cmd.loop (Exp.lit k) debitBody(amt)) (Exp.reg Reg.r0)

/-- One debit as a row: `amt + out = inp`. -/
local notation "debitStep(" amt ")" => Gates.cons (Gate.add (Wire.lit amt) Wire.out Wire.inp) Gates.nil
/-- The loop unrolled: `k` rows. -/
local notation "debitNaiveVk(" k ", " amt ")" => CircuitDesc.mk k debitStep(amt)
/-- The whole batch in one row: `amt * k = w0`, `w0 + out = inp`. -/
local notation "debitVk(" k ", " amt ")" =>
  CircuitDesc.mk one
    (Gates.cons (Gate.mul (Wire.lit amt) (Wire.lit k) (Wire.wit Z))
      (Gates.cons (Gate.add (Wire.wit Z) Wire.out Wire.inp) Gates.nil))

/-! ## The proofs (private) -/

namespace Proofs

noncomputable section

theorem symm {a b : Nat} (h : a = b) : b = a := Eq.rec (motive := fun x _ => x = a) rfl h

theorem trans {a b c : Nat} (h₁ : a = b) (h₂ : b = c) : a = c :=
  Eq.rec (motive := fun x _ => a = x) h₁ h₂

theorem transO {a b c : Option Nat} (h₁ : a = b) (h₂ : b = c) : a = c :=
  Eq.rec (motive := fun x _ => a = x) h₁ h₂

theorem transS {a b c : Option St} (h₁ : a = b) (h₂ : b = c) : a = c :=
  Eq.rec (motive := fun x _ => a = x) h₁ h₂

/-- `0 = n + 1` proves anything. -/
theorem zero_ne_succ (t : Nat) (P : Prop) (h : Z = S t) : P :=
  Eq.rec (motive := fun n _ => Nat.rec (motive := fun _ => Prop) (Z = Z) (fun _ _ => P) n) rfl h

theorem noneS_ne_some (s : St) (P : Prop) (h : @Option.none St = Option.some s) : P :=
  Eq.rec (motive := fun o _ => Option.rec (motive := fun _ => Prop) (Z = Z) (fun _ => P) o) rfl h

theorem none_ne_some (n : Nat) (P : Prop) (h : @Option.none Nat = Option.some n) : P :=
  Eq.rec (motive := fun o _ => Option.rec (motive := fun _ => Prop) (Z = Z) (fun _ => P) o) rfl h

theorem some_inj {a b : Nat} (h : Option.some a = Option.some b) : a = b :=
  congrArg (fun o => Option.rec (motive := fun _ => Nat) a (fun v => v) o) h

/-! ### Addition and truncated subtraction -/

theorem zero_add (n : Nat) : add Z n = n :=
  Nat.rec (motive := fun n => add Z n = n) rfl (fun _ ih => congrArg Nat.succ ih) n

theorem succ_add (a b : Nat) : add (S a) b = S (add a b) :=
  Nat.rec (motive := fun b => add (S a) b = S (add a b)) rfl (fun _ ih => congrArg Nat.succ ih) b

theorem add_comm (a b : Nat) : add a b = add b a :=
  Nat.rec (motive := fun b => add a b = add b a) (symm (zero_add a))
    (fun b ih => trans (congrArg Nat.succ ih) (symm (succ_add b a))) b

theorem add_assoc (a b c : Nat) : add (add a b) c = add a (add b c) :=
  Nat.rec (motive := fun c => add (add a b) c = add a (add b c)) rfl
    (fun _ ih => congrArg Nat.succ ih) c

/-- `(b + s + 1) - b = s + 1`. -/
theorem sub_succ_add (b : Nat) : ∀ s, sub (S (add b s)) b = S s :=
  Nat.rec (motive := fun b => ∀ s, sub (S (add b s)) b = S s)
    (fun s => congrArg Nat.succ (zero_add s))
    (fun b ih s =>
      trans (congrArg (fun t => pred (sub (S t) b)) (succ_add b s)) (congrArg pred (ih (S s)))) b

theorem sub_self (a : Nat) : sub a a = Z :=
  Nat.rec (motive := fun a => sub a a = Z) rfl (fun n _ => congrArg pred (sub_succ_add n Z)) a

/-- `a - (a + s) = 0`: the comparison `a ≤ a + s` succeeds. -/
theorem sub_add_right (a s : Nat) : sub a (add a s) = Z :=
  Nat.rec (motive := fun s => sub a (add a s) = Z) (sub_self a) (fun _ ih => congrArg pred ih) s

/-- `(a + s) - a = s`. -/
theorem add_sub_cancel (a : Nat) : ∀ s, sub (add a s) a = s :=
  Nat.rec (motive := fun a => ∀ s, sub (add a s) a = s) (fun s => zero_add s)
    (fun a _ s =>
      trans (congrArg (fun t => pred (sub t a)) (succ_add a s)) (congrArg pred (sub_succ_add a s))) a

theorem pred_eq_succ (t : Nat) (n : Nat) : pred n = S t → n = S (S t) :=
  Nat.rec (motive := fun n => pred n = S t → n = S (S t))
    (fun h => zero_ne_succ t (Z = S (S t)) h) (fun n _ h => congrArg (a₁ := pred (S n)) (a₂ := S t) Nat.succ h) n

/-- `a - b = t + 1` gives `a = b + t + 1`: the comparison `a ≤ b` fails with its excess. -/
theorem sub_eq_succ (b : Nat) : ∀ a t, sub a b = S t → a = S (add b t) :=
  Nat.rec (motive := fun b => ∀ a t, sub a b = S t → a = S (add b t))
    (fun _ t h => trans h (congrArg Nat.succ (symm (zero_add t))))
    (fun b ih a t h =>
      trans (ih a (S t) (pred_eq_succ t (sub a b) h)) (congrArg Nat.succ (symm (succ_add b t)))) b

/-- `a - b = 0` gives the slack `s` with `a + s = b`. -/
theorem sub_eq_zero (b : Nat) : ∀ a, sub a b = Z → Exists (fun s => add a s = b) :=
  Nat.rec (motive := fun b => ∀ a, sub a b = Z → Exists (fun s => add a s = b))
    (fun _ h => Exists.intro Z h)
    (fun b ih a h =>
      Nat.rec (motive := fun n => sub a b = n → pred n = Z → Exists (fun s => add a s = S b))
        (fun e _ =>
          Exists.rec (motive := fun _ => Exists (fun s => add a s = S b))
            (fun s hs => Exists.intro (S s) (congrArg Nat.succ hs)) (ih a e))
        (fun n _ e hp =>
          Exists.intro Z (trans (sub_eq_succ b a n e) (congrArg (fun t => S (add b t)) hp)))
        (sub a b) rfl h) b

/-! ### The batch debit -/

/-- The loop of `exec (Cmd.loop _ body)`, as a function of its count. -/
def iter (body : Cmd) (s : St) (k : Nat) : Option St :=
  Nat.rec (motive := fun _ => Option St) (Option.some s)
    (fun _ r => Option.rec (motive := fun _ => Option St) Option.none (exec body) r) k

/-- The output expression applied to a final state. -/
def outOf (e : Exp) (r : Option St) : Option Nat :=
  Option.rec (motive := fun _ => Option Nat) Option.none (fun s => Option.some (evalE e s)) r

/-- One debit of a sufficient balance. -/
theorem debit_body (amt s y z : Nat) :
    exec debitBody(amt) (St.mk (add amt s) y z) = Option.some (St.mk s y z) :=
  transS
    (congrArg
      (fun t => Option.rec (motive := fun _ => Option St) Option.none
        (exec (Cmd.set Reg.r0 (Exp.sub (Exp.reg Reg.r0) (Exp.lit amt))))
        (Nat.rec (motive := fun _ => Option St) (Option.some (St.mk (add amt s) y z))
          (fun _ _ => Option.none) t))
      (sub_add_right amt s))
    (congrArg (fun t => Option.some (St.mk t y z)) (add_sub_cancel amt s))

/-- `k` debits from `amt * k + s` leave `s`. -/
theorem debit_run (amt y z : Nat) (k : Nat) :
    ∀ s, iter debitBody(amt) (St.mk (add (mul amt k) s) y z) k = Option.some (St.mk s y z) :=
  Nat.rec
    (motive := fun k => ∀ s,
      iter debitBody(amt) (St.mk (add (mul amt k) s) y z) k = Option.some (St.mk s y z))
    (fun s => congrArg (fun t => Option.some (St.mk t y z)) (zero_add s))
    (fun k ih s =>
      transS
        (congrArg
          (fun t => Option.rec (motive := fun _ => Option St) Option.none (exec debitBody(amt))
            (iter debitBody(amt) (St.mk t y z) k))
          (add_assoc (mul amt k) amt s))
        (transS
          (congrArg
            (fun r => Option.rec (motive := fun _ => Option St) Option.none (exec debitBody(amt)) r)
            (ih (add amt s)))
          (debit_body amt s y z))) k

/-- A debit that went through took `amt` off the balance. -/
theorem debit_body_inv (amt : Nat) (sm st' : St) :
    exec debitBody(amt) sm = Option.some st' → add amt (getReg Reg.r0 st') = getReg Reg.r0 sm :=
  St.rec
    (motive := fun sm => exec debitBody(amt) sm = Option.some st' →
      add amt (getReg Reg.r0 st') = getReg Reg.r0 sm)
    (fun m y z =>
      Nat.rec
        (motive := fun t => sub amt m = t →
          Option.rec (motive := fun _ => Option St) Option.none
            (exec (Cmd.set Reg.r0 (Exp.sub (Exp.reg Reg.r0) (Exp.lit amt))))
            (Nat.rec (motive := fun _ => Option St) (Option.some (St.mk m y z))
              (fun _ _ => Option.none) t) = Option.some st' →
          add amt (getReg Reg.r0 st') = m)
        (fun e h =>
          Exists.rec (motive := fun _ => add amt (getReg Reg.r0 st') = m)
            (fun s hs =>
              trans
                (congrArg (fun t => add amt t)
                  (trans
                    (symm (congrArg
                      (fun o => Option.rec (motive := fun _ => Nat) Z (fun s => getReg Reg.r0 s) o) h))
                    (Eq.rec (motive := fun m' _ => sub m' amt = s) (add_sub_cancel amt s) hs)))
                hs)
            (sub_eq_zero m amt e))
        (fun _ _ _ h => noneS_ne_some st' (add amt (getReg Reg.r0 st') = m) h)
        (sub amt m) rfl) sm

/-- `k` debits that all went through took `amt * k` off the balance. -/
theorem debit_inv (amt b y z : Nat) (k : Nat) :
    ∀ st', iter debitBody(amt) (St.mk b y z) k = Option.some st' →
      add (mul amt k) (getReg Reg.r0 st') = b :=
  Nat.rec
    (motive := fun k => ∀ st', iter debitBody(amt) (St.mk b y z) k = Option.some st' →
      add (mul amt k) (getReg Reg.r0 st') = b)
    (fun st' h =>
      Eq.rec (motive := fun o _ =>
          add Z (Option.rec (motive := fun _ => Nat) b (fun s => getReg Reg.r0 s) o) = b)
        (zero_add b) h)
    (fun k ih st' =>
      Option.rec
        (motive := fun r => iter debitBody(amt) (St.mk b y z) k = r →
          Option.rec (motive := fun _ => Option St) Option.none (exec debitBody(amt)) r
            = Option.some st' →
          add (add (mul amt k) amt) (getReg Reg.r0 st') = b)
        (fun _ h => noneS_ne_some st' (add (add (mul amt k) amt) (getReg Reg.r0 st') = b) h)
        (fun sm e h =>
          trans (add_assoc (mul amt k) amt (getReg Reg.r0 st'))
            (trans (congrArg (fun t => add (mul amt k) t) (debit_body_inv amt sm st' h)) (ih sm e)))
        (iter debitBody(amt) (St.mk b y z) k) rfl) k

/-- The program's output is what is left of `amt * k + out`. -/
theorem debit_exec (k amt bal out : Nat) (h : add (mul amt k) out = bal) :
    ExecCanon debitProg(k, amt) bal = Option.some out :=
  transO
    (congrArg (fun b => outOf (Exp.reg Reg.r0) (iter debitBody(amt) (St.mk b Z Z) k)) (symm h))
    (congrArg (fun r => outOf (Exp.reg Reg.r0) r) (debit_run amt Z Z k out))

/-- An output of the program is what is left of the balance after `amt * k`. -/
theorem debit_exec_inv (k amt bal out : Nat) :
    ExecCanon debitProg(k, amt) bal = Option.some out → add (mul amt k) out = bal :=
  Option.rec
    (motive := fun r => iter debitBody(amt) (St.mk bal Z Z) k = r →
      outOf (Exp.reg Reg.r0) r = Option.some out → add (mul amt k) out = bal)
    (fun _ h => none_ne_some out (add (mul amt k) out = bal) h)
    (fun st' e h =>
      Eq.rec (motive := fun o _ => add (mul amt k) o = bal) (debit_inv amt bal Z Z k st' e)
        (some_inj h))
    (iter debitBody(amt) (St.mk bal Z Z) k) rfl

theorem debit_sound (k amt : Nat) : VkSound debitProg(k, amt) debitVk(k, amt) :=
  fun bal out w h =>
    Exists.rec (motive := fun _ => ExecCanon debitProg(k, amt) bal = Option.some out)
      (fun m hm =>
        And.rec (motive := fun _ => ExecCanon debitProg(k, amt) bal = Option.some out)
          (fun e g =>
            And.rec (motive := fun _ => ExecCanon debitProg(k, amt) bal = Option.some out)
              (fun g1 g2 =>
                And.rec (motive := fun _ => ExecCanon debitProg(k, amt) bal = Option.some out)
                  (fun g2' _ =>
                    debit_exec k amt bal out
                      (trans (congrArg (fun t => add t out) g1) (trans g2' (symm e))))
                  g2)
              g)
          hm)
      h

theorem debit_complete (k amt : Nat) : VkComplete debitProg(k, amt) debitVk(k, amt) :=
  fun bal out h =>
    Exists.intro (fun _ _ => mul amt k)
      (Exists.intro bal
        (And.intro rfl
          (And.intro rfl (And.intro (debit_exec_inv k amt bal out h) True.intro))))

/-- **The batch circuit refines the debit loop**, for every count and amount. -/
theorem debit_admitted (k amt : Nat) : VkAdmits (Claim.mk debitProg(k, amt) debitVk(k, amt)) :=
  And.intro (debit_sound k amt) (debit_complete k amt)

/-- `k` unrolled rows take off `amt * k`. -/
theorem naive_fwd (amt a : Nat) (w : Nat → Nat → Nat) (k : Nat) :
    ∀ b, rowsSat debitStep(amt) w k a b → add (mul amt k) b = a :=
  Nat.rec (motive := fun k => ∀ b, rowsSat debitStep(amt) w k a b → add (mul amt k) b = a)
    (fun b h => trans (zero_add b) (symm h))
    (fun k ih b h =>
      Exists.rec (motive := fun _ => add (add (mul amt k) amt) b = a)
        (fun m hm =>
          And.rec (motive := fun _ => add (add (mul amt k) amt) b = a)
            (fun h1 g =>
              And.rec (motive := fun _ => add (add (mul amt k) amt) b = a)
                (fun g1 _ =>
                  trans (add_assoc (mul amt k) amt b)
                    (trans (congrArg (fun t => add (mul amt k) t) g1) (ih m h1)))
                g)
            hm)
        h) k

/-- `k` unrolled rows are satisfied from `amt * k + b` to `b`. -/
theorem naive_bwd (amt : Nat) (w : Nat → Nat → Nat) (k : Nat) :
    ∀ b, rowsSat debitStep(amt) w k (add (mul amt k) b) b :=
  Nat.rec (motive := fun k => ∀ b, rowsSat debitStep(amt) w k (add (mul amt k) b) b)
    (fun b => zero_add b)
    (fun k ih b =>
      Exists.intro (add amt b)
        (And.intro
          (Eq.rec (motive := fun a _ => rowsSat debitStep(amt) w k a (add amt b)) (ih (add amt b))
            (symm (add_assoc (mul amt k) amt b)))
          (And.intro rfl True.intro))) k

/-- **The unrolled circuit refines the debit loop too**: a second key for the same program. -/
theorem debit_naive_admitted (k amt : Nat) :
    VkAdmits (Claim.mk debitProg(k, amt) debitNaiveVk(k, amt)) :=
  And.intro
    (fun bal out w h => debit_exec k amt bal out (naive_fwd amt bal w k out h))
    (fun bal out h =>
      Exists.intro (fun _ _ => Z)
        (Eq.rec (motive := fun a _ => rowsSat debitStep(amt) (fun _ _ => Z) k a out)
          (naive_bwd amt (fun _ _ => Z) k out) (debit_exec_inv k amt bal out h)))

/-! ### The integer square root -/

theorem andL {a b : Prop} (h : And a b) : a := And.rec (motive := fun _ => a) (fun l _ => l) h

theorem andR {a b : Prop} (h : And a b) : b := And.rec (motive := fun _ => b) (fun _ r => r) h

/-- `a ≤ b`, with its slack. -/
def Le (a b : Nat) : Prop := Exists (fun s => add a s = b)

/-- `(j + 1)² > x`, with its excess. -/
def Over (x j : Nat) : Prop := Exists (fun s => mul (S j) (S j) = S (add x s))

theorem le_trans {a b c : Nat} (h₁ : Le a b) (h₂ : Le b c) : Le a c :=
  Exists.rec (motive := fun _ => Le a c)
    (fun s hs =>
      Exists.rec (motive := fun _ => Le a c)
        (fun t ht =>
          Exists.intro (add s t)
            (trans (symm (add_assoc a s t)) (trans (congrArg (fun u => add u t) hs) ht)))
        h₂)
    h₁

theorem add_right_comm (a b c : Nat) : add (add a b) c = add (add a c) b :=
  trans (add_assoc a b c)
    (trans (congrArg (fun t => add a t) (add_comm b c)) (symm (add_assoc a c b)))

theorem succ_mul (a : Nat) (b : Nat) : mul (S a) b = add (mul a b) b :=
  Nat.rec (motive := fun b => mul (S a) b = add (mul a b) b) rfl
    (fun b ih =>
      congrArg Nat.succ
        (trans (congrArg (fun t => add t a) ih) (add_right_comm (mul a b) b a))) b

/-- `(n + 1)² = n² + (n + (n + 1))`. -/
theorem sq_succ (n : Nat) : mul (S n) (S n) = add (mul n n) (add n (S n)) :=
  trans (congrArg (fun t => add t (S n)) (succ_mul n n)) (add_assoc (mul n n) n (S n))

/-- Squaring is monotone: `a² ≤ (a + d)²`. -/
theorem sq_mono (a : Nat) (d : Nat) : Le (mul a a) (mul (add a d) (add a d)) :=
  Nat.rec (motive := fun d => Le (mul a a) (mul (add a d) (add a d)))
    (Exists.intro Z rfl)
    (fun d ih =>
      le_trans ih (Exists.intro (add (add a d) (S (add a d))) (symm (sq_succ (add a d))))) d

theorem le_self_sq (y : Nat) : Le y (mul y y) :=
  Nat.rec (motive := fun y => Le y (mul y y)) (Exists.intro Z rfl)
    (fun n _ => Exists.intro (mul (S n) n) (add_comm (S n) (mul (S n) n))) y

/-- `(x + 1)² > x`. -/
theorem over_self (x : Nat) : Over x x :=
  Exists.intro (mul (S x) x) (congrArg Nat.succ (add_comm (mul (S x) x) x))

/-- A step of the search while `(y + 1)² ≤ x`: `y` goes up. -/
theorem isqrt_step_le (x y z s : Nat) (h : add (mul (S y) (S y)) s = x) :
    exec isqrtBody (St.mk x y z) = Option.some (St.mk x (S y) z) :=
  congrArg
    (fun t => Nat.rec (motive := fun _ => Option St) (Option.some (St.mk x (S y) z))
      (fun _ _ => Option.some (St.mk x y z)) t)
    (Eq.rec (motive := fun x' _ => sub (mul (S y) (S y)) x' = Z)
      (sub_add_right (mul (S y) (S y)) s) h)

/-- A step of the search once `(y + 1)² > x`: `y` stays. -/
theorem isqrt_step_gt (x y z s : Nat) (h : mul (S y) (S y) = S (add x s)) :
    exec isqrtBody (St.mk x y z) = Option.some (St.mk x y z) :=
  congrArg
    (fun t => Nat.rec (motive := fun _ => Option St) (Option.some (St.mk x (S y) z))
      (fun _ _ => Option.some (St.mk x y z)) t)
    (Eq.rec (motive := fun q _ => sub q x = S s) (sub_succ_add x s) (symm h))

/-- Below the root the search has counted every step. -/
theorem isqrt_low (x y : Nat) (hP : Le (mul y y) x) (k : Nat) :
    ∀ d, add k d = y → iter isqrtBody (St.mk x Z Z) k = Option.some (St.mk x k Z) :=
  Nat.rec
    (motive := fun k => ∀ d, add k d = y →
      iter isqrtBody (St.mk x Z Z) k = Option.some (St.mk x k Z))
    (fun _ _ => rfl)
    (fun k ih d h =>
      Exists.rec
        (motive := fun _ => iter isqrtBody (St.mk x Z Z) (S k) = Option.some (St.mk x (S k) Z))
        (fun s hs =>
          transS
            (congrArg
              (fun r => Option.rec (motive := fun _ => Option St) Option.none (exec isqrtBody) r)
              (ih (S d) (trans (symm (succ_add k d)) h)))
            (isqrt_step_le x k Z s hs))
        (le_trans
          (Eq.rec (motive := fun y' _ => Le (mul (S k) (S k)) (mul y' y')) (sq_mono (S k) d) h)
          hP)) k

/-- From the root on the search stays at the root. -/
theorem isqrt_high (x y : Nat) (hP : Le (mul y y) x) (hQ : Over x y) (m : Nat) :
    iter isqrtBody (St.mk x Z Z) (add y m) = Option.some (St.mk x y Z) :=
  Nat.rec
    (motive := fun m => iter isqrtBody (St.mk x Z Z) (add y m) = Option.some (St.mk x y Z))
    (isqrt_low x y hP y Z rfl)
    (fun m ih =>
      Exists.rec
        (motive := fun _ =>
          iter isqrtBody (St.mk x Z Z) (S (add y m)) = Option.some (St.mk x y Z))
        (fun s hs =>
          transS
            (congrArg
              (fun r => Option.rec (motive := fun _ => Option St) Option.none (exec isqrtBody) r)
              ih)
            (isqrt_step_gt x y Z s hs))
        hQ) m

/-- The program outputs the `y` with `y² ≤ x < (y + 1)²`. -/
theorem isqrt_exec (x y : Nat) (hP : Le (mul y y) x) (hQ : Over x y) :
    ExecCanon isqrtProg x = Option.some y :=
  Exists.rec (motive := fun _ => ExecCanon isqrtProg x = Option.some y)
    (fun m hm =>
      Eq.rec
        (motive := fun x' _ =>
          outOf (Exp.reg Reg.r1) (iter isqrtBody (St.mk x Z Z) x') = Option.some y)
        (congrArg (fun r => outOf (Exp.reg Reg.r1) r) (isqrt_high x y hP hQ m)) hm)
    (le_trans (le_self_sq y) hP)

/-- The search after `k` steps: at some `j` with `j² ≤ x`, and either `j = k` or `(j + 1)² > x`. -/
def Inv (x k : Nat) : Prop :=
  Exists (fun j =>
    And (iter isqrtBody (St.mk x Z Z) k = Option.some (St.mk x j Z))
      (And (Le (mul j j) x) (Or (j = k) (Over x j))))

theorem inv_step (x k j : Nat) (hi : iter isqrtBody (St.mk x Z Z) k = Option.some (St.mk x j Z))
    (hP : Le (mul j j) x) (hO : Or (j = k) (Over x j)) : Inv x (S k) :=
  Nat.rec (motive := fun t => sub (mul (S j) (S j)) x = t → Inv x (S k))
    (fun e =>
      Exists.rec (motive := fun _ => Inv x (S k))
        (fun s hs =>
          Exists.intro (S j)
            (And.intro
              (transS
                (congrArg
                  (fun r => Option.rec (motive := fun _ => Option St) Option.none (exec isqrtBody) r)
                  hi)
                (isqrt_step_le x j Z s hs))
              (And.intro (Exists.intro s hs)
                (Or.rec (motive := fun _ => Or (S j = S k) (Over x (S j)))
                  (fun hjk => Or.inl (congrArg Nat.succ hjk))
                  (fun ho =>
                    Exists.rec (motive := fun _ => Or (S j = S k) (Over x (S j)))
                      (fun s' hs' =>
                        zero_ne_succ s' (Or (S j = S k) (Over x (S j)))
                          (trans (symm e)
                            (Eq.rec (motive := fun q _ => sub q x = S s') (sub_succ_add x s')
                              (symm hs'))))
                      ho)
                  hO))))
        (sub_eq_zero x (mul (S j) (S j)) e))
    (fun t _ e =>
      Exists.intro j
        (And.intro
          (transS
            (congrArg
              (fun r => Option.rec (motive := fun _ => Option St) Option.none (exec isqrtBody) r)
              hi)
            (isqrt_step_gt x j Z t (sub_eq_succ x (mul (S j) (S j)) t e)))
          (And.intro hP (Or.inr (Exists.intro t (sub_eq_succ x (mul (S j) (S j)) t e))))))
    (sub (mul (S j) (S j)) x) rfl

theorem inv_all (x : Nat) (k : Nat) : Inv x k :=
  Nat.rec (motive := fun k => Inv x k)
    (Exists.intro Z (And.intro rfl (And.intro (Exists.intro x (zero_add x)) (Or.inl rfl))))
    (fun k ih =>
      Exists.rec (motive := fun _ => Inv x (S k))
        (fun j hj => inv_step x k j (andL hj) (andL (andR hj)) (andR (andR hj))) ih) k

/-- An output `y` of the program has `y² ≤ x < (y + 1)²`. -/
theorem isqrt_exec_inv (x y : Nat) (h : ExecCanon isqrtProg x = Option.some y) :
    And (Le (mul y y) x) (Over x y) :=
  Exists.rec (motive := fun _ => And (Le (mul y y) x) (Over x y))
    (fun j hj =>
      Eq.rec (motive := fun y' _ => And (Le (mul y' y') x) (Over x y'))
        (And.intro (andL (andR hj))
          (Or.rec (motive := fun _ => Over x j)
            (fun hjx => Eq.rec (motive := fun j' _ => Over x j') (over_self x) (symm hjx))
            (fun ho => ho) (andR (andR hj))))
        (some_inj
          (Eq.rec (motive := fun o _ => outOf (Exp.reg Reg.r1) o = Option.some y) h (andL hj))))
    (inv_all x x)

theorem isqrt_sound : VkSound isqrtProg isqrtVk :=
  fun x y w h =>
    Exists.rec (motive := fun _ => ExecCanon isqrtProg x = Option.some y)
      (fun m hm =>
        isqrt_exec x y
          (Exists.intro (w Z one)
            (trans (congrArg (fun t => add t (w Z one)) (andL (andR hm)))
              (trans (andL (andR (andR hm))) (symm (andL hm)))))
          (Exists.intro (w Z (S (S (S one))))
            (trans
              (Eq.rec (motive := fun v _ => mul (S y) (S y) = mul v v) rfl
                (andL (andR (andR (andR hm)))))
              (trans (andL (andR (andR (andR (andR hm)))))
                (trans (symm (andL (andR (andR (andR (andR (andR (andR hm))))))))
                  (congrArg Nat.succ
                    (trans (symm (andL (andR (andR (andR (andR (andR hm)))))))
                      (congrArg (fun t => add t (w Z (S (S (S one))))) (symm (andL hm))))))))))
      h

/-- The six private wires of `isqrtVk` for the root `y` of `x` with slack `s₁` and excess `s₂`. -/
def isqrtWires (x y s₁ s₂ : Nat) : Nat → Nat → Nat := fun _ i =>
  Nat.rec (motive := fun _ => Nat) (mul y y)
    (fun i _ => Nat.rec (motive := fun _ => Nat) s₁
      (fun i _ => Nat.rec (motive := fun _ => Nat) (S y)
        (fun i _ => Nat.rec (motive := fun _ => Nat) (mul (S y) (S y))
          (fun i _ => Nat.rec (motive := fun _ => Nat) s₂ (fun _ _ => add x s₂) i) i) i) i) i

theorem isqrt_complete : VkComplete isqrtProg isqrtVk :=
  fun x y h =>
    Exists.rec (motive := fun _ => Exists (fun wit : Nat → Nat → Nat => CircuitSat isqrtVk x y wit))
      (fun s₁ h₁ =>
        Exists.rec
          (motive := fun _ => Exists (fun wit : Nat → Nat → Nat => CircuitSat isqrtVk x y wit))
          (fun s₂ h₂ =>
            Exists.intro (isqrtWires x y s₁ s₂)
              (Exists.intro x
                (And.intro rfl
                  (And.intro rfl
                    (And.intro h₁
                      (And.intro rfl
                        (And.intro rfl
                          (And.intro rfl (And.intro (symm h₂) True.intro)))))))))
          (andR (isqrt_exec_inv x y h)))
      (andL (isqrt_exec_inv x y h))

/-- **The six-gate circuit refines the square-root search.** -/
theorem isqrt_admitted : VkAdmits (Claim.mk isqrtProg isqrtVk) :=
  And.intro isqrt_sound isqrt_complete

/-- The circuit without its upper bound still has a witness for every output of the program. -/
theorem under_complete : VkComplete isqrtProg underVk :=
  fun x y h =>
    Exists.rec
      (motive := fun _ => Exists (fun wit : Nat → Nat → Nat => CircuitSat underVk x y wit))
      (fun s₁ h₁ =>
        Exists.intro (fun _ i => Nat.rec (motive := fun _ => Nat) (mul y y) (fun _ _ => s₁) i)
          (Exists.intro x (And.intro rfl (And.intro rfl (And.intro h₁ True.intro)))))
      (andL (isqrt_exec_inv x y h))

/-- **The weakened statement holds of the circuit without its upper bound.** -/
theorem under_weak_admitted : WeakVkAdmits (Claim.mk isqrtProg underVk) := under_complete

end

end Proofs

#assert_std_axioms Proofs.isqrt_admitted Proofs.debit_admitted Proofs.debit_naive_admitted
  Proofs.under_weak_admitted

/-! ## What the statement refuses

These are not exported: they say which claims have no proof at all. -/

local notation "nine" => S (S (S (S (S (S (S (S one)))))))

/-- Without the upper bound the circuit accepts `0` as the root of `9`: the output pin is `0`,
`0² = 0` and `0 + 9 = 9`, while the program outputs `3`. -/
theorem under_not_sound : ¬ VkSound isqrtProg underVk := by
  intro h
  have e := h nine Z (fun _ i => Nat.rec (motive := fun _ => Nat) Z (fun _ _ => nine) i)
    ⟨nine, rfl, rfl, rfl, True.intro⟩
  have r : ExecCanon isqrtProg nine = Option.some (S (S one)) := rfl
  cases Option.some.inj (r.symm.trans e)

/-- The circuit without its upper bound: the weakened statement holds of it and the statement
does not. -/
theorem under_weak_only :
    WeakVkAdmits (Claim.mk isqrtProg underVk) ∧ ¬ VkAdmits (Claim.mk isqrtProg underVk) :=
  ⟨Proofs.under_weak_admitted, fun h => under_not_sound h.1⟩

/-- A circuit nobody can satisfy is sound for every program: soundness alone admits it. -/
theorem dead_sound (p : CanonProg) : VkSound p deadVk := by
  intro i o w h
  obtain ⟨_, _, g, _⟩ := h
  cases (show S Z = Z from g)

/-- It is not complete: the square root of `0` is `0` and no assignment shows it. -/
theorem dead_not_complete : ¬ VkComplete isqrtProg deadVk := by
  intro h
  obtain ⟨_, _, _, g, _⟩ := h Z Z rfl
  cases (show S Z = Z from g)

theorem dead_not_admitted : ¬ VkAdmits (Claim.mk isqrtProg deadVk) :=
  fun h => dead_not_complete h.2

/-- A debit loop of at least one step of a positive amount stops on balance `0`. -/
theorem debit_zero_stops (k amt : Nat) (out : Nat) :
    ExecCanon debitProg(S k, S amt) Z ≠ Option.some out := by
  intro h
  have e := Proofs.debit_exec_inv (S k) (S amt) Z out h
  have e' : S (add (add (mul (S amt) k) amt) out) = Z :=
    (Proofs.succ_add (add (mul (S amt) k) amt) out).symm.trans e
  cases e'

/-- **A key admitted for one program is not a key for another**: the square-root circuit accepts
`(0, 0)`, where every debit loop of a positive amount stops. -/
theorem isqrtVk_not_debit (k amt : Nat) : ¬ VkRefinesStatement debitProg(S k, S amt) isqrtVk := by
  intro h
  obtain ⟨w, hw⟩ := Proofs.isqrt_complete Z Z rfl
  exact debit_zero_stops k amt Z (h.1 Z Z w hw)

/-- The batch-debit circuit is not a key for the square-root search: its witness for `(0, 0)`
makes `amt * k = 0`, and then it has none for `(4, 2)`. -/
theorem debitVk_not_isqrt (k amt : Nat) : ¬ VkRefinesStatement isqrtProg debitVk(k, amt) := by
  intro h
  obtain ⟨_, _, hm0, g0, g0', _⟩ := h.2 Z Z rfl
  obtain ⟨_, _, hm4, g4, g4', _⟩ := h.2 (S (S (S one))) (S one) rfl
  have z : mul amt k = Z := (g0.trans g0').trans hm0.symm
  have e : add (mul amt k) (S one) = S (S (S one)) := (congrArg (fun t => add t (S one)) g4).trans (g4'.trans hm4.symm)
  rw [z] at e
  cases (Proofs.zero_add (S one)).symm.trans e

#assert_std_axioms under_not_sound under_weak_only dead_sound dead_not_complete dead_not_admitted
  isqrtVk_not_debit debitVk_not_isqrt

end PanZk.ZkLean.VkRefinement
