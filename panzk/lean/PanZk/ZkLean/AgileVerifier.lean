-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.VaultFloor

/-!
# PanZk.ZkLean.AgileVerifier — what a cell is, whatever verifies it

A verifier is a bounded program over words: it reads its key, a public statement, the prover's messages and
the challenges, hashes, computes, loops a fixed number of times and asserts (`Code`, `run`). The hash `H`,
the 64-bit operations `alu`, the signature check `sg` and the external verifiers `ex` are **symbols**:
variables of the statement, which holds for every reading of them. A cell's **identity** is its ports, its
way out and the assumptions it permits. Its **implementation** of the moment is a verifier, its key, how the
state is committed (`com`), how the state is read as port values (`view`) and what every state keeps (`inv`).

    AdmitsVerifier ports exit permitted code vk rounds bound com view inv labels :=
      Within labels permitted ∧
      ∀ H alu sg ex, Lawful alu → Holds labels → Cage ∧ FireExit

* `Cage`: the verifier is round-by-round sound (`Sound`) for the floor. Among any `bound + 1` challenges of
  a round one leaves it sound, and an accepted last message gives a post state the new root opens to, with
  the ports' floor between the two states and the invariant kept, or a second preimage of a block that the
  commitment of the pre state hashed (`Clash`). The chain holds roots; the states are whatever opens them.
* `FireExit`: from every state there is a step in which everything leaves that has a proof, whatever the
  challenges, once the holders it asks have signed it.
* A step of a port that needs its holder is signed over the digest of that very step (`dig`): the context
  the chain gives the step, the roots, and what comes in and goes out at every port.
* `Holds labels`: each external verifier the proof relies on accepts exactly what a program of this machine
  accepts. With no label nothing is assumed, and a label the identity does not permit, with that very
  program, refuses the statement.

`Refines code spec` is the statement about a proof system alone, with no cell in it: `code` is sound and
complete for what the program `spec` accepts. `Proofs.admits_of_refines` puts it under any cell that admits
`spec`. `Migrates` is the statement about a verifier of a change of layout: the new root opens to a state that
reads the same at every port. `ParetoEquiv` is the statement about two verifiers of one message that take the
same steps: programs that anybody runs write each one's states and proofs as the other's, so that neither has a
step whose proof only its author can make. `AdmitsVerifier` alone does not say that: its way out exists, and a
proof of it need not show how it is found.

Three implementations of one identity (two assets and a guard key) are admitted with no label:
`direct` opens a hash chain and checks each port; `tree` opens a tree of another layout; and `fold` is a
protocol of two rounds for what `tree` checks, which combines the ports' equations with the challenges in a
loop and errs on at most one challenge a round (`Proofs.fold_refines`).
`direct` and `tree` take the same steps (`Proofs.pareto_a_b`).

Everything exported applies recursors directly, and the proofs of the namespace `Proofs` stay private in
an export (`PanZk.ZkLean.LeanExport`).
-/

namespace PanZk.ZkLean.AgileVerifier

set_option autoImplicit false

open PanZk.ZkLean.VkRefinement (add mul)
open PanZk.ZkLean.VaultFloor (Bits num)

/-! ## Programs -/

/-- A word. `rd t i`: word `i` of tape `t`. `reg r`: the `r`th most recent `set`. `add`, `mul`: of the
numbers, with no wrapping. `op`: an operation of the 64-bit unit. `sig k m r s`: whether `(r, s)` signs `m`
under `k`. `ext k`: external verifier `k`'s answer to everything on the tapes. -/
inductive Tm where
  | lit (b : Bits)
  | reg (r : Nat)
  | rd (t i : Tm)
  | hash (a b : Tm)
  | add (a b : Tm)
  | mul (a b : Tm)
  | op (o : Bits) (a b : Tm)
  | sig (k m r s : Tm)
  | ext (k : Nat)

inductive Fm where
  | tt
  | eq (a b : Tm)
  | and (f g : Fm)
  | or (f g : Fm)

/-- `loop n c`: `c`, `n` times. -/
inductive Code where
  | set (e : Tm)
  | assert (f : Fm)
  | seq (c d : Code)
  | loop (n : Bits) (c : Code)

inductive Tms where
  | nil
  | cons (t : Tm) (r : Tms)

/-- The ports of a cell: each a kind, and a cap for the kind that has one. -/
inductive Ports where
  | nil
  | cons (kind : Nat) (cap : Bits) (r : Ports)

/-- External verifiers, each with the program it is taken to stand for. -/
inductive Lbls where
  | nil
  | cons (k : Nat) (spec : Code) (r : Lbls)

noncomputable section

/-! ## The statement (public) -/

def Absurd : Prop := Nat.zero = Nat.succ Nat.zero

def Either (a b : Prop) : Prop := ∀ p : Prop, (a → p) → (b → p) → p

def zeros : Nat → Nat := fun _ => Nat.zero

/-- `x` in front of `f`. -/
def push (x : Nat) (f : Nat → Nat) : Nat → Nat := fun i => Nat.rec (motive := fun _ => Nat) x (fun j _ => f j) i

def pushT (x : Nat → Nat) (f : Nat → Nat → Nat) : Nat → Nat → Nat :=
  fun i => Nat.rec (motive := fun _ => Nat → Nat) x (fun j _ => f j) i

def noMsgs : Nat → Nat → Nat := fun _ => zeros

def shift (f : Nat → Nat) : Nat → Nat := fun i => f (Nat.succ i)

section Machine

variable (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
  (ex : Nat → (Nat → Nat → Nat) → Nat)

/-- The value of a term on the tapes `tp`, at the registers. -/
def val (tp : Nat → Nat → Nat) (t : Tm) : (Nat → Nat) → Nat :=
  Tm.rec (motive := fun _ => (Nat → Nat) → Nat)
    (fun b _ => num b)
    (fun r st => st r)
    (fun _ _ t i st => tp (t st) (i st))
    (fun _ _ a b st => H (a st) (b st))
    (fun _ _ a b st => add (a st) (b st))
    (fun _ _ a b st => mul (a st) (b st))
    (fun o _ _ a b st => alu (num o) (a st) (b st))
    (fun _ _ _ _ k m r s st => sg (k st) (m st) (r st) (s st))
    (fun k _ => ex k tp) t

def sat (tp : Nat → Nat → Nat) (f : Fm) : (Nat → Nat) → Prop :=
  Fm.rec (motive := fun _ => (Nat → Nat) → Prop)
    (fun _ => True)
    (fun a b st => val H alu sg ex tp a st = val H alu sg ex tp b st)
    (fun _ _ p q st => And (p st) (q st))
    (fun _ _ p q st => Either (p st) (q st)) f

/-- The registers after `c`. -/
def exec (tp : Nat → Nat → Nat) (c : Code) : (Nat → Nat) → Nat → Nat :=
  Code.rec (motive := fun _ => (Nat → Nat) → Nat → Nat)
    (fun e st => push (val H alu sg ex tp e st) st)
    (fun _ st => st)
    (fun _ _ c d st => d (c st))
    (fun n _ c st => Nat.rec (motive := fun _ => Nat → Nat) st (fun _ acc => c acc) (num n)) c

/-- Every assertion of `c` holds when it is reached. -/
def run (tp : Nat → Nat → Nat) (c : Code) : (Nat → Nat) → Prop :=
  Code.rec (motive := fun _ => (Nat → Nat) → Prop)
    (fun _ _ => True)
    (fun f st => sat H alu sg ex tp f st)
    (fun c _ p q st => And (p st) (q (exec H alu sg ex tp c st)))
    (fun n c p st =>
      Nat.rec (motive := fun _ => (Nat → Nat) → Prop) (fun _ => True)
        (fun _ r st => And (p st) (r (exec H alu sg ex tp c st))) (num n) st) c

/-- The values of a list of terms, zero past its end. -/
def tab (tp : Nat → Nat → Nat) (l : Tms) : (Nat → Nat) → Nat → Nat :=
  Tms.rec (motive := fun _ => (Nat → Nat) → Nat → Nat) (fun _ => zeros)
    (fun t _ ih st => push (val H alu sg ex tp t st) (ih st)) l

/-- Every tape reads the state. -/
def own (s : Nat → Nat) : Nat → Nat → Nat := fun _ => s

/-- What the terms `v` read off the state `s`. -/
def look (v : Tms) (s : Nat → Nat) : Nat → Nat := tab H alu sg ex (own s) v zeros

/-- The commitment to the state `s`. -/
def root (com : Tm) (s : Nat → Nat) : Nat := val H alu sg ex (own s) com zeros

def holds (inv : Fm) (s : Nat → Nat) : Prop := sat H alu sg ex (own s) inv zeros

/-- Tape 0 is the key, 1 the two roots and the step's context, 2 what comes in, 3 what goes out, 4 the challenges, the most recent
first, and `5 + j` the prover's `j`th most recent message. -/
def tapes (vk hd inn out cs : Nat → Nat) (ms : Nat → Nat → Nat) : Nat → Nat → Nat :=
  pushT vk (pushT hd (pushT inn (pushT out (pushT cs ms))))

def pair (a b : Nat) : Nat → Nat := push a (push b zeros)

/-- The roots of a step and the context the chain gives it. -/
def head (pre post ctx : Nat) : Nat → Nat := push pre (push post (push ctx zeros))

/-- The verifier accepts the messages `ms` at the challenges `cs`. -/
def Acc (code : Code) (vk hd inn out : Nat → Nat) (ms : Nat → Nat → Nat) (cs : Nat → Nat) : Prop :=
  run H alu sg ex (tapes vk hd inn out cs ms) code zeros

/-! ### Identities

A port's kind is a number: `0` nothing, `1` an asset, `2` an action, `3` a guard, anything more a meter. -/

def kindAt (p : Ports) : Nat → Nat :=
  Ports.rec (motive := fun _ => Nat → Nat) zeros (fun k _ _ ih => push k ih) p

def capAt (p : Ports) : Nat → Nat :=
  Ports.rec (motive := fun _ => Nat → Nat) zeros (fun _ c _ ih => push (num c) ih) p

def flows (p : Ports) : (Nat → Nat) → (Nat → Nat) → Nat :=
  Ports.rec (motive := fun _ => (Nat → Nat) → (Nat → Nat) → Nat) (fun _ _ => Nat.zero)
    (fun _ _ _ ih inn out => H (inn Nat.zero) (H (out Nat.zero) (ih (shift inn) (shift out)))) p

/-- The digest of a step: the context the chain gives it (the cell and how many steps it has taken, so that
no step has another's), its two roots and what comes in and goes out at every port. -/
def dig (p : Ports) (ctx pre post : Nat) (inn out : Nat → Nat) : Nat := H ctx (H pre (H post (flows H p inn out)))

/-- The holder of `key` signed `d`. -/
def Signed (key d : Nat) : Prop := Exists fun r => Exists fun s => sg key d r s = Nat.succ Nat.zero

/-- No asset leaves. -/
def NoneOut (p : Ports) (out : Nat → Nat) : Prop := ∀ j, kindAt p j = Nat.succ Nat.zero → out j = Nat.zero

/-- An asset: what comes in and what goes out is the change of the balance. An action: it goes off, and its
key changes, only in a step its holder signed. A guard: no asset leaves, and its key stays, except in a step
its holder signed. A meter: its reading rises by what goes out, at most its cap `c` a step. -/
def FloorAt (p : Ports) (out : Nat → Nat) (d c k b b' x o : Nat) : Prop :=
  Nat.rec (motive := fun _ => Prop) True
    (fun k _ => Nat.rec (motive := fun _ => Prop) (add b x = add b' o)
      (fun k _ => Nat.rec (motive := fun _ => Prop)
        (Either (And (o = Nat.zero) (b' = b)) (Signed sg b d))
        (fun k _ => Nat.rec (motive := fun _ => Prop)
          (Either (And (NoneOut p out) (b' = b)) (Signed sg b d))
          (fun _ _ => And (b' = add b o) (Exists fun room => add o room = c)) k) k) k) k

/-- **The floor**: what every step of a cell with these ports satisfies, read through `view`. -/
def Floor (p : Ports) (view : Tms) (d : Nat) (pre post inn out : Nat → Nat) : Prop :=
  ∀ i, FloorAt sg p out d (capAt p i) (kindAt p i) (look H alu sg ex view pre i) (look H alu sg ex view post i)
    (inn i) (out i)

/-- The new root opens to a state within the floor of `s`, with the invariant. -/
def Kept (p : Ports) (com : Tm) (view : Tms) (inv : Fm) (s : Nat → Nat) (post ctx : Nat) (inn out : Nat → Nat) : Prop :=
  Exists fun s' : Nat → Nat =>
    And (post = root H alu sg ex com s')
      (And (Floor H alu sg ex p view (dig H p ctx (root H alu sg ex com s) post inn out) s s' inn out)
        (holds H alu sg ex inv s'))

/-- A second preimage of a block that the commitment of `s` hashed. -/
def Clash (com : Tm) (s : Nat → Nat) : Prop :=
  Tm.rec (motive := fun _ => Prop)
    (fun _ => Absurd)
    (fun _ => Absurd)
    (fun _ _ p q => Either p q)
    (fun a b p q => Either p (Either q (Exists fun a' => Exists fun b' =>
      And (H (val H alu sg ex (own s) a zeros) (val H alu sg ex (own s) b zeros) = H a' b')
        (val H alu sg ex (own s) a zeros = a' → val H alu sg ex (own s) b zeros = b' → Absurd))))
    (fun _ _ p q => Either p q)
    (fun _ _ p q => Either p q)
    (fun _ _ _ p q => Either p q)
    (fun _ _ _ _ p q r t => Either p (Either q (Either r t)))
    (fun _ => Absurd) com

end Machine

/-! ### Soundness, round by round -/

/-- `f 0, …, f b` are different. -/
def Distinct (f : Nat → Nat) (b : Nat) : Prop :=
  ∀ i d r, add (add i (Nat.succ d)) r = b → f i = f (add i (Nat.succ d)) → Absurd

/-- **Round-by-round soundness.** With no round left: an accepted last message gives `P`. With a round
left: whatever the prover says, among any `b + 1` challenges there is one after which soundness still
holds. So at most `b` challenges of a round are bad for the verifier, whatever was said before it. -/
def Sound (acc : (Nat → Nat → Nat) → (Nat → Nat) → Prop) (b : Nat) (P : Prop) (rounds : Nat) :
    (Nat → Nat → Nat) → (Nat → Nat) → Prop :=
  Nat.rec (motive := fun _ => (Nat → Nat → Nat) → (Nat → Nat) → Prop)
    (fun ms cs => ∀ m, acc (pushT m ms) cs → P)
    (fun _ ih ms cs => ∀ m f, Distinct f b →
      Exists fun i => Exists fun r => And (add i r = b) (ih (pushT m ms) (push (f i) cs))) rounds

/-- The prover has a message at every turn, whatever the challenges. -/
def Wins (acc : (Nat → Nat → Nat) → (Nat → Nat) → Prop) (rounds : Nat) : (Nat → Nat → Nat) → (Nat → Nat) → Prop :=
  Nat.rec (motive := fun _ => (Nat → Nat → Nat) → (Nat → Nat) → Prop)
    (fun ms cs => Exists fun m => acc (pushT m ms) cs)
    (fun _ ih ms cs => Exists fun m => ∀ c, ih (pushT m ms) (push c cs)) rounds

/-! ### The 64-bit unit

Operation `0` adds, `1` subtracts, `2` and `3` are the low and the high word of a product, `4` compares, `5`, `6` and `7` are the exclusive or,
the and and the or of the bits, `8` and `9` shift left and right, `10` and `11` are the low and the high word of the carry-less product, and
`12` rotates left. Each law is an equation between sums and products of numbers, so a kernel proof computes with every operation. -/

def Lt (a b : Nat) : Prop := Exists fun d => Nat.succ (add a d) = b

def Le (a b : Nat) : Prop := Exists fun d => add a d = b

/-- `2 ^ n`. -/
def pow2 (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) (Nat.succ Nat.zero) (fun _ r => add r r) n

def sixtyFour : Nat := num (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b1 .nil)))))))

/-- `2 ^ 64`. -/
def two64 : Nat := pow2 sixtyFour

/-- The sum, the difference, the two words of the product and the comparison. -/
def Arith (alu : Nat → Nat → Nat → Nat) : Prop :=
  And (∀ o a b, Lt (alu o a b) two64)
    (And (∀ a b, Lt a two64 → Lt b two64 → Exists fun q => add (alu Nat.zero a b) (mul q two64) = add a b)
      (And (∀ a b, Lt a two64 → Lt b two64 → Le b a → add (alu (Nat.succ Nat.zero) a b) b = a)
        (And (∀ a b, Lt a two64 → Lt b two64 →
            add (alu (Nat.succ (Nat.succ Nat.zero)) a b) (mul (alu (Nat.succ (Nat.succ (Nat.succ Nat.zero))) a b) two64) = mul a b)
          (∀ a b, Lt a two64 → Lt b two64 →
            Either (And (alu (Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))) a b = Nat.succ Nat.zero) (Lt a b))
              (And (alu (Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))) a b = Nat.zero) (Le b a))))))

/-- `f` works on two words bit by bit. Where only the first has a bit the result has `x`, where only the second `y`, where both `z`, and where
neither none. -/
def Bitwise (f : Nat → Nat → Nat) (x y z : Nat) : Prop :=
  And (f Nat.zero Nat.zero = Nat.zero)
    (∀ a b, Lt (add a a) two64 → Lt (add b b) two64 →
      And (f (add a a) (add b b) = add (f a b) (f a b))
        (And (f (Nat.succ (add a a)) (add b b) = add (add (f a b) (f a b)) x)
          (And (f (add a a) (Nat.succ (add b b)) = add (add (f a b) (f a b)) y)
            (f (Nat.succ (add a a)) (Nat.succ (add b b)) = add (add (f a b) (f a b)) z))))

/-- By an amount below 64, `shl` shifts a word left and keeps the low 64 bits, `shr` shifts it right, and `rotl` puts the bits that leave on the
left back on the right. -/
def Shifts (shl shr rotl : Nat → Nat → Nat) : Prop :=
  And (∀ a k, Lt a two64 → Lt k sixtyFour → Exists fun q => add (shl a k) (mul q two64) = mul a (pow2 k))
    (And (∀ a k, Lt a two64 → Lt k sixtyFour → Exists fun r => And (Lt r (pow2 k)) (add (mul (shr a k) (pow2 k)) r = a))
      (∀ a k j, Lt a two64 → add k (Nat.succ j) = sixtyFour →
        Exists fun hi => Exists fun lo => And (Lt lo (pow2 (Nat.succ j)))
          (And (add (mul hi (pow2 (Nat.succ j))) lo = a) (rotl a k = add (mul lo (pow2 k)) hi))))

/-- An amount of 64 more is the same amount. -/
def Cyclic (f : Nat → Nat → Nat) : Prop := ∀ a b, f a (add b sixtyFour) = f a b

/-- `lo` and `hi` are the two words of the carry-less product, bit by bit of the second operand: twice the product for a bit more, and the
first operand added without carries (`xor`) where the bit is set. -/
def Carryless (xor lo hi : Nat → Nat → Nat) : Prop :=
  And (∀ a, And (lo a Nat.zero = Nat.zero) (hi a Nat.zero = Nat.zero))
    (∀ a b, Lt a two64 → Lt (add b b) two64 →
      And
        (Exists fun c => And (add (lo a (add b b)) (mul c two64) = add (lo a b) (lo a b)) (hi a (add b b) = add (add (hi a b) (hi a b)) c))
        (And (lo a (Nat.succ (add b b)) = xor (lo a (add b b)) a) (hi a (Nat.succ (add b b)) = hi a (add b b))))

def Lawful (alu : Nat → Nat → Nat → Nat) : Prop :=
  And (Arith alu)
    (And (Bitwise (alu (num (.b1 (.b0 (.b1 .nil))))) (Nat.succ Nat.zero) (Nat.succ Nat.zero) Nat.zero)
      (And (Bitwise (alu (num (.b0 (.b1 (.b1 .nil))))) Nat.zero Nat.zero (Nat.succ Nat.zero))
        (And (Bitwise (alu (num (.b1 (.b1 (.b1 .nil))))) (Nat.succ Nat.zero) (Nat.succ Nat.zero) (Nat.succ Nat.zero))
          (And
            (Shifts (alu (num (.b0 (.b0 (.b0 (.b1 .nil)))))) (alu (num (.b1 (.b0 (.b0 (.b1 .nil)))))) (alu (num (.b0 (.b0 (.b1 (.b1 .nil)))))))
            (And (Cyclic (alu (num (.b0 (.b0 (.b0 (.b1 .nil)))))))
              (And (Cyclic (alu (num (.b1 (.b0 (.b0 (.b1 .nil)))))))
                (And (Cyclic (alu (num (.b0 (.b0 (.b1 (.b1 .nil)))))))
                  (Carryless (alu (num (.b1 (.b0 (.b1 .nil))))) (alu (num (.b0 (.b1 (.b0 (.b1 .nil))))))
                    (alu (num (.b1 (.b1 (.b0 (.b1 .nil))))))))))))))

/-! ### What a cell asks of an implementation -/

section Cell

variable (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
  (ex : Nat → (Nat → Nat → Nat) → Nat)

/-- **The cage.** From a state with the invariant, the verifier is sound for: the new root opens to a state
within the floor, with the invariant; or the commitment of the old state has a second preimage. -/
def Cage (p : Ports) (code : Code) (vk : Nat → Nat) (rounds bound : Nat) (com : Tm) (view : Tms) (inv : Fm) : Prop :=
  ∀ (s : Nat → Nat) (post ctx : Nat) (inn out : Nat → Nat), holds H alu sg ex inv s →
    Sound (fun ms cs => Acc H alu sg ex code vk (head (root H alu sg ex com s) post ctx) inn out ms cs) bound
      (Either (Kept H alu sg ex p com view inv s post ctx inn out) (Clash H alu sg ex com s)) rounds noMsgs zeros

/-- What leaves in the step out: every asset whole, something through every meter, and with `exit = 0`
(the holders leave) nothing is asked of a key's port, otherwise (anyone sends everything home) nothing goes
off at one. -/
def Leaves (p : Ports) (exit : Nat) (view : Tms) (s inn out : Nat → Nat) : Prop :=
  ∀ i, Nat.rec (motive := fun _ => Prop) True
    (fun k _ => Nat.rec (motive := fun _ => Prop)
      (And (inn i = Nat.zero) (out i = look H alu sg ex view s i))
      (fun k _ => Nat.rec (motive := fun _ => Prop)
        (Nat.rec (motive := fun _ => Prop) True (fun _ _ => out i = Nat.zero) exit)
        (fun k _ => Nat.rec (motive := fun _ => Prop)
          (Nat.rec (motive := fun _ => Prop) True (fun _ _ => out i = Nat.zero) exit)
          (fun _ _ => Exists fun w => out i = Nat.succ w) k) k) k) (kindAt p i)

/-- With `exit = 0`, the holder of each key signed the step. -/
def Authd (p : Ports) (exit : Nat) (view : Tms) (d : Nat) (s : Nat → Nat) : Prop :=
  ∀ i, Nat.rec (motive := fun _ => Prop) True
    (fun k _ => Nat.rec (motive := fun _ => Prop) True
      (fun k _ => Nat.rec (motive := fun _ => Prop)
        (Nat.rec (motive := fun _ => Prop) (Signed sg (look H alu sg ex view s i) d) (fun _ _ => True) exit)
        (fun k _ => Nat.rec (motive := fun _ => Prop)
          (Nat.rec (motive := fun _ => Prop) (Signed sg (look H alu sg ex view s i) d) (fun _ _ => True) exit)
          (fun _ _ => True) k) k) k) (kindAt p i)

/-- **The way out.** From every state with the invariant, in every context, there is a step in which everything leaves and,
once the holders it asks have signed it, it has a proof, whatever the challenges. -/
def FireExit (p : Ports) (exit : Nat) (code : Code) (vk : Nat → Nat) (rounds : Nat) (com : Tm) (view : Tms)
    (inv : Fm) : Prop :=
  ∀ (s : Nat → Nat) (ctx : Nat), holds H alu sg ex inv s →
    Exists fun inn : Nat → Nat => Exists fun out : Nat → Nat => Exists fun post : Nat =>
      And (Leaves H alu sg ex p exit view s inn out)
        (Authd H alu sg ex p exit view (dig H p ctx (root H alu sg ex com s) post inn out) s →
          Wins (fun ms cs => Acc H alu sg ex code vk (head (root H alu sg ex com s) post ctx) inn out ms cs) rounds noMsgs
            zeros)

/-- One message. -/
def single (m : Nat → Nat) : Nat → Nat → Nat := pushT m noMsgs

/-- External verifier `k` accepts a statement exactly when `spec` accepts it with some message. -/
def ExtOk (vk : Nat → Nat) (k : Nat) (spec : Code) : Prop :=
  ∀ hd inn out : Nat → Nat,
    And
      (∀ w : Nat → Nat, ex k (tapes vk hd inn out zeros (single w)) = Nat.succ Nat.zero →
        Exists fun m : Nat → Nat => Acc H alu sg ex spec vk hd inn out (single m) zeros)
      (∀ m : Nat → Nat, Acc H alu sg ex spec vk hd inn out (single m) zeros →
        Exists fun w : Nat → Nat => ex k (tapes vk hd inn out zeros (single w)) = Nat.succ Nat.zero)

/-- What the labels assume. -/
def Holds (vk : Nat → Nat) (l : Lbls) : Prop :=
  Lbls.rec (motive := fun _ => Prop) True (fun k spec _ ih => And (ExtOk H alu sg ex vk k spec) ih) l

end Cell

/-- External verifier `k` is in the list, labelled with the program `c`. -/
def MemL (k : Nat) (c : Code) (l : Lbls) : Prop :=
  Lbls.rec (motive := fun _ => Prop) Absurd (fun n c' _ ih => Either (And (k = n) (c = c')) ih) l

/-- Every label is permitted, with the program it stands for. -/
def Within (l p : Lbls) : Prop := ∀ k c, MemL k c l → MemL k c p

/-- **The admission statement.** -/
def AdmitsVerifier (ports : Ports) (exit : Nat) (permitted : Lbls) (code : Code) (vk : Tms) (rounds : Nat) (bound : Bits)
    (com : Tm) (view : Tms) (inv : Fm) (labels : Lbls) : Prop :=
  And (Within labels permitted)
    (∀ (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
        (ex : Nat → (Nat → Nat → Nat) → Nat),
      Lawful alu → Holds H alu sg ex (look H alu sg ex vk zeros) labels →
        And (Cage H alu sg ex ports code (look H alu sg ex vk zeros) rounds (num bound) com view inv)
          (FireExit H alu sg ex ports exit code (look H alu sg ex vk zeros) rounds com view inv))

/-- The statement without the way out. -/
def CagedVerifier (ports : Ports) (permitted : Lbls) (code : Code) (vk : Tms) (rounds : Nat) (bound : Bits)
    (com : Tm) (view : Tms) (inv : Fm) (labels : Lbls) : Prop :=
  And (Within labels permitted)
    (∀ (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
        (ex : Nat → (Nat → Nat → Nat) → Nat),
      Lawful alu → Holds H alu sg ex (look H alu sg ex vk zeros) labels →
        Cage H alu sg ex ports code (look H alu sg ex vk zeros) rounds (num bound) com view inv)

/-- **The statement about a proof system alone**: `code`, with `rounds` rounds, is sound for what the program
`spec` accepts with one message, and has a proof of everything `spec` accepts. -/
def Refines (code : Code) (vk : Tms) (rounds : Nat) (bound : Bits) (spec : Code) : Prop :=
  ∀ (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
      (ex : Nat → (Nat → Nat → Nat) → Nat),
    Lawful alu → ∀ hd inn out : Nat → Nat,
      And
        (Sound (fun ms cs => Acc H alu sg ex code (look H alu sg ex vk zeros) hd inn out ms cs) (num bound)
          (Exists fun m : Nat → Nat => Acc H alu sg ex spec (look H alu sg ex vk zeros) hd inn out (single m) zeros)
          rounds noMsgs zeros)
        (∀ m : Nat → Nat, Acc H alu sg ex spec (look H alu sg ex vk zeros) hd inn out (single m) zeros →
          Wins (fun ms cs => Acc H alu sg ex code (look H alu sg ex vk zeros) hd inn out ms cs) rounds noMsgs zeros)

section Carry

variable (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
  (ex : Nat → (Nat → Nat → Nat) → Nat)

/-- The new root opens, in the new layout, to a state that reads as `s` does at every port. -/
def Carried (view : Tms) (com' : Tm) (view' : Tms) (inv' : Fm) (s : Nat → Nat) (post : Nat) : Prop :=
  Exists fun s' : Nat → Nat =>
    And (post = root H alu sg ex com' s')
      (And (∀ i, look H alu sg ex view s i = look H alu sg ex view' s' i) (holds H alu sg ex inv' s'))

end Carry

/-- **The migration statement**: `code` checks a change of layout. From a state of the old layout it is sound
for: the new root opens to a state of the new layout that reads the same at every port, with the new
invariant; or the old commitment has a second preimage. And every state of the old layout has such a root,
with a proof. Nothing comes in or goes out. -/
def Migrates (code : Code) (vk : Tms) (rounds : Nat) (bound : Bits) (com : Tm) (view : Tms) (inv : Fm) (com' : Tm)
    (view' : Tms) (inv' : Fm) : Prop :=
  ∀ (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
      (ex : Nat → (Nat → Nat → Nat) → Nat),
    Lawful alu → ∀ s : Nat → Nat, holds H alu sg ex inv s →
      And
        (∀ post : Nat,
          Sound
            (fun ms cs => Acc H alu sg ex code (look H alu sg ex vk zeros) (pair (root H alu sg ex com s) post) zeros zeros ms cs)
            (num bound) (Either (Carried H alu sg ex view com' view' inv' s post) (Clash H alu sg ex com s)) rounds
            noMsgs zeros)
        (Exists fun post : Nat =>
          Wins
            (fun ms cs => Acc H alu sg ex code (look H alu sg ex vk zeros) (pair (root H alu sg ex com s) post) zeros zeros ms cs)
            rounds noMsgs zeros)

section Pareto

variable (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
  (ex : Nat → (Nat → Nat → Nat) → Nat)

/-- For each signing port `i` where some signature verifies on `d`, the
words `2i` and `2i + 1` of `g` verify on `d'`. The first signature need not
have been supplied in the accepted message. -/
def Resigned (p : Ports) (view : Tms) (s : Nat → Nat) (d d' : Nat) (g : Nat → Nat) : Prop :=
  ∀ i, Nat.rec (motive := fun _ => Prop) True
    (fun k _ => Nat.rec (motive := fun _ => Prop) True
      (fun k _ => Nat.rec (motive := fun _ => Prop)
        (Signed sg (look H alu sg ex view s i) d →
          sg (look H alu sg ex view s i) d' (g (add i i)) (g (Nat.succ (add i i))) = Nat.succ Nat.zero)
        (fun k _ => Nat.rec (motive := fun _ => Prop)
          (Signed sg (look H alu sg ex view s i) d →
            sg (look H alu sg ex view s i) d' (g (add i i)) (g (Nat.succ (add i i))) = Nat.succ Nat.zero)
          (fun _ _ => True) k) k) k) (kindAt p i)

/-- What a translator of proofs reads. Tape 0 is the state before the step, 1 the step's two roots and its context as the first verifier has
them, 2 what comes in, 3 what goes out, 4 the signatures given of the second verifier's step, and 5 the message that the first verifier took. -/
def seen (s : Nat → Nat) (pre post ctx : Nat) (inn out g m : Nat → Nat) : Nat → Nat → Nat :=
  tapes s (head pre post ctx) inn out g (single m)

/-- The state after the step in the second layout. `nxt` computes it before anything is signed. -/
def landed (com : Tm) (nxt : Tms) (s : Nat → Nat) (post ctx : Nat) (inn out m : Nat → Nat) : Nat → Nat :=
  tab H alu sg ex (seen s (root H alu sg ex com s) post ctx inn out zeros m) nxt zeros

/-- Two given openings hash different blocks at the same node of a commitment,
with the same result. The second block is computed by the same subterms on the
other tape. It cannot come from an unrelated hash query. -/
def ClashAt (com : Tm) (s t : Nat → Nat) : Prop :=
  Tm.rec (motive := fun _ => Prop)
    (fun _ => Absurd)
    (fun _ => Absurd)
    (fun _ _ p q => Either p q)
    (fun a b p q => Either p (Either q
      (And (H (val H alu sg ex (own s) a zeros) (val H alu sg ex (own s) b zeros) =
            H (val H alu sg ex (own t) a zeros) (val H alu sg ex (own t) b zeros))
        (val H alu sg ex (own s) a zeros = val H alu sg ex (own t) a zeros →
         val H alu sg ex (own s) b zeros = val H alu sg ex (own t) b zeros → Absurd))))
    (fun _ _ p q => Either p q)
    (fun _ _ p q => Either p q)
    (fun _ _ _ p q => Either p q)
    (fun _ _ _ _ p q r u => Either p (Either q (Either r u)))
    (fun _ => Absurd) com

/-- **Every step of one verifier is a step of another, by programs that anybody runs.** `to` writes a state of the first layout in the second:
with its invariant, and reading the same at every port. Two states with one root go to one root and read the same. And whenever the first
verifier takes a message `m` for a step from the state `s`, the second takes the message that `wit` computes, for the step from `to s` to the
state that `nxt` computes, once every holder who signed the first step has signed the second; and that state is `to` of the one the first step
ends in. Every exception compares two given openings. For step proofs the reverse
translator's next-state program decodes the source layout. It reads the post-state
from the message and the pre-state with the three pre-state words shifted into
the post-state positions. Each collision branch requires the decoded opening to match its source root. -/
def Follows (p : Ports) (code : Code) (vk : Nat → Nat) (com : Tm) (view : Tms) (inv : Fm) (code' : Code) (vk' : Nat → Nat) (com' : Tm)
    (view' : Tms) (inv' : Fm) (to nxt wit decode : Tms) : Prop :=
  ∀ s : Nat → Nat, holds H alu sg ex inv s →
    And (holds H alu sg ex inv' (look H alu sg ex to s))
      (And (∀ i, look H alu sg ex view s i = look H alu sg ex view' (look H alu sg ex to s) i)
        (And
          (∀ s₁ : Nat → Nat, holds H alu sg ex inv s₁ → root H alu sg ex com s₁ = root H alu sg ex com s →
            Either
              (And (root H alu sg ex com' (look H alu sg ex to s₁) = root H alu sg ex com' (look H alu sg ex to s))
                (∀ i, look H alu sg ex view s₁ i = look H alu sg ex view s i))
              (ClashAt H alu sg ex com s s₁))
          (∀ (post ctx : Nat) (inn out m : Nat → Nat),
            Acc H alu sg ex code vk (head (root H alu sg ex com s) post ctx) inn out (single m) zeros →
              Either
                (And
                  (∀ g : Nat → Nat,
                    Resigned H alu sg ex p view s (dig H p ctx (root H alu sg ex com s) post inn out)
                      (dig H p ctx (root H alu sg ex com' (look H alu sg ex to s))
                        (root H alu sg ex com' (landed H alu sg ex com nxt s post ctx inn out m)) inn out) g →
                    Acc H alu sg ex code' vk'
                      (head (root H alu sg ex com' (look H alu sg ex to s))
                        (root H alu sg ex com' (landed H alu sg ex com nxt s post ctx inn out m)) ctx)
                      inn out (single (tab H alu sg ex (seen s (root H alu sg ex com s) post ctx inn out g m) wit zeros)) zeros)
                  (∀ s₂ : Nat → Nat, post = root H alu sg ex com s₂ →
                    Either
                      (root H alu sg ex com' (landed H alu sg ex com nxt s post ctx inn out m) =
                        root H alu sg ex com' (look H alu sg ex to s₂))
                      (And (post = root H alu sg ex com (landed H alu sg ex com decode s post ctx inn out m))
                        (ClashAt H alu sg ex com s₂ (landed H alu sg ex com decode s post ctx inn out m)))))
                (And (root H alu sg ex com (landed H alu sg ex com decode s post ctx inn out (push Nat.zero (push Nat.zero (push Nat.zero m)))) =
                    root H alu sg ex com s)
                  (ClashAt H alu sg ex com s (landed H alu sg ex com decode s post ctx inn out (push Nat.zero (push Nat.zero (push Nat.zero m)))))))))

end Pareto

/-- **The statement about two verifiers of one message that do the same**, with the programs that show it. Each one's steps are the other's
(`Follows`): `to`, `nxt` and `wit` take a state, the state after a step and a proof from the first to the second, and `back`, `nxt'` and `wit'`
from the second to the first. And going there and back is the root that it was. So whoever has a proof for one computes a proof for the other
from what is public and from the signatures of the same holders: no step of the second needs a word that only its author has. -/
def ParetoEquiv (ports : Ports) (code : Code) (vk : Tms) (com : Tm) (view : Tms) (inv : Fm) (code' : Code) (vk' : Tms) (com' : Tm)
    (view' : Tms) (inv' : Fm) (to nxt wit back nxt' wit' : Tms) : Prop :=
  ∀ (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
      (ex : Nat → (Nat → Nat → Nat) → Nat),
    Lawful alu →
      And
        (Follows H alu sg ex ports code (look H alu sg ex vk zeros) com view inv code' (look H alu sg ex vk' zeros) com' view' inv' to nxt wit nxt')
        (And
          (Follows H alu sg ex ports code' (look H alu sg ex vk' zeros) com' view' inv' code (look H alu sg ex vk zeros) com view inv back nxt'
            wit' nxt)
          (And
            (∀ s : Nat → Nat, holds H alu sg ex inv s →
              root H alu sg ex com (look H alu sg ex back (look H alu sg ex to s)) = root H alu sg ex com s)
            (∀ s : Nat → Nat, holds H alu sg ex inv' s →
              root H alu sg ex com' (look H alu sg ex to (look H alu sg ex back s)) = root H alu sg ex com' s)))

end

local notation "Z" => Nat.zero
local notation "S" => Nat.succ
local notation "one" => Nat.succ Nat.zero
local notation "two" => Nat.succ (Nat.succ Nat.zero)
local notation "three" => Nat.succ (Nat.succ (Nat.succ Nat.zero))
local notation "four" => Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))
local notation "five" => Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero))))
local notation "six" => Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))))
local notation "seven" => Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero))))))
local notation "n0" => Bits.nil
local notation "n1" => Bits.b1 Bits.nil
local notation "n2" => Bits.b0 (Bits.b1 Bits.nil)
local notation "n3" => Bits.b1 (Bits.b1 Bits.nil)
local notation "n4" => Bits.b0 (Bits.b0 (Bits.b1 Bits.nil))
local notation "n5" => Bits.b1 (Bits.b0 (Bits.b1 Bits.nil))
local notation "n6" => Bits.b0 (Bits.b1 (Bits.b1 Bits.nil))
local notation "n7" => Bits.b1 (Bits.b1 (Bits.b1 Bits.nil))
local notation "L(" b ")" => Tm.lit b
/-- Word `i` of tape `t`. -/
local notation "T(" t ", " i ")" => Tm.rd (Tm.lit t) (Tm.lit i)

/-! ## One identity and its implementations (closed terms)

Two assets and a guard key: no asset leaves, and the key stays, except in a step its holder signed. The
holder of the key takes everything out. -/

local notation "wPorts" => Ports.cons one n0 (Ports.cons one n0 (Ports.cons three n0 Ports.nil))

/-- The digest of the step, as a verifier computes it. -/
local notation "digTm" =>
  Tm.hash T(n1, n2) (Tm.hash T(n1, n0) (Tm.hash T(n1, n1) (Tm.hash T(n2, n0) (Tm.hash T(n3, n0) (Tm.hash T(n2, n1) (Tm.hash T(n3, n1)
    (Tm.hash T(n2, n2) (Tm.hash T(n3, n2) L(n0)))))))))

/-- A message on tape `m` holds the old balances and key, the new ones, and a signature. Each asset's
equation. -/
local notation "consFm(" m ")" =>
  Fm.and (Fm.eq (Tm.add T(m, n0) T(n2, n0)) (Tm.add T(m, n3) T(n3, n0)))
    (Fm.eq (Tm.add T(m, n1) T(n2, n1)) (Tm.add T(m, n4) T(n3, n1)))

/-- No asset leaves and the key stays, or the holder of the old key signed the step. -/
local notation "guardFm(" m ")" =>
  Fm.or (Fm.and (Fm.eq T(n3, n0) L(n0)) (Fm.and (Fm.eq T(n3, n1) L(n0)) (Fm.eq T(m, n5) T(m, n2))))
    (Fm.eq (Tm.sig T(m, n2) digTm T(m, n6) T(m, n7)) L(n1))

/-- The state `balance, balance, key`, committed by a chain. -/
local notation "comA" => Tm.hash T(n0, n0) (Tm.hash T(n0, n1) (Tm.hash T(n0, n2) L(n0)))
local notation "viewA" => Tms.cons T(n0, n0) (Tms.cons T(n0, n1) (Tms.cons T(n0, n2) Tms.nil))

/-- `direct`: open both chains, check each port. -/
local notation "directCode" =>
  Code.assert (Fm.and (Fm.eq (Tm.hash T(n5, n0) (Tm.hash T(n5, n1) (Tm.hash T(n5, n2) L(n0)))) T(n1, n0))
    (Fm.and (Fm.eq (Tm.hash T(n5, n3) (Tm.hash T(n5, n4) (Tm.hash T(n5, n5) L(n0)))) T(n1, n1))
      (Fm.and consFm(n5) guardFm(n5))))

/-- The state `key, balance, balance`, committed by a tree. -/
local notation "comB" => Tm.hash (Tm.hash T(n0, n1) T(n0, n2)) T(n0, n0)
local notation "viewB" => Tms.cons T(n0, n1) (Tms.cons T(n0, n2) (Tms.cons T(n0, n0) Tms.nil))

/-- The two trees of a message on tape `m` are the two roots. -/
local notation "opensB(" m ")" =>
  Fm.and (Fm.eq (Tm.hash (Tm.hash T(m, n0) T(m, n1)) T(m, n2)) T(n1, n0))
    (Fm.eq (Tm.hash (Tm.hash T(m, n3) T(m, n4)) T(m, n5)) T(n1, n1))

/-- `tree`: open both trees, check each port. -/
local notation "treeCode" => Code.assert (Fm.and opensB(n5) (Fm.and consFm(n5) guardFm(n5)))

/-- One turn of the loop of `fold`, at the registers `j, right, left`: add port `j`'s two sides, each times
challenge `j`, and count. -/
local notation "foldBody" =>
  Code.seq
    (Code.set (Tm.add (Tm.reg two)
      (Tm.mul (Tm.add (Tm.rd L(n7) (Tm.reg Z)) (Tm.rd L(n2) (Tm.reg Z))) (Tm.rd L(n4) (Tm.reg Z)))))
    (Code.seq
      (Code.set (Tm.add (Tm.reg two)
        (Tm.mul (Tm.add (Tm.rd L(n7) (Tm.add (Tm.reg one) L(n3))) (Tm.rd L(n3) (Tm.reg one))) (Tm.rd L(n4) (Tm.reg one)))))
      (Code.set (Tm.add (Tm.reg two) L(n1))))

/-- `fold`: two rounds. The first message is the one `tree` takes. The verifier opens the trees, checks the
guard, and compares one combination of the assets' equations, port `j` weighted by challenge `j`. -/
local notation "foldCode" =>
  Code.seq (Code.assert (Fm.and opensB(n7) guardFm(n7)))
    (Code.seq (Code.set L(n0)) (Code.seq (Code.set L(n0)) (Code.seq (Code.set L(n0))
      (Code.seq (Code.loop n2 foldBody) (Code.assert (Fm.eq (Tm.reg two) (Tm.reg one)))))))

/-- `dead`: accepts nothing. -/
local notation "deadCode" => Code.assert (Fm.eq L(n1) L(n0))

/-- From the layout of `direct` to that of `tree`, and back: the message is the state, and both roots are
recomputed from it. -/
local notation "toTreeCode" =>
  Code.assert (Fm.and (Fm.eq (Tm.hash T(n5, n0) (Tm.hash T(n5, n1) (Tm.hash T(n5, n2) L(n0)))) T(n1, n0))
    (Fm.eq (Tm.hash (Tm.hash T(n5, n0) T(n5, n1)) T(n5, n2)) T(n1, n1)))
local notation "toChainCode" =>
  Code.assert (Fm.and (Fm.eq (Tm.hash (Tm.hash T(n5, n0) T(n5, n1)) T(n5, n2)) T(n1, n0))
    (Fm.eq (Tm.hash T(n5, n0) (Tm.hash T(n5, n1) (Tm.hash T(n5, n2) L(n0)))) T(n1, n1)))

/-! ## The proofs (private) -/

namespace Proofs

open PanZk.ZkLean.VkRefinement.Proofs (zero_ne_succ zero_add succ_add add_comm add_assoc andL andR succ_mul)
open PanZk.ZkLean.VaultFloor.Proofs (mul_add)

local notation "eqT" => PanZk.ZkLean.VkRefinement.Proofs.trans
local notation "eqS" => PanZk.ZkLean.VkRefinement.Proofs.symm

noncomputable section

theorem inl {a b : Prop} (x : a) : Either a b := fun _ f _ => f x
theorem inr {a b : Prop} (x : b) : Either a b := fun _ _ g => g x
theorem exfalso (P : Prop) (h : Absurd) : P := zero_ne_succ Z P h

theorem exN {p : Nat → Prop} {q : Prop} (h : Exists p) (k : ∀ x, p x → q) : q := Exists.rec (motive := fun _ => q) k h
theorem exF {p : (Nat → Nat) → Prop} {q : Prop} (h : Exists p) (k : ∀ x, p x → q) : q := Exists.rec (motive := fun _ => q) k h

theorem succ_inj {a b : Nat} (h : S a = S b) : a = b :=
  congrArg (fun x => Nat.rec (motive := fun _ => Nat) a (fun n _ => n) x) h

/-- Two numbers are equal or not. -/
theorem dec_eq (a : Nat) : ∀ b, Either (a = b) (a = b → Absurd) :=
  Nat.rec (motive := fun a => ∀ b, Either (a = b) (a = b → Absurd))
    (fun b => Nat.rec (motive := fun b => Either (Z = b) (Z = b → Absurd)) (inl rfl)
      (fun b _ => inr (fun h => zero_ne_succ b Absurd h)) b)
    (fun a ih b => Nat.rec (motive := fun b => Either (S a = b) (S a = b → Absurd))
      (inr (fun h => zero_ne_succ a Absurd (eqS h)))
      (fun b _ => ih b (Either (S a = S b) (S a = S b → Absurd))
        (fun e => inl (congrArg Nat.succ e))
        (fun n => inr (fun h => n (succ_inj h)))) b) a

theorem cancel_r {a b : Nat} (t : Nat) : add a t = add b t → a = b :=
  Nat.rec (motive := fun t => add a t = add b t → a = b) (fun h => h) (fun _ ih h => ih (succ_inj h)) t

theorem cancel_l {a b : Nat} (t : Nat) (h : add t a = add t b) : a = b :=
  cancel_r t (eqT (add_comm a t) (eqT h (add_comm t b)))

theorem zero_mul (b : Nat) : mul Z b = Z := Nat.rec (motive := fun b => mul Z b = Z) rfl (fun _ ih => ih) b

theorem mul_cancel (d : Nat) (a : Nat) : ∀ b, mul a (S d) = mul b (S d) → a = b :=
  Nat.rec (motive := fun a => ∀ b, mul a (S d) = mul b (S d) → a = b)
    (fun b => Nat.rec (motive := fun b => mul Z (S d) = mul b (S d) → Z = b) (fun _ => rfl)
      (fun b _ h => zero_ne_succ (add (mul b (S d)) d) (Z = S b)
        (eqT (eqS (zero_mul (S d))) (eqT h (succ_mul b (S d))))) b)
    (fun a ih b => Nat.rec (motive := fun b => mul (S a) (S d) = mul b (S d) → S a = b)
      (fun h => zero_ne_succ (add (mul a (S d)) d) (S a = Z)
        (eqT (eqS (zero_mul (S d))) (eqT (eqS h) (succ_mul a (S d)))))
      (fun b _ h => congrArg Nat.succ (ih b (cancel_r (S d)
        (eqT (eqS (succ_mul a (S d))) (eqT h (succ_mul b (S d))))))) b) a

/-- Equal, or one is past the other. -/
def Ord (a b : Nat) : Prop :=
  Either (a = b) (Either (Exists fun d => add a (S d) = b) (Exists fun d => add b (S d) = a))

theorem order (a : Nat) : ∀ b, Ord a b :=
  Nat.rec (motive := fun a => ∀ b, Ord a b)
    (fun b => Nat.rec (motive := fun b => Ord Z b) (inl rfl)
      (fun b _ => inr (inl (Exists.intro b (zero_add (S b))))) b)
    (fun a ih b => Nat.rec (motive := fun b => Ord (S a) b)
      (inr (inr (Exists.intro a (zero_add (S a)))))
      (fun b _ => ih b (Ord (S a) (S b)) (fun h => inl (congrArg Nat.succ h))
        (fun h => h (Ord (S a) (S b))
          (fun h => exN h fun d e => inr (inl (Exists.intro d (eqT (succ_add a (S d)) (congrArg Nat.succ e)))))
          (fun h => exN h fun d e => inr (inr (Exists.intro d (eqT (succ_add b (S d)) (congrArg Nat.succ e))))))) b) a

/-! ### The random linear combination

`l₀ + l₁ c = r₀ + r₁ c` at two different `c` gives both equations. -/

theorem combine_step {l₀ l₁ r₀ r₁ c d : Nat} (h : add l₀ (mul l₁ c) = add r₀ (mul r₁ c))
    (k : add l₀ (mul l₁ (add c (S d))) = add r₀ (mul r₁ (add c (S d)))) : And (l₀ = r₀) (l₁ = r₁) :=
  (fun (wide : ∀ x y, add x (mul y (add c (S d))) = add (add x (mul y c)) (mul y (S d))) =>
    (fun (e₁ : l₁ = r₁) =>
      And.intro (cancel_r (mul l₁ c) (eqT h (congrArg (fun x => add r₀ (mul x c)) (eqS e₁)))) e₁)
      (mul_cancel d l₁ r₁ (cancel_l (add l₀ (mul l₁ c))
        (eqT (eqS (wide l₀ l₁)) (eqT k (eqT (wide r₀ r₁) (congrArg (fun x => add x (mul r₁ (S d))) (eqS h))))))))
    (fun x y => eqT (congrArg (fun t => add x t) (mul_add y c (S d))) (eqS (add_assoc x (mul y c) (mul y (S d)))))

theorem combine {l₀ l₁ r₀ r₁ c c' : Nat} (ne : c = c' → Absurd) (h : add l₀ (mul l₁ c) = add r₀ (mul r₁ c))
    (k : add l₀ (mul l₁ c') = add r₀ (mul r₁ c')) : And (l₀ = r₀) (l₁ = r₁) :=
  order c c' (And (l₀ = r₀) (l₁ = r₁)) (fun e => exfalso _ (ne e))
    (fun o => o (And (l₀ = r₀) (l₁ = r₁))
      (fun o => exN o fun _ e =>
        combine_step h (Eq.rec (motive := fun x _ => add l₀ (mul l₁ x) = add r₀ (mul r₁ x)) k (eqS e)))
      (fun o => exN o fun _ e =>
        combine_step k (Eq.rec (motive := fun x _ => add l₀ (mul l₁ x) = add r₀ (mul r₁ x)) h (eqS e))))

/-! ### Hashes -/

/-- These two blocks differ and the two hashes agree. -/
def Second (H : Nat → Nat → Nat) (a b x y : Nat) : Prop :=
  And (H a b = H x y) (a = x → b = y → Absurd)

/-- Two blocks with one hash are one block, or the second is a second preimage of the first. -/
theorem node (H : Nat → Nat → Nat) (a b a' b' : Nat) (e : H a b = H a' b') :
    Either (And (a = a') (b = b')) (Second H a b a' b') :=
  dec_eq a a' (Either (And (a = a') (b = b')) (Second H a b a' b'))
    (fun ea => dec_eq b b' (Either (And (a = a') (b = b')) (Second H a b a' b'))
      (fun eb => inl (And.intro ea eb))
      (fun nb => inr (And.intro e (fun _ hb => nb hb))))
    (fun na => inr (And.intro e (fun ha _ => na ha)))

/-! ### Games -/

/-- Of two different challenges one is not zero. -/
theorem pick (f : Nat → Nat) (hd : Distinct f one) (G : Prop) (k : ∀ i r d, add i r = one → f i = S d → G) : G :=
  Nat.rec (motive := fun n => f Z = n → G)
    (fun e0 => Nat.rec (motive := fun n => f one = n → G)
      (fun e1 => exfalso G (hd Z Z Z rfl (eqT e0 (eqS e1))))
      (fun d _ e1 => k one Z d rfl e1) (f one) rfl)
    (fun d _ e0 => k Z one d rfl e0) (f Z) rfl

/-- Soundness for `P` is soundness for whatever follows from `P`. -/
theorem sound_mono (acc : (Nat → Nat → Nat) → (Nat → Nat) → Prop) (b : Nat) (P Q : Prop) (pq : P → Q) (n : Nat) :
    ∀ ms cs, Sound acc b P n ms cs → Sound acc b Q n ms cs :=
  Nat.rec (motive := fun n => ∀ ms cs, Sound acc b P n ms cs → Sound acc b Q n ms cs)
    (fun _ _ h m ha => pq (h m ha))
    (fun _ ih ms cs h m f hd =>
      exN (h m f hd) fun i hi => exN hi fun r hr =>
        Exists.intro i (Exists.intro r (And.intro (andL hr) (ih (pushT m ms) (push (f i) cs) (andR hr))))) n

/-! ### `direct` -/

section Direct

variable (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
  (ex : Nat → (Nat → Nat → Nat) → Nat)

/-- The floor at port `i`. -/
def FloorI (p : Ports) (view : Tms) (d : Nat) (pre post inn out : Nat → Nat) (i : Nat) : Prop :=
  FloorAt sg p out d (capAt p i) (kindAt p i) (look H alu sg ex view pre i) (look H alu sg ex view post i) (inn i) (out i)

/-- What leaves at port `i`, and who signed for it. -/
def LeavesI (p : Ports) (exit : Nat) (view : Tms) (s inn out : Nat → Nat) (i : Nat) : Prop :=
  Nat.rec (motive := fun _ => Prop) True
    (fun k _ => Nat.rec (motive := fun _ => Prop)
      (And (inn i = Nat.zero) (out i = look H alu sg ex view s i))
      (fun k _ => Nat.rec (motive := fun _ => Prop)
        (Nat.rec (motive := fun _ => Prop) True (fun _ _ => out i = Nat.zero) exit)
        (fun k _ => Nat.rec (motive := fun _ => Prop)
          (Nat.rec (motive := fun _ => Prop) True (fun _ _ => out i = Nat.zero) exit)
          (fun _ _ => Exists fun w => out i = Nat.succ w) k) k) k) (kindAt p i)

/-- Both assets leave whole and nothing comes in: the step out of the three ports, whatever the layout. -/
theorem wallet_leaves (view : Tms) (s : Nat → Nat) :
    Leaves H alu sg ex wPorts Z view s zeros
      (push (look H alu sg ex view s Z) (push (look H alu sg ex view s one) zeros)) :=
  fun i => Nat.rec
    (motive := fun i => LeavesI H alu sg ex wPorts Z view s zeros
      (push (look H alu sg ex view s Z) (push (look H alu sg ex view s one) zeros)) i)
    (And.intro rfl rfl)
    (fun i _ => Nat.rec
      (motive := fun i => LeavesI H alu sg ex wPorts Z view s zeros
        (push (look H alu sg ex view s Z) (push (look H alu sg ex view s one) zeros)) (S i))
      (And.intro rfl rfl)
      (fun i _ => Nat.rec
        (motive := fun i => LeavesI H alu sg ex wPorts Z view s zeros
          (push (look H alu sg ex view s Z) (push (look H alu sg ex view s one) zeros)) (S (S i)))
        True.intro (fun _ _ => True.intro) i) i) i

theorem three_ne_one (e : three = one) : Absurd := zero_ne_succ one Absurd (eqS (succ_inj e))

/-- Neither asset leaves. -/
theorem none_out (out : Nat → Nat) (h0 : out Z = Z) (h1 : out one = Z) : NoneOut wPorts out :=
  fun j => Nat.rec (motive := fun j => kindAt wPorts j = one → out j = Z) (fun _ => h0)
    (fun j _ => Nat.rec (motive := fun j => kindAt wPorts (S j) = one → out (S j) = Z) (fun _ => h1)
      (fun j _ => Nat.rec (motive := fun j => kindAt wPorts (S (S j)) = one → out (S (S j)) = Z)
        (fun e => exfalso (out two = Z) (three_ne_one e))
        (fun j _ e => zero_ne_succ Z (out (S (S (S j))) = Z) e) j) j) j

/-- The floor of the three ports from the two equations and the guard's condition, whatever the layout. -/
theorem wallet_floor (view : Tms) (d : Nat) (pre post inn out : Nat → Nat)
    (a0 : add (look H alu sg ex view pre Z) (inn Z) = add (look H alu sg ex view post Z) (out Z))
    (a1 : add (look H alu sg ex view pre one) (inn one) = add (look H alu sg ex view post one) (out one))
    (g : Either (And (NoneOut wPorts out) (look H alu sg ex view post two = look H alu sg ex view pre two))
      (Signed sg (look H alu sg ex view pre two) d)) :
    Floor H alu sg ex wPorts view d pre post inn out :=
  fun i => Nat.rec (motive := fun i => FloorI H alu sg ex wPorts view d pre post inn out i) a0
    (fun i _ => Nat.rec (motive := fun i => FloorI H alu sg ex wPorts view d pre post inn out (S i)) a1
      (fun i _ => Nat.rec (motive := fun i => FloorI H alu sg ex wPorts view d pre post inn out (S (S i))) g
        (fun _ _ => True.intro) i) i) i

/-- What the guard's formula gives, for a message with the old key `k` and the new key `k'`. -/
theorem guard_floor (d k k' r t pk : Nat) (out : Nat → Nat) (e : pk = k)
    (g : Either (And (out Z = Z) (And (out one = Z) (k' = k))) (sg k d r t = one)) :
    Either (And (NoneOut wPorts out) (k' = pk)) (Signed sg pk d) :=
  g (Either (And (NoneOut wPorts out) (k' = pk)) (Signed sg pk d))
    (fun l => inl (And.intro (none_out out (andL l) (andL (andR l))) (eqT (andR (andR l)) (eqS e))))
    (fun s => inr (Exists.intro r (Exists.intro t (Eq.rec (motive := fun x _ => sg x d r t = one) s (eqS e)))))

theorem direct_cage : Cage H alu sg ex wPorts directCode zeros Z Z comA viewA Fm.tt :=
  fun s post ctx inn out _ m h =>
    node H (s Z) (H (s one) (H (s two) Z)) (m Z) (H (m one) (H (m two) Z)) (eqS (andL h))
      (Either (Kept H alu sg ex wPorts comA viewA Fm.tt s post ctx inn out) (Clash H alu sg ex comA s))
      (fun e0 => node H (s one) (H (s two) Z) (m one) (H (m two) Z) (andR e0)
        (Either (Kept H alu sg ex wPorts comA viewA Fm.tt s post ctx inn out) (Clash H alu sg ex comA s))
        (fun e1 => node H (s two) Z (m two) Z (andR e1)
          (Either (Kept H alu sg ex wPorts comA viewA Fm.tt s post ctx inn out) (Clash H alu sg ex comA s))
          (fun e2 => inl (Exists.intro (push (m three) (push (m four) (push (m five) zeros)))
            (And.intro (eqS (andL (andR h)))
              (And.intro
                (wallet_floor H alu sg ex viewA (dig H wPorts ctx (root H alu sg ex comA s) post inn out) s
                  (push (m three) (push (m four) (push (m five) zeros))) inn out
                  (eqT (congrArg (fun t => add t (inn Z)) (andL e0)) (andL (andL (andR (andR h)))))
                  (eqT (congrArg (fun t => add t (inn one)) (andL e1)) (andR (andL (andR (andR h)))))
                  (guard_floor sg (dig H wPorts ctx (root H alu sg ex comA s) post inn out) (m two) (m five) (m six) (m seven)
                    (s two) out (andL e2) (andR (andR (andR h)))))
                True.intro))))
          (fun w => inr (inr (inl (inr (inl (inr (inr (Exists.intro _ (Exists.intro _ w))))))))))
        (fun w => inr (inr (inl (inr (inr (Exists.intro _ (Exists.intro _ w))))))))
      (fun w => inr (inr (inr (Exists.intro _ (Exists.intro _ w)))))

theorem direct_exit : FireExit H alu sg ex wPorts Z directCode zeros Z comA viewA Fm.tt :=
  fun s _ _ => Exists.intro zeros (Exists.intro (push (s Z) (push (s one) zeros))
    (Exists.intro (H Z (H Z (H (s two) Z)))
      (And.intro (wallet_leaves H alu sg ex viewA s) fun au =>
        exN (au two) fun r hr => exN hr fun t ht =>
          Exists.intro (push (s Z) (push (s one) (push (s two) (push Z (push Z (push (s two) (push r (push t zeros))))))))
            (And.intro rfl (And.intro rfl (And.intro
              (And.intro (eqS (zero_add (s Z))) (eqS (zero_add (s one)))) (inr ht)))))))

/-- **`direct` is admitted**, with no label, whatever the identity permits. -/
theorem direct_admitted (permitted : Lbls) :
    AdmitsVerifier wPorts Z permitted directCode Tms.nil Z n0 comA viewA Fm.tt Lbls.nil :=
  And.intro (fun _ _ h => exfalso _ h) fun H alu sg ex _ _ => And.intro (direct_cage H alu sg ex) (direct_exit H alu sg ex)

/-! ### `tree` -/

theorem tree_cage : Cage H alu sg ex wPorts treeCode zeros Z Z comB viewB Fm.tt :=
  fun s post ctx inn out _ m h =>
    node H (H (s one) (s two)) (s Z) (H (m Z) (m one)) (m two) (eqS (andL (andL h)))
      (Either (Kept H alu sg ex wPorts comB viewB Fm.tt s post ctx inn out) (Clash H alu sg ex comB s))
      (fun e0 => node H (s one) (s two) (m Z) (m one) (andL e0)
        (Either (Kept H alu sg ex wPorts comB viewB Fm.tt s post ctx inn out) (Clash H alu sg ex comB s))
        (fun e1 => inl (Exists.intro (push (m five) (push (m three) (push (m four) zeros)))
          (And.intro (eqS (andR (andL h)))
            (And.intro
              (wallet_floor H alu sg ex viewB (dig H wPorts ctx (root H alu sg ex comB s) post inn out) s
                (push (m five) (push (m three) (push (m four) zeros))) inn out
                (eqT (congrArg (fun t => add t (inn Z)) (andL e1)) (andL (andL (andR h))))
                (eqT (congrArg (fun t => add t (inn one)) (andR e1)) (andR (andL (andR h))))
                (guard_floor sg (dig H wPorts ctx (root H alu sg ex comB s) post inn out) (m two) (m five) (m six) (m seven)
                  (s Z) out (andR e0) (andR (andR h))))
              True.intro))))
        (fun w => inr (inl (inr (inr (Exists.intro _ (Exists.intro _ w)))))))
      (fun w => inr (inr (inr (Exists.intro _ (Exists.intro _ w)))))

theorem tree_exit : FireExit H alu sg ex wPorts Z treeCode zeros Z comB viewB Fm.tt :=
  fun s _ _ => Exists.intro zeros (Exists.intro (push (s one) (push (s two) zeros))
    (Exists.intro (H (H Z Z) (s Z))
      (And.intro (wallet_leaves H alu sg ex viewB s) fun au =>
        exN (au two) fun r hr => exN hr fun t ht =>
          Exists.intro (push (s one) (push (s two) (push (s Z) (push Z (push Z (push (s Z) (push r (push t zeros))))))))
            (And.intro (And.intro rfl rfl) (And.intro
              (And.intro (eqS (zero_add (s one))) (eqS (zero_add (s two)))) (inr ht))))))

/-- **`tree` is admitted**: another layout and another commitment, the same identity. -/
theorem tree_admitted (permitted : Lbls) :
    AdmitsVerifier wPorts Z permitted treeCode Tms.nil Z n0 comB viewB Fm.tt Lbls.nil :=
  And.intro (fun _ _ h => exfalso _ h) fun H alu sg ex _ _ => And.intro (tree_cage H alu sg ex) (tree_exit H alu sg ex)

/-! ### `fold` is a proof system for what `tree` accepts -/

section Fold

variable (hd inn out : Nat → Nat)

/-- The two sides of the combination, for the first message `x` and the challenges `q0` (the last) and `q1`. -/
def foldL (x : Nat → Nat) (q0 q1 : Nat) : Nat :=
  add (add Z (mul (add (x Z) (inn Z)) q0)) (mul (add (x one) (inn one)) q1)
def foldR (x : Nat → Nat) (q0 q1 : Nat) : Nat :=
  add (add Z (mul (add (x three) (out Z)) q0)) (mul (add (x four) (out one)) q1)

/-- What the loop leaves in the registers. -/
theorem fold_eq (x m2 m3 : Nat → Nat) (q0 q1 : Nat)
    (h : Acc H alu sg ex foldCode zeros hd inn out (pushT m3 (pushT m2 (pushT x noMsgs))) (push q0 (push q1 zeros))) :
    foldL inn x q0 q1 = foldR out x q0 q1 :=
  andR (andR (andR (andR (andR h))))

/-- With both equations, what `fold` accepted `tree` accepts. -/
theorem fold_tree (x m2 m3 : Nat → Nat) (q0 q1 : Nat)
    (h : Acc H alu sg ex foldCode zeros hd inn out (pushT m3 (pushT m2 (pushT x noMsgs))) (push q0 (push q1 zeros)))
    (e0 : add (x Z) (inn Z) = add (x three) (out Z)) (e1 : add (x one) (inn one) = add (x four) (out one)) :
    Exists fun m : Nat → Nat => Acc H alu sg ex treeCode zeros hd inn out (single m) zeros :=
  Exists.intro x (And.intro (andL (andL h)) (And.intro (And.intro e0 e1) (andR (andL h))))

theorem norm_side (l c t : Nat) : add (add Z (mul l c)) t = add t (mul l c) :=
  eqT (congrArg (fun u => add u t) (zero_add (mul l c))) (add_comm (mul l c) t)

/-- The first equation holds: only the challenge zero hides a failure of the other. -/
theorem fold_round_a (x : Nat → Nat) (q1 : Nat) (e1 : add (x one) (inn one) = add (x four) (out one)) :
    Sound (fun ms cs => Acc H alu sg ex foldCode zeros hd inn out ms cs) one
      (Exists fun m : Nat → Nat => Acc H alu sg ex treeCode zeros hd inn out (single m) zeros) one
      (pushT x noMsgs) (push q1 zeros) :=
  fun m2 f2 hd2 =>
    dec_eq (add (x Z) (inn Z)) (add (x three) (out Z))
      (Exists fun i => Exists fun r => And (add i r = one)
        (Sound (fun ms cs => Acc H alu sg ex foldCode zeros hd inn out ms cs) one
          (Exists fun m : Nat → Nat => Acc H alu sg ex treeCode zeros hd inn out (single m) zeros) Z
          (pushT m2 (pushT x noMsgs)) (push (f2 i) (push q1 zeros))))
      (fun e0 => Exists.intro Z (Exists.intro one (And.intro rfl
        fun m3 h => fold_tree H alu sg ex hd inn out x m2 m3 (f2 Z) q1 h e0 e1)))
      (fun ne0 => pick f2 hd2 _ fun i r d hir hq => Exists.intro i (Exists.intro r (And.intro hir
        fun m3 h => exfalso _ (ne0 (mul_cancel d (add (x Z) (inn Z)) (add (x three) (out Z))
          (Eq.rec (motive := fun c _ => mul (add (x Z) (inn Z)) c = mul (add (x three) (out Z)) c)
            (cancel_l Z (cancel_r (mul (add (x one) (inn one)) q1)
              (eqT (fold_eq H alu sg ex hd inn out x m2 m3 (f2 i) q1 h)
                (congrArg (fun t => add (add Z (mul (add (x three) (out Z)) (f2 i))) (mul t q1)) (eqS e1)))))
            hq))))))

/-- The first equation fails and its challenge is not zero: at most one second challenge passes. -/
theorem fold_round_b (x : Nat → Nat) (q1 d1 : Nat) (hq1 : q1 = S d1)
    (ne1 : add (x one) (inn one) = add (x four) (out one) → Absurd) :
    Sound (fun ms cs => Acc H alu sg ex foldCode zeros hd inn out ms cs) one
      (Exists fun m : Nat → Nat => Acc H alu sg ex treeCode zeros hd inn out (single m) zeros) one
      (pushT x noMsgs) (push q1 zeros) :=
  fun m2 f2 hd2 =>
    dec_eq (foldL inn x (f2 Z) q1) (foldR out x (f2 Z) q1)
      (Exists fun i => Exists fun r => And (add i r = one)
        (Sound (fun ms cs => Acc H alu sg ex foldCode zeros hd inn out ms cs) one
          (Exists fun m : Nat → Nat => Acc H alu sg ex treeCode zeros hd inn out (single m) zeros) Z
          (pushT m2 (pushT x noMsgs)) (push (f2 i) (push q1 zeros))))
      (fun e => Exists.intro one (Exists.intro Z (And.intro rfl
        fun m3 h => exfalso _ (ne1 (mul_cancel d1 (add (x one) (inn one)) (add (x four) (out one))
          (Eq.rec (motive := fun c _ => mul (add (x one) (inn one)) c = mul (add (x four) (out one)) c)
            (andL (combine (hd2 Z Z Z rfl)
              (eqT (eqS (norm_side (add (x Z) (inn Z)) (f2 Z) (mul (add (x one) (inn one)) q1)))
                (eqT e (norm_side (add (x three) (out Z)) (f2 Z) (mul (add (x four) (out one)) q1))))
              (eqT (eqS (norm_side (add (x Z) (inn Z)) (f2 one) (mul (add (x one) (inn one)) q1)))
                (eqT (fold_eq H alu sg ex hd inn out x m2 m3 (f2 one) q1 h)
                  (norm_side (add (x three) (out Z)) (f2 one) (mul (add (x four) (out one)) q1))))))
            hq1))))))
      (fun ne => Exists.intro Z (Exists.intro one (And.intro rfl
        fun m3 h => exfalso _ (ne (fold_eq H alu sg ex hd inn out x m2 m3 (f2 Z) q1 h)))))

/-- **`fold` is sound for what `tree` accepts, and errs on at most one challenge a round.** -/
theorem fold_sound :
    Sound (fun ms cs => Acc H alu sg ex foldCode zeros hd inn out ms cs) one
      (Exists fun m : Nat → Nat => Acc H alu sg ex treeCode zeros hd inn out (single m) zeros) two noMsgs zeros :=
  fun x f1 hd1 =>
    dec_eq (add (x one) (inn one)) (add (x four) (out one))
      (Exists fun i => Exists fun r => And (add i r = one)
        (Sound (fun ms cs => Acc H alu sg ex foldCode zeros hd inn out ms cs) one
          (Exists fun m : Nat → Nat => Acc H alu sg ex treeCode zeros hd inn out (single m) zeros) one
          (pushT x noMsgs) (push (f1 i) zeros)))
      (fun e1 => Exists.intro Z (Exists.intro one (And.intro rfl (fold_round_a H alu sg ex hd inn out x (f1 Z) e1))))
      (fun ne1 => pick f1 hd1 _ fun i r d hir hq => Exists.intro i (Exists.intro r (And.intro hir
        (fold_round_b H alu sg ex hd inn out x (f1 i) d hq ne1))))

/-- What `tree` accepts has a proof, whatever the challenges. -/
theorem fold_complete (m : Nat → Nat) (h : Acc H alu sg ex treeCode zeros hd inn out (single m) zeros) :
    Wins (fun ms cs => Acc H alu sg ex foldCode zeros hd inn out ms cs) two noMsgs zeros :=
  Exists.intro m fun c1 => Exists.intro zeros fun c2 => Exists.intro zeros
    (And.intro (And.intro (andL h) (andR (andR h)))
      (And.intro True.intro (And.intro True.intro (And.intro True.intro (And.intro
        (And.intro (And.intro True.intro (And.intro True.intro True.intro))
          (And.intro (And.intro True.intro (And.intro True.intro True.intro)) True.intro))
        (eqT (congrArg (fun t => add (add Z (mul t c2)) (mul (add (m one) (inn one)) c1)) (andL (andL (andR h))))
          (congrArg (fun t => add (add Z (mul (add (m three) (out Z)) c2)) (mul t c1)) (andR (andL (andR h))))))))))

end Fold

end Direct

/-- **The statement about `fold` alone**: no cell, no port, no state in it. -/
theorem fold_refines : Refines foldCode Tms.nil two n1 treeCode :=
  fun H alu sg ex _ hd inn out =>
    And.intro (fold_sound H alu sg ex hd inn out) (fold_complete H alu sg ex hd inn out)

/-! ### A proof system under a cell -/

/-- **A cell that admits a program admits every proof system for what the program accepts.** The round-by-round
bound is the proof system's; the floor, the invariant and the way out are the cell's. -/
theorem admits_of_refines (ports : Ports) (exit : Nat) (permitted : Lbls) (code : Code) (vk : Tms) (rounds : Nat)
    (bound : Bits) (spec : Code) (com : Tm) (view : Tms) (inv : Fm) (labels : Lbls)
    (hr : Refines code vk rounds bound spec)
    (ha : AdmitsVerifier ports exit permitted spec vk Z n0 com view inv labels) :
    AdmitsVerifier ports exit permitted code vk rounds bound com view inv labels :=
  And.intro (andL ha) fun H alu sg ex hl ht =>
    And.intro
      (fun s post ctx inn out hi =>
        sound_mono
          (fun ms cs =>
            Acc H alu sg ex code (look H alu sg ex vk zeros) (head (root H alu sg ex com s) post ctx) inn out ms cs)
          (num bound)
          (Exists fun m : Nat → Nat =>
            Acc H alu sg ex spec (look H alu sg ex vk zeros) (head (root H alu sg ex com s) post ctx) inn out (single m) zeros)
          (Either (Kept H alu sg ex ports com view inv s post ctx inn out) (Clash H alu sg ex com s))
          (fun pw => exF pw fun m hm => andL ((andR ha) H alu sg ex hl ht) s post ctx inn out hi m hm)
          rounds noMsgs zeros
          (andL (hr H alu sg ex hl (head (root H alu sg ex com s) post ctx) inn out)))
      (fun s ctx hi =>
        exF (andR ((andR ha) H alu sg ex hl ht) s ctx hi) fun inn hinn => exF hinn fun out hout => exN hout fun post hp =>
          Exists.intro inn (Exists.intro out (Exists.intro post (And.intro (andL hp) fun au =>
            exF (andR hp au) fun m hm =>
              andR (hr H alu sg ex hl (head (root H alu sg ex com s) post ctx) inn out) m hm))))

/-- **`fold` is admitted**: the statement about the proof system under the cell that admits `tree`. -/
theorem fold_admitted (permitted : Lbls) :
    AdmitsVerifier wPorts Z permitted foldCode Tms.nil two n1 comB viewB Fm.tt Lbls.nil :=
  admits_of_refines wPorts Z permitted foldCode Tms.nil two n1 treeCode comB viewB Fm.tt Lbls.nil fold_refines
    (tree_admitted permitted)

/-! ### An external verifier -/

/-- **A cell that admits a program admits an external verifier labelled with it**, when the identity permits
the label. What is assumed is the label and nothing else. -/
theorem symmC {a b : Code} (h : a = b) : b = a := Eq.rec (motive := fun x _ => x = a) rfl h

theorem attested_admits (ports : Ports) (exit : Nat) (permitted : Lbls) (k : Nat) (spec : Code) (vk : Tms) (com : Tm)
    (view : Tms) (inv : Fm) (hk : MemL k spec permitted)
    (ha : AdmitsVerifier ports exit permitted spec vk Z n0 com view inv Lbls.nil) :
    AdmitsVerifier ports exit permitted (Code.assert (Fm.eq (Tm.ext k) L(n1))) vk Z n0 com view inv
      (Lbls.cons k spec Lbls.nil) :=
  And.intro
    (fun k' c' h => h (MemL k' c' permitted)
      (fun e => Eq.rec (motive := fun x _ => MemL x c' permitted)
        (Eq.rec (motive := fun y _ => MemL k y permitted) hk (symmC (andR e))) (eqS (andL e)))
      (fun a => exfalso _ a))
    fun H alu sg ex hl ht =>
      And.intro
        (fun s post ctx inn out hi m h =>
          exF (andL ((andL ht) (head (root H alu sg ex com s) post ctx) inn out) m h) fun w hw =>
            andL ((andR ha) H alu sg ex hl True.intro) s post ctx inn out hi w hw)
        (fun s ctx hi =>
          exF (andR ((andR ha) H alu sg ex hl True.intro) s ctx hi) fun inn hinn => exF hinn fun out hout =>
            exN hout fun post hp =>
              Exists.intro inn (Exists.intro out (Exists.intro post (And.intro (andL hp) fun au =>
                exF (andR hp au) fun m hm =>
                  exF (andR ((andL ht) (head (root H alu sg ex com s) post ctx) inn out) m hm) fun w hw =>
                    Exists.intro w hw))))

/-- External verifier `7`, labelled with `direct`, for the identity that permits it as that. -/
theorem attested_admitted :
    AdmitsVerifier wPorts Z (Lbls.cons seven directCode Lbls.nil) (Code.assert (Fm.eq (Tm.ext seven) L(n1))) Tms.nil Z n0
      comA viewA Fm.tt (Lbls.cons seven directCode Lbls.nil) :=
  attested_admits wPorts Z (Lbls.cons seven directCode Lbls.nil) seven directCode Tms.nil comA viewA Fm.tt
    (inl (And.intro rfl rfl)) (direct_admitted (Lbls.cons seven directCode Lbls.nil))

/-! ### Layouts -/

/-- The ports read the same in two states, port by port. -/
def SameAt (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
    (ex : Nat → (Nat → Nat → Nat) → Nat) (view view' : Tms) (s s' : Nat → Nat) (i : Nat) : Prop :=
  look H alu sg ex view s i = look H alu sg ex view' s' i

/-- **The chain's state moves to the tree's layout.** -/
theorem migrate_a_b : Migrates toTreeCode Tms.nil Z n0 comA viewA Fm.tt comB viewB Fm.tt :=
  fun H alu sg ex _ s _ =>
    And.intro
      (fun post m h =>
        node H (s Z) (H (s one) (H (s two) Z)) (m Z) (H (m one) (H (m two) Z)) (eqS (andL h))
          (Either (Carried H alu sg ex viewA comB viewB Fm.tt s post) (Clash H alu sg ex comA s))
          (fun e0 => node H (s one) (H (s two) Z) (m one) (H (m two) Z) (andR e0)
            (Either (Carried H alu sg ex viewA comB viewB Fm.tt s post) (Clash H alu sg ex comA s))
            (fun e1 => node H (s two) Z (m two) Z (andR e1)
              (Either (Carried H alu sg ex viewA comB viewB Fm.tt s post) (Clash H alu sg ex comA s))
              (fun e2 => inl (Exists.intro (push (m two) (push (m Z) (push (m one) zeros)))
                (And.intro (eqS (andR h))
                  (And.intro
                    (fun i => Nat.rec
                      (motive := fun i => SameAt H alu sg ex viewA viewB s (push (m two) (push (m Z) (push (m one) zeros))) i)
                      (andL e0)
                      (fun i _ => Nat.rec
                        (motive := fun i =>
                          SameAt H alu sg ex viewA viewB s (push (m two) (push (m Z) (push (m one) zeros))) (S i))
                        (andL e1)
                        (fun i _ => Nat.rec
                          (motive := fun i =>
                            SameAt H alu sg ex viewA viewB s (push (m two) (push (m Z) (push (m one) zeros))) (S (S i)))
                          (andL e2) (fun _ _ => rfl) i) i) i)
                    True.intro))))
              (fun w => inr (inr (inl (inr (inl (inr (inr (Exists.intro _ (Exists.intro _ w))))))))))
            (fun w => inr (inr (inl (inr (inr (Exists.intro _ (Exists.intro _ w))))))))
          (fun w => inr (inr (inr (Exists.intro _ (Exists.intro _ w))))))
      (Exists.intro (H (H (s Z) (s one)) (s two))
        (Exists.intro (push (s Z) (push (s one) (push (s two) zeros))) (And.intro rfl rfl)))

/-- **And back.** -/
theorem migrate_b_a : Migrates toChainCode Tms.nil Z n0 comB viewB Fm.tt comA viewA Fm.tt :=
  fun H alu sg ex _ s _ =>
    And.intro
      (fun post m h =>
        node H (H (s one) (s two)) (s Z) (H (m Z) (m one)) (m two) (eqS (andL h))
          (Either (Carried H alu sg ex viewB comA viewA Fm.tt s post) (Clash H alu sg ex comB s))
          (fun e0 => node H (s one) (s two) (m Z) (m one) (andL e0)
            (Either (Carried H alu sg ex viewB comA viewA Fm.tt s post) (Clash H alu sg ex comB s))
            (fun e1 => inl (Exists.intro (push (m Z) (push (m one) (push (m two) zeros)))
              (And.intro (eqS (andR h))
                (And.intro
                  (fun i => Nat.rec
                    (motive := fun i => SameAt H alu sg ex viewB viewA s (push (m Z) (push (m one) (push (m two) zeros))) i)
                    (andL e1)
                    (fun i _ => Nat.rec
                      (motive := fun i =>
                        SameAt H alu sg ex viewB viewA s (push (m Z) (push (m one) (push (m two) zeros))) (S i))
                      (andR e1)
                      (fun i _ => Nat.rec
                        (motive := fun i =>
                          SameAt H alu sg ex viewB viewA s (push (m Z) (push (m one) (push (m two) zeros))) (S (S i)))
                        (andR e0) (fun _ _ => rfl) i) i) i)
                  True.intro))))
            (fun w => inr (inl (inr (inr (Exists.intro _ (Exists.intro _ w)))))))
          (fun w => inr (inr (inr (Exists.intro _ (Exists.intro _ w))))))
      (Exists.intro (H (s one) (H (s two) (H (s Z) Z)))
        (Exists.intro (push (s one) (push (s two) (push (s Z) zeros))) (And.intro rfl rfl)))

/-- **A verifier is replaced without a change of layout by the check that the root stays.** -/
theorem migrate_same (com : Tm) (view : Tms) (inv : Fm) :
    Migrates (Code.assert (Fm.eq T(n1, n0) T(n1, n1))) Tms.nil Z n0 com view inv com view inv :=
  fun H alu sg ex _ s hi =>
    And.intro
      (fun _ _ h => inl (Exists.intro s (And.intro (eqS h) (And.intro (fun _ => rfl) hi))))
      (Exists.intro (root H alu sg ex com s) (Exists.intro zeros rfl))

/-! ### The chain's verifier and the tree's do the same

The programs that take one's states and proofs to the other's read the state before the step from tape 0, the message that was taken from tape
5 and the new signature of the key's holder from the words 4 and 5 of tape 4. -/

local notation "toB" => Tms.cons T(n0, n2) (Tms.cons T(n0, n0) (Tms.cons T(n0, n1) Tms.nil))
local notation "nxtB" => Tms.cons T(n5, n5) (Tms.cons T(n5, n3) (Tms.cons T(n5, n4) Tms.nil))
local notation "witB" =>
  Tms.cons T(n0, n0) (Tms.cons T(n0, n1) (Tms.cons T(n0, n2) (Tms.cons T(n5, n3) (Tms.cons T(n5, n4) (Tms.cons T(n5, n5)
    (Tms.cons T(n4, n4) (Tms.cons T(n4, n5) Tms.nil)))))))
local notation "toA" => Tms.cons T(n0, n1) (Tms.cons T(n0, n2) (Tms.cons T(n0, n0) Tms.nil))
local notation "nxtA" => Tms.cons T(n5, n3) (Tms.cons T(n5, n4) (Tms.cons T(n5, n5) Tms.nil))
local notation "witA" =>
  Tms.cons T(n0, n1) (Tms.cons T(n0, n2) (Tms.cons T(n0, n0) (Tms.cons T(n5, n3) (Tms.cons T(n5, n4) (Tms.cons T(n5, n5)
    (Tms.cons T(n4, n4) (Tms.cons T(n4, n5) Tms.nil)))))))

/-- The translated root and all port readings agree for two openings of the same root,
unless the two openings collide at the same commitment node. -/
theorem binding_a_b (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
    (ex : Nat → (Nat → Nat → Nat) → Nat) (s s₁ : Nat → Nat)
    (e : root H alu sg ex comA s₁ = root H alu sg ex comA s) :
    Either
      (And (root H alu sg ex comB (look H alu sg ex toB s₁) = root H alu sg ex comB (look H alu sg ex toB s))
        (∀ i, look H alu sg ex viewA s₁ i = look H alu sg ex viewA s i))
      (ClashAt H alu sg ex comA s s₁) :=
  node H (s Z) (H (s one) (H (s two) Z)) (s₁ Z) (H (s₁ one) (H (s₁ two) Z)) (eqS e)
    (Either
      (And (root H alu sg ex comB (look H alu sg ex toB s₁) = root H alu sg ex comB (look H alu sg ex toB s))
        (∀ i, look H alu sg ex viewA s₁ i = look H alu sg ex viewA s i))
      (ClashAt H alu sg ex comA s s₁))
    (fun e0 => node H (s one) (H (s two) Z) (s₁ one) (H (s₁ two) Z) (andR e0)
      (Either
        (And (root H alu sg ex comB (look H alu sg ex toB s₁) = root H alu sg ex comB (look H alu sg ex toB s))
          (∀ i, look H alu sg ex viewA s₁ i = look H alu sg ex viewA s i))
        (ClashAt H alu sg ex comA s s₁))
      (fun e1 => node H (s two) Z (s₁ two) Z (andR e1)
        (Either
          (And (root H alu sg ex comB (look H alu sg ex toB s₁) = root H alu sg ex comB (look H alu sg ex toB s))
            (∀ i, look H alu sg ex viewA s₁ i = look H alu sg ex viewA s i))
          (ClashAt H alu sg ex comA s s₁))
        (fun e2 => inl (And.intro
          (eqT (congrArg (fun x => H (H x (s₁ one)) (s₁ two)) (eqS (andL e0)))
            (eqT (congrArg (fun x => H (H (s Z) x) (s₁ two)) (eqS (andL e1)))
              (congrArg (fun x => H (H (s Z) (s one)) x) (eqS (andL e2)))))
          (fun i => Nat.rec (motive := fun i => SameAt H alu sg ex viewA viewA s₁ s i) (eqS (andL e0))
            (fun i _ => Nat.rec (motive := fun i => SameAt H alu sg ex viewA viewA s₁ s (S i)) (eqS (andL e1))
              (fun i _ => Nat.rec (motive := fun i => SameAt H alu sg ex viewA viewA s₁ s (S (S i))) (eqS (andL e2))
                (fun _ _ => rfl) i) i) i)))
        (fun w => inr (inr (inl (inr (inl (inr (inr w))))))))
      (fun w => inr (inr (inl (inr (inr w))))))
    (fun w => inr (inr (inr w)))

/-- **Every step of the chain's verifier is one of the tree's.** -/
theorem follows_a_b (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
    (ex : Nat → (Nat → Nat → Nat) → Nat) :
    Follows H alu sg ex wPorts directCode zeros comA viewA Fm.tt treeCode zeros comB viewB Fm.tt toB nxtB witB nxtA :=
  fun s _ =>
    And.intro True.intro
      (And.intro
        (fun i => Nat.rec (motive := fun i => SameAt H alu sg ex viewA viewB s (look H alu sg ex toB s) i) rfl
          (fun i _ => Nat.rec (motive := fun i => SameAt H alu sg ex viewA viewB s (look H alu sg ex toB s) (S i)) rfl
            (fun i _ => Nat.rec (motive := fun i => SameAt H alu sg ex viewA viewB s (look H alu sg ex toB s) (S (S i))) rfl
              (fun _ _ => rfl) i) i) i)
        (And.intro
          (fun s₁ _ e => binding_a_b H alu sg ex s s₁ e)
          (fun post ctx inn out m h =>
            binding_a_b H alu sg ex s (push (m Z) (push (m one) (push (m two) zeros))) (andL h) _
              (fun same => inl (And.intro
                (fun g re => And.intro (And.intro rfl rfl) (And.intro
                  (And.intro (eqT (congrArg (fun t => add t (inn Z)) (eqS ((andR same) Z))) (andL (andL (andR (andR h)))))
                    (eqT (congrArg (fun t => add t (inn one)) (eqS ((andR same) one))) (andR (andL (andR (andR h))))))
                  ((andR (andR (andR h)))
                    (Either (And (out Z = Z) (And (out one = Z) (m five = s two)))
                      (sg (s two)
                        (dig H wPorts ctx (root H alu sg ex comB (look H alu sg ex toB s))
                          (root H alu sg ex comB (landed H alu sg ex comA nxtB s post ctx inn out m)) inn out)
                        (g four) (g five) = one))
                    (fun l => inl (And.intro (andL l) (And.intro (andL (andR l)) (eqT (andR (andR l)) ((andR same) two)))))
                    (fun sgn => inr (re two (Exists.intro (m six) (Exists.intro (m seven)
                      (Eq.rec (motive := fun x _ => sg x (dig H wPorts ctx (root H alu sg ex comA s) post inn out) (m six) (m seven) = one)
                        sgn ((andR same) two)))))))))
                (fun s₂ hp =>
                  binding_a_b H alu sg ex s₂ (push (m three) (push (m four) (push (m five) zeros)))
                    (eqT (andL (andR h)) hp)
                    (Either
                      (root H alu sg ex comB (landed H alu sg ex comA nxtB s post ctx inn out m) =
                        root H alu sg ex comB (look H alu sg ex toB s₂))
                      (And (post = root H alu sg ex comA (push (m three) (push (m four) (push (m five) zeros))))
                      (ClashAt H alu sg ex comA s₂ (push (m three) (push (m four) (push (m five) zeros))))))
                    (fun both => inl (andL both)) (fun w => inr (And.intro (eqS (andL (andR h))) w)))))
              (fun w => inr (And.intro (andL h) w)))))

/-- The translated root and all port readings agree for two openings of the same root,
unless the two openings collide at the same commitment node. -/
theorem binding_b_a (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
    (ex : Nat → (Nat → Nat → Nat) → Nat) (s s₁ : Nat → Nat)
    (e : root H alu sg ex comB s₁ = root H alu sg ex comB s) :
    Either
      (And (root H alu sg ex comA (look H alu sg ex toA s₁) = root H alu sg ex comA (look H alu sg ex toA s))
        (∀ i, look H alu sg ex viewB s₁ i = look H alu sg ex viewB s i))
      (ClashAt H alu sg ex comB s s₁) :=
  node H (H (s one) (s two)) (s Z) (H (s₁ one) (s₁ two)) (s₁ Z) (eqS e)
    (Either
      (And (root H alu sg ex comA (look H alu sg ex toA s₁) = root H alu sg ex comA (look H alu sg ex toA s))
        (∀ i, look H alu sg ex viewB s₁ i = look H alu sg ex viewB s i))
      (ClashAt H alu sg ex comB s s₁))
    (fun e0 => node H (s one) (s two) (s₁ one) (s₁ two) (andL e0)
      (Either
        (And (root H alu sg ex comA (look H alu sg ex toA s₁) = root H alu sg ex comA (look H alu sg ex toA s))
          (∀ i, look H alu sg ex viewB s₁ i = look H alu sg ex viewB s i))
        (ClashAt H alu sg ex comB s s₁))
      (fun e1 => inl (And.intro
        (eqT (congrArg (fun x => H x (H (s₁ two) (H (s₁ Z) Z))) (eqS (andL e1)))
          (eqT (congrArg (fun x => H (s one) (H x (H (s₁ Z) Z))) (eqS (andR e1)))
            (congrArg (fun x => H (s one) (H (s two) (H x Z))) (eqS (andR e0)))))
        (fun i => Nat.rec (motive := fun i => SameAt H alu sg ex viewB viewB s₁ s i) (eqS (andL e1))
          (fun i _ => Nat.rec (motive := fun i => SameAt H alu sg ex viewB viewB s₁ s (S i)) (eqS (andR e1))
            (fun i _ => Nat.rec (motive := fun i => SameAt H alu sg ex viewB viewB s₁ s (S (S i))) (eqS (andR e0))
              (fun _ _ => rfl) i) i) i)))
      (fun w => inr (inl (inr (inr w)))))
    (fun w => inr (inr (inr w)))

/-- **And every step of the tree's verifier is one of the chain's.** -/
theorem follows_b_a (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
    (ex : Nat → (Nat → Nat → Nat) → Nat) :
    Follows H alu sg ex wPorts treeCode zeros comB viewB Fm.tt directCode zeros comA viewA Fm.tt toA nxtA witA nxtB :=
  fun s _ =>
    And.intro True.intro
      (And.intro
        (fun i => Nat.rec (motive := fun i => SameAt H alu sg ex viewB viewA s (look H alu sg ex toA s) i) rfl
          (fun i _ => Nat.rec (motive := fun i => SameAt H alu sg ex viewB viewA s (look H alu sg ex toA s) (S i)) rfl
            (fun i _ => Nat.rec (motive := fun i => SameAt H alu sg ex viewB viewA s (look H alu sg ex toA s) (S (S i))) rfl
              (fun _ _ => rfl) i) i) i)
        (And.intro
          (fun s₁ _ e => binding_b_a H alu sg ex s s₁ e)
          (fun post ctx inn out m h =>
            binding_b_a H alu sg ex s (push (m two) (push (m Z) (push (m one) zeros))) (andL (andL h)) _
              (fun same => inl (And.intro
                (fun g re => And.intro rfl (And.intro rfl (And.intro
                  (And.intro (eqT (congrArg (fun t => add t (inn Z)) (eqS ((andR same) Z))) (andL (andL (andR h))))
                    (eqT (congrArg (fun t => add t (inn one)) (eqS ((andR same) one))) (andR (andL (andR h)))))
                  ((andR (andR h))
                    (Either (And (out Z = Z) (And (out one = Z) (m five = s Z)))
                      (sg (s Z)
                        (dig H wPorts ctx (root H alu sg ex comA (look H alu sg ex toA s))
                          (root H alu sg ex comA (landed H alu sg ex comB nxtA s post ctx inn out m)) inn out)
                        (g four) (g five) = one))
                    (fun l => inl (And.intro (andL l) (And.intro (andL (andR l)) (eqT (andR (andR l)) ((andR same) two)))))
                    (fun sgn => inr (re two (Exists.intro (m six) (Exists.intro (m seven)
                      (Eq.rec (motive := fun x _ => sg x (dig H wPorts ctx (root H alu sg ex comB s) post inn out) (m six) (m seven) = one)
                        sgn ((andR same) two))))))))))
                (fun s₂ hp =>
                  binding_b_a H alu sg ex s₂ (push (m five) (push (m three) (push (m four) zeros)))
                    (eqT (andR (andL h)) hp)
                    (Either
                      (root H alu sg ex comA (landed H alu sg ex comB nxtA s post ctx inn out m) =
                        root H alu sg ex comA (look H alu sg ex toA s₂))
                      (And (post = root H alu sg ex comB (push (m five) (push (m three) (push (m four) zeros))))
                        (ClashAt H alu sg ex comB s₂ (push (m five) (push (m three) (push (m four) zeros))))))
                    (fun both => inl (andL both)) (fun w => inr (And.intro (eqS (andR (andL h))) w)))))
              (fun w => inr (And.intro (andL (andL h)) w)))))

/-- **The chain's verifier and the tree's do the same**, by programs that read a state, a message and a signature. -/
theorem pareto_a_b : ParetoEquiv wPorts directCode Tms.nil comA viewA Fm.tt treeCode Tms.nil comB viewB Fm.tt toB nxtB witB toA nxtA witA :=
  fun H alu sg ex _ =>
    And.intro (follows_a_b H alu sg ex) (And.intro (follows_b_a H alu sg ex) (And.intro (fun _ _ => rfl) (fun _ _ => rfl)))

theorem pareto_b_a : ParetoEquiv wPorts treeCode Tms.nil comB viewB Fm.tt directCode Tms.nil comA viewA Fm.tt toA nxtA witA toB nxtB witB :=
  fun H alu sg ex _ =>
    And.intro (follows_b_a H alu sg ex) (And.intro (follows_a_b H alu sg ex) (And.intro (fun _ _ => rfl) (fun _ _ => rfl)))

/-! ### The verifier nobody satisfies -/

/-- It is caged: the statement without the way out holds of it. -/
theorem dead_caged (permitted : Lbls) : CagedVerifier wPorts permitted deadCode Tms.nil Z n0 comA viewA Fm.tt Lbls.nil :=
  And.intro (fun _ _ h => exfalso _ h) fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => exfalso _ (eqS h)

end

end Proofs

#assert_std_axioms Proofs.node Proofs.binding_a_b Proofs.binding_b_a
  Proofs.direct_admitted Proofs.tree_admitted Proofs.fold_refines Proofs.admits_of_refines
  Proofs.fold_admitted Proofs.attested_admits Proofs.attested_admitted Proofs.migrate_a_b Proofs.migrate_b_a
  Proofs.migrate_same Proofs.dead_caged Proofs.follows_a_b Proofs.follows_b_a Proofs.pareto_a_b Proofs.pareto_b_a


/-- The public part of a single wallet leg. The guard is an existing steward. The signed
digest is randomized by the private opening of the new root. -/
structure PendingMigration where
  oldRoot : Nat
  newRoot : Nat
  guard : Nat
  ctx : Nat
  inn : Nat → Nat
  out : Nat → Nat
  signedDigest : Nat

namespace PendingMigration

/-- Only the holder has these values. A chain created before blinding has no initial nonce. -/
structure Opening where
  a : Nat
  b : Nat
  a' : Nat
  b' : Nat
  prior : Option Nat
  fresh : Nat

def wrap (blind : Nat → Nat → Nat) (nonce : Option Nat) (r : Nat) : Nat :=
  match nonce with
  | none => r
  | some n => blind n r

def Opening.before (w : Opening) (k : Nat) := push w.a (push w.b (push k zeros))
def Opening.after (w : Opening) (k : Nat) := push k (push w.a' (push w.b' zeros))

/-- The two equations of the hidden wallet circuit use full sums, including bit 64. -/
def Balanced (p : PendingMigration) (w : Opening) : Prop :=
  add w.a (p.inn 0) = add w.a' (p.out 0) ∧ add w.b (p.inn 1) = add w.b' (p.out 1)

/-- A single public statement binds the chain opening, the permutation into tree layout
and the result. Neither the intervening tree root nor its opening is a public input. -/
def Opens (H blind : Nat → Nat → Nat) (ports : Ports) (p : PendingMigration) (w : Opening) : Prop :=
  let pre := H w.a (H w.b (H p.guard 0))
  let mid := H (H w.a w.b) p.guard
  let post := H (H w.a' w.b') p.guard
  p.oldRoot = wrap blind w.prior pre ∧ p.newRoot = blind w.fresh post ∧
    p.signedDigest = dig H ports (H w.fresh p.ctx) mid post p.inn p.out ∧ p.Balanced w

end PendingMigration

end PanZk.ZkLean.AgileVerifier
