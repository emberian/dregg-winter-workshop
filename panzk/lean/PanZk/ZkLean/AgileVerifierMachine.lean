-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.AgileVerifierChain

/-!
# PanZk.ZkLean.AgileVerifierMachine — the verifier machine as a program that runs

`PanZk.ZkLean.AgileVerifier` says what a verifier's program means by recursors, for the kernel. Here the
same meaning is a function that computes (`Tm.eval`, `Fm.check`, `Code.go`), proved to be that meaning
(`go_run`), and the chain's acceptance of a proof that is not interactive (`accepts`): the prover's messages
in order, each challenge the low 128 bits of the hash of everything said before it (`fsChal`), then the
program on the tapes.
`accepts_took` says that this is `Took` at those messages and challenges, so `genealogy_chain_sound` is about
what `accepts` takes, and a bad challenge it names is a value of the hash on a transcript.

A machine with cells of a fixed width runs the same program and refuses when a sum or a product does not
fit: what it accepts, `accepts` accepts.
-/

namespace PanZk.ZkLean.AgileVerifier

set_option autoImplicit false

open PanZk.ZkLean.VkRefinement (add mul)
open PanZk.ZkLean.VaultFloor (Bits num add_eq mul_eq)

/-! ## Tapes that compute -/

def bitsVal : Bits → Nat
  | .nil => 0
  | .b0 r => 2 * bitsVal r
  | .b1 r => 2 * bitsVal r + 1

theorem bitsVal_num : ∀ b : Bits, bitsVal b = num b
  | .nil => rfl
  | .b0 r => by rw [bitsVal, num_b0, bitsVal_num r]; omega
  | .b1 r => by rw [bitsVal, num_b1, bitsVal_num r]; omega

def zerosC : Nat → Nat := fun _ => 0

def pushC (x : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => x
  | j + 1 => f j

def pushTC (x : Nat → Nat) (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0 => x
  | j + 1 => f j

def tapesC (vk hd inn out cs : Nat → Nat) (ms : Nat → Nat → Nat) : Nat → Nat → Nat :=
  pushTC vk (pushTC hd (pushTC inn (pushTC out (pushTC cs ms))))

theorem zerosC_eq : zerosC = zeros := rfl

theorem pushC_eq (x : Nat) (f : Nat → Nat) : pushC x f = push x f := by
  funext i
  cases i <;> rfl

theorem pushTC_eq (x : Nat → Nat) (f : Nat → Nat → Nat) : pushTC x f = pushT x f := by
  funext i
  cases i <;> rfl

theorem tapesC_eq (vk hd inn out cs : Nat → Nat) (ms : Nat → Nat → Nat) :
    tapesC vk hd inn out cs ms = tapes vk hd inn out cs ms := by
  simp only [tapesC, tapes, pushTC_eq]

/-! ## The program, computed -/

section Eval

variable (I : Interp) (tp : Nat → Nat → Nat)

def Tm.eval : Tm → (Nat → Nat) → Nat
  | .lit b, _ => bitsVal b
  | .reg r, st => st r
  | .rd t i, st => tp (t.eval st) (i.eval st)
  | .hash a b, st => I.H (a.eval st) (b.eval st)
  | .add a b, st => a.eval st + b.eval st
  | .mul a b, st => a.eval st * b.eval st
  | .op o a b, st => I.alu (bitsVal o) (a.eval st) (b.eval st)
  | .sig k m r s, st => I.sg (k.eval st) (m.eval st) (r.eval st) (s.eval st)
  | .ext k, _ => I.ex k tp

theorem eval_val (t : Tm) (st : Nat → Nat) : t.eval I tp st = val I.H I.alu I.sg I.ex tp t st := by
  induction t with
  | lit b => exact bitsVal_num b
  | reg r => rfl
  | rd t i iht ihi =>
    show tp (t.eval I tp st) (i.eval I tp st) = tp (val I.H I.alu I.sg I.ex tp t st) (val I.H I.alu I.sg I.ex tp i st)
    rw [iht, ihi]
  | hash a b iha ihb =>
    show I.H (a.eval I tp st) (b.eval I tp st) = I.H (val I.H I.alu I.sg I.ex tp a st) (val I.H I.alu I.sg I.ex tp b st)
    rw [iha, ihb]
  | add a b iha ihb =>
    show a.eval I tp st + b.eval I tp st = add (val I.H I.alu I.sg I.ex tp a st) (val I.H I.alu I.sg I.ex tp b st)
    rw [iha, ihb, add_eq]
  | mul a b iha ihb =>
    show a.eval I tp st * b.eval I tp st = mul (val I.H I.alu I.sg I.ex tp a st) (val I.H I.alu I.sg I.ex tp b st)
    rw [iha, ihb, mul_eq]
  | op o a b iha ihb =>
    show I.alu (bitsVal o) (a.eval I tp st) (b.eval I tp st) =
      I.alu (num o) (val I.H I.alu I.sg I.ex tp a st) (val I.H I.alu I.sg I.ex tp b st)
    rw [iha, ihb, bitsVal_num]
  | sig k m r s ihk ihm ihr ihs =>
    show I.sg (k.eval I tp st) (m.eval I tp st) (r.eval I tp st) (s.eval I tp st) =
      I.sg (val I.H I.alu I.sg I.ex tp k st) (val I.H I.alu I.sg I.ex tp m st) (val I.H I.alu I.sg I.ex tp r st)
        (val I.H I.alu I.sg I.ex tp s st)
    rw [ihk, ihm, ihr, ihs]
  | ext k => rfl

def Fm.check : Fm → (Nat → Nat) → Bool
  | .tt, _ => true
  | .eq a b, st => a.eval I tp st == b.eval I tp st
  | .and f g, st => f.check st && g.check st
  | .or f g, st => f.check st || g.check st

theorem check_sat (f : Fm) (st : Nat → Nat) : f.check I tp st = true ↔ sat I.H I.alu I.sg I.ex tp f st := by
  induction f with
  | tt => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | eq a b =>
    show (a.eval I tp st == b.eval I tp st) = true ↔ val I.H I.alu I.sg I.ex tp a st = val I.H I.alu I.sg I.ex tp b st
    rw [beq_iff_eq, eval_val, eval_val]
  | and f g ihf ihg =>
    show (f.check I tp st && g.check I tp st) = true ↔ And (sat I.H I.alu I.sg I.ex tp f st) (sat I.H I.alu I.sg I.ex tp g st)
    rw [Bool.and_eq_true, ihf, ihg]
  | or f g ihf ihg =>
    show (f.check I tp st || g.check I tp st) = true ↔
      Either (sat I.H I.alu I.sg I.ex tp f st) (sat I.H I.alu I.sg I.ex tp g st)
    rw [Bool.or_eq_true, ihf, ihg, either_iff]

/-- `body`, `k` times: whether every turn passed, and the registers after. -/
def loopGo (body : (Nat → Nat) → Bool × (Nat → Nat)) : Nat → (Nat → Nat) → Bool × (Nat → Nat)
  | 0, st => (true, st)
  | k + 1, st => ((body st).1 && (loopGo body k (body st).2).1, (loopGo body k (body st).2).2)

/-- Whether every assertion passed, and the registers after. -/
def Code.go : Code → (Nat → Nat) → Bool × (Nat → Nat)
  | .set e, st => (true, pushC (e.eval I tp st) st)
  | .assert f, st => (f.check I tp st, st)
  | .seq c d, st => ((c.go st).1 && (d.go (c.go st).2).1, (d.go (c.go st).2).2)
  | .loop n c, st => loopGo c.go (bitsVal n) st

theorem iter_comm (e : (Nat → Nat) → Nat → Nat) : ∀ (k : Nat) (st : Nat → Nat),
    Nat.rec (motive := fun _ => Nat → Nat) (e st) (fun _ acc => e acc) k =
      e (Nat.rec (motive := fun _ => Nat → Nat) st (fun _ acc => e acc) k)
  | 0, _ => rfl
  | k + 1, st => congrArg e (iter_comm e k st)

theorem loop_spec (body : (Nat → Nat) → Bool × (Nat → Nat)) (p : (Nat → Nat) → Prop) (e : (Nat → Nat) → Nat → Nat)
    (hp : ∀ st, (body st).1 = true ↔ p st) (he : ∀ st, (body st).2 = e st) : ∀ (k : Nat) (st : Nat → Nat),
    ((loopGo body k st).1 = true ↔
        Nat.rec (motive := fun _ => (Nat → Nat) → Prop) (fun _ => True) (fun _ r st => And (p st) (r (e st))) k st) ∧
      (loopGo body k st).2 = Nat.rec (motive := fun _ => Nat → Nat) st (fun _ acc => e acc) k
  | 0, _ => ⟨⟨fun _ => trivial, fun _ => rfl⟩, rfl⟩
  | k + 1, st => by
    obtain ⟨h1, h2⟩ := loop_spec body p e hp he k (body st).2
    refine ⟨?_, ?_⟩
    · show ((body st).1 && (loopGo body k (body st).2).1) = true ↔
        And (p st) (Nat.rec (motive := fun _ => (Nat → Nat) → Prop) (fun _ => True)
          (fun _ r st => And (p st) (r (e st))) k (e st))
      rw [Bool.and_eq_true, hp, h1, he]
    · show (loopGo body k (body st).2).2 = e (Nat.rec (motive := fun _ => Nat → Nat) st (fun _ acc => e acc) k)
      rw [h2, he, iter_comm]

/-- **The computed program is the program**: it passes exactly when `run` holds, and leaves the registers of
`exec`. -/
theorem go_run (c : Code) : ∀ st : Nat → Nat,
    ((c.go I tp st).1 = true ↔ run I.H I.alu I.sg I.ex tp c st) ∧ (c.go I tp st).2 = exec I.H I.alu I.sg I.ex tp c st := by
  induction c with
  | set e =>
    intro st
    refine ⟨⟨fun _ => trivial, fun _ => rfl⟩, ?_⟩
    show pushC (e.eval I tp st) st = push (val I.H I.alu I.sg I.ex tp e st) st
    rw [pushC_eq, eval_val]
  | assert f => exact fun st => ⟨check_sat I tp f st, rfl⟩
  | seq c d ihc ihd =>
    intro st
    refine ⟨?_, ?_⟩
    · show ((c.go I tp st).1 && (d.go I tp (c.go I tp st).2).1) = true ↔
        And (run I.H I.alu I.sg I.ex tp c st) (run I.H I.alu I.sg I.ex tp d (exec I.H I.alu I.sg I.ex tp c st))
      rw [Bool.and_eq_true, (ihc st).1, (ihc st).2, (ihd _).1]
    · show (d.go I tp (c.go I tp st).2).2 = exec I.H I.alu I.sg I.ex tp d (exec I.H I.alu I.sg I.ex tp c st)
      rw [(ihc st).2, (ihd _).2]
  | loop n c ih =>
    intro st
    have h := loop_spec (c.go I tp) (run I.H I.alu I.sg I.ex tp c) (exec I.H I.alu I.sg I.ex tp c) (fun st => (ih st).1)
      (fun st => (ih st).2) (bitsVal n) st
    show ((loopGo (c.go I tp) (bitsVal n) st).1 = true ↔
        Nat.rec (motive := fun _ => (Nat → Nat) → Prop) (fun _ => True)
          (fun _ r st => And (run I.H I.alu I.sg I.ex tp c st) (r (exec I.H I.alu I.sg I.ex tp c st))) (num n) st) ∧
      (loopGo (c.go I tp) (bitsVal n) st).2 =
        Nat.rec (motive := fun _ => Nat → Nat) st (fun _ acc => exec I.H I.alu I.sg I.ex tp c acc) (num n)
    rw [← bitsVal_num n]
    exact h

end Eval

/-! ## A proof that is not interactive -/

def tapeOf (l : List Nat) : Nat → Nat := fun i => l.getD i 0

/-- The transcript after a message: its length, then its words. -/
def absorb (I : Interp) (t : Nat) (m : List Nat) : Nat := m.foldl I.H (I.H t m.length)

/-- The transcript after message `k`: the seed and the messages up to the `k`th, hashed. -/
def fsState (I : Interp) (seed : Nat) (proof : List (List Nat)) : Nat → Nat
  | 0 => absorb I seed (proof.getD 0 [])
  | k + 1 => absorb I (fsState I seed proof k) (proof.getD (k + 1) [])

/-- Challenge `k` is the low 128 bits of the transcript after message `k`. The transcript goes on whole. A
program may multiply a word of 64 bits by a challenge twice over and stay within a cell of 256 bits. -/
def fsChal (I : Interp) (seed : Nat) (proof : List (List Nat)) (k : Nat) : Nat := fsState I seed proof k % 2 ^ 128

theorem fsChal_lt (I : Interp) (seed : Nat) (proof : List (List Nat)) (k : Nat) : fsChal I seed proof k < 2 ^ 128 :=
  Nat.mod_lt _ (Nat.two_pow_pos 128)

def playedC : Nat → (Nat → Nat → Nat) → (Nat → Nat) → (Nat → Nat → Nat) → (Nat → Nat) → (Nat → Nat → Nat) × (Nat → Nat)
  | 0, ms, cs, _, _ => (ms, cs)
  | n + 1, ms, cs, msgs, chals =>
    playedC n (pushTC (msgs 0) ms) (pushC (chals 0) cs) (fun k => msgs (k + 1)) (fun k => chals (k + 1))

theorem playedC_eq : ∀ (n : Nat) (ms : Nat → Nat → Nat) (cs : Nat → Nat) (msgs : Nat → Nat → Nat) (chals : Nat → Nat),
    playedC n ms cs msgs chals = played n ms cs msgs chals
  | 0, _, _, _, _ => rfl
  | n + 1, ms, cs, msgs, chals => by
    rw [playedC, played, pushTC_eq, pushC_eq]
    exact playedC_eq n _ _ _ _

/-- **What the chain runs on a proof**: the messages of `proof` in order, the challenges from the hash, the
program on the tapes. `vk` is the key's tape and `seed` whatever the chain binds the statement with. -/
def accepts (I : Interp) (code : Code) (vk : Nat → Nat) (rounds : Nat) (hd inn out : Nat → Nat) (seed : Nat)
    (proof : List (List Nat)) : Bool :=
  let msgs : Nat → Nat → Nat := fun k => tapeOf (proof.getD k [])
  let chals : Nat → Nat := fsChal I seed proof
  let p := playedC rounds (fun _ => zerosC) zerosC msgs chals
  (code.go I (tapesC vk hd inn out p.2 (pushTC (msgs rounds) p.1)) zerosC).1

/-- **What the chain runs is the rule the chain theorem is about.** -/
theorem accepts_took (I : Interp) (code : Code) (vk : Tms) (rounds : Nat) (hd inn out : Nat → Nat) (seed : Nat)
    (proof : List (List Nat)) :
    accepts I code (vkOf I vk) rounds hd inn out seed proof = true ↔
      Took I code vk rounds hd inn out (fun k => tapeOf (proof.getD k [])) (fsChal I seed proof) := by
  show (code.go I (tapesC (vkOf I vk) hd inn out _ (pushTC _ _)) zerosC).1 = true ↔ _
  rw [(go_run I _ code _).1, tapesC_eq, pushTC_eq, playedC_eq]
  exact Iff.rfl

/-- **A step the chain accepts of an admitted verifier is within the identity, or names what broke.** From a
state the root opens to: the new root opens to a state within the floor of the ports, with the invariant;
or the old commitment has a second preimage; or one of the challenges, each the hash of the transcript before
it, is among the at most `bound` bad ones of its round (`bad_few`), which an oracle gives with the odds
`lucky_count` counts. -/
theorem accepts_sound (I : Interp) (hl : Lawful I.alu) {id : Identity} {im : Impl} (adm : Admits id im)
    (lbl : Holds I.H I.alu I.sg I.ex (vkOf I im.vk) im.labels) (s : Nat → Nat) (hi : holds I.H I.alu I.sg I.ex im.inv s)
    (post ctx : Nat) (inn out : Nat → Nat) (seed : Nat) (proof : List (List Nat))
    (h : accepts I im.code (vkOf I im.vk) im.rounds (head (root I.H I.alu I.sg I.ex im.com s) post ctx) inn out seed proof =
      true) :
    stepGoal I id im s post ctx inn out ∨
      Lucky (accOf I im.code im.vk (head (root I.H I.alu I.sg I.ex im.com s) post ctx) inn out) (num im.bound)
        (stepGoal I id im s post ctx inn out) im.rounds noMsgs zeros (fun k => tapeOf (proof.getD k []))
        (fsChal I seed proof) := by
  obtain ⟨cage, _⟩ := adm.2 I.H I.alu I.sg I.ex hl lbl
  exact sound_located _ _ _ _ _ _ _ _ (cage s post ctx inn out hi) ((accepts_took I _ _ _ _ _ _ _ _).1 h)

#assert_std_axioms bitsVal_num eval_val check_sat go_run fsChal_lt accepts_took accepts_sound

end PanZk.ZkLean.AgileVerifier
