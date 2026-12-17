import SolanaLift.Compile.Bushel
import PanZk.Bushel.ClassKit
import PanZk.Bushel.Authmesh

/-!
# Principals on Solana: which key a principal's word names

Every class of the cell kit decides on the context words of a call: `caller` is the principal
whose key signed it (`PanZk.Bushel.Authmesh`: a principal's name is a 64-bit word). On Solana
the program of a cell is the receiver of those words (`SolanaLift.Compile.Bushel.cellPre`), so
it needs to know which key a word names. This module is that: a registry that issues each word
once, to one key.

The registry has one root account, at an address its program is compiled with, holding a
counter. A principal account is an account of the registry's program whose data is a key and a
word. `register`, the registry's one operation: on a principal account of zeros, signed by a
key, the counter goes up by one, and the account takes the signer's key and the counter's new
value as its word. An account that holds a word is never written again. So words are issued in
order from `1`, each to one account, and the key beside a word is the key that signed for it
(`World.register_ok`, `World.registered_fixed`). The word `0` names nobody: an account of zeros
is not registered, and the classes read `0` as "no principal".

A cell's program accepts a call whose `caller` is the word of a principal account the registry
owns and whose key signed the call. `self_context`: with `actor`, `floor` and `ceil` as that
program requires them, the context words are those of `AuthCtx.self`, the principal calling on
the grant it holds on itself.

`regProg` is `register` as a `BushelProg` (`regProg_run`), and `regProgram root` its Solana
program: account `0` signs, account `1` is the root, account `2` the principal account.

What is outside these statements: that only the registry's program writes its accounts is the
runtime's rule for owned accounts; that the root account exists once, at the address the
program names, is the deployment.
-/

namespace SolanaLift.Compile.Principal

open PanZk.Bushel PanZk.Bushel.Kit
open SolanaLift.Compile.Bushel
open Trjitt.Lcnf Trjitt.Sbpf

set_option autoImplicit false

/-! ## The operation -/

/-- The words `register` reads and writes: the root's counter, and the key and word of the
    principal account. -/
structure Reg where
  next : W
  key : D4
  id : W

def Reg.cells (s : Reg) : List W := [s.next, s.key.a, s.key.b, s.key.c, s.key.d, s.id]

/-- A key as four words. -/
def keyWords (k : D4) : List W := [k.a, k.b, k.c, k.d]

/-- The principal account is zeros and the counter is not at its last value. -/
def regOk (s : Reg) : Bool :=
  s.key.a == 0 && s.key.b == 0 && s.key.c == 0 && s.key.d == 0 && s.id == 0 && s.next != maxW

/-- **Register a principal**: the account takes the signer's key and the next word. -/
def register (k : D4) (s : Reg) : Option Reg :=
  if regOk s then some ⟨s.next + 1, k, s.next + 1⟩ else none

/-! ## The program -/

/-- Four argument words (the signer's key), six cells (`Reg.cells`). -/
def regSg : ProgSig := ⟨4, 6, 8192#64⟩

def regGuard : G :=
  G.all [G.eq (.var 5) (.lit 0), G.eq (.var 6) (.lit 0), G.eq (.var 7) (.lit 0),
    G.eq (.var 8) (.lit 0), G.eq (.var 9) (.lit 0), G.ne (.var 4) (.const maxW)]

def regBody : BBody :=
  sets [(4, .add (.var 4) (.lit 1)), (9, .var 4), (5, .var 0), (6, .var 1), (7, .var 2),
    (8, .var 3)]

def regProg : BushelProg := .ite regGuard.exp (.block regBody .accept) .reject

theorem regProg_ok : regProg.ok regSg = true := by decide

/-- **The program computes `register`**, for every key and every six words. -/
theorem regProg_run (k : D4) (s : Reg) :
    (regProg.run regSg (opEnv (keyWords k) s.cells)).1 = (register k s).map Reg.cells := by
  show (if regGuard.exp.eval (opEnv (keyWords k) s.cells) = 0
      then BushelProg.reject.run regSg (opEnv (keyWords k) s.cells)
      else (BushelProg.block regBody .accept).run regSg (opEnv (keyWords k) s.cells)).1 = _
  rw [G.eval_exp]
  have hv : regGuard.val (opEnv (keyWords k) s.cells) = regOk s := by kernel_rfl
  rw [hv]
  unfold register
  cases regOk s with
  | false => rfl
  | true =>
    have o : ¬ PanZk.Pancake.boolWord true = 0 := by decide
    rw [ite_eq_right o]
    kernel_rfl

/-! ## Words are issued once -/

/-- The registry's accounts: the root's counter, and the key and word of every account `A` of
    its program (zeros for one never registered). -/
structure World (A : Type) where
  next : W
  acct : A → D4 × W

variable {A : Type} [DecidableEq A]

/-- The words `register` sees for account `a`. -/
def World.reg (w : World A) (a : A) : Reg := ⟨w.next, (w.acct a).1, (w.acct a).2⟩

/-- `register` on account `a`, signed by `k`. -/
def World.register (w : World A) (a : A) (k : D4) : Option (World A) :=
  (Principal.register k (w.reg a)).map fun s =>
    ⟨s.next, fun b => if b = a then (s.key, s.id) else w.acct b⟩

/-- Every word an account holds is at most the counter, and a word other than `0` is held by
    one account. -/
structure World.Ok (w : World A) : Prop where
  le : ∀ a, (w.acct a).2.toNat ≤ w.next.toNat
  inj : ∀ a b, (w.acct a).2 ≠ 0 → (w.acct a).2 = (w.acct b).2 → a = b

omit [DecidableEq A] in
/-- The world before any registration. -/
theorem World.ok_zero : (⟨0, fun _ => (D4.zero, 0)⟩ : World A).Ok :=
  ⟨fun _ => Nat.le_refl _, fun _ _ h => absurd rfl h⟩

theorem next_succ {n : W} (h : (n != maxW) = true) :
    (n + 1).toNat = n.toNat + 1 ∧ n + 1 ≠ 0 := by
  have hne : n ≠ maxW := by simpa using h
  have hlt : n.toNat < 2 ^ 64 - 1 := by
    have := n.isLt
    have : n.toNat ≠ 2 ^ 64 - 1 := fun e => hne (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    omega
  have e : (n + 1).toNat = n.toNat + 1 := by
    rw [BitVec.toNat_add]
    show (n.toNat + 1) % 2 ^ 64 = _
    omega
  exact ⟨e, fun z => by rw [z] at e; simp at e⟩

/-- **A registration issues a new word to one account.** The account takes the signer's key
    and the word after the counter, which is not `0`; no other account changes; and words are
    still held once. -/
theorem World.register_ok {w w' : World A} {a : A} {k : D4} (h : w.Ok)
    (hr : w.register a k = some w') :
    w'.Ok ∧ w'.acct a = (k, w.next + 1) ∧ w.next + 1 ≠ 0 ∧ ∀ b, b ≠ a → w'.acct b = w.acct b := by
  unfold World.register Principal.register at hr
  cases hok : regOk (w.reg a) with
  | false => rw [hok] at hr; cases hr
  | true =>
    rw [hok] at hr
    simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hr
    subst hr
    have hn : ((w.reg a).next != maxW) = true := by
      unfold regOk at hok
      simp only [Bool.and_eq_true] at hok
      exact hok.2
    obtain ⟨hs, hnz⟩ := next_succ hn
    change (w.next + 1).toNat = w.next.toNat + 1 at hs
    refine ⟨⟨fun b => ?_, fun x y hx hxy => ?_⟩, by simp [World.reg], hnz, fun b hb => by simp [hb]⟩
    · by_cases hb : b = a
      · simp only [hb, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hb, ↓reduceIte]
        have := h.le b
        change _ ≤ (w.next + 1).toNat
        omega
    · by_cases hxa : x = a <;> by_cases hya : y = a
      · rw [hxa, hya]
      · simp only [hxa, hya, ↓reduceIte] at hxy
        have := h.le y
        rw [← hxy] at this
        change (w.next + 1).toNat ≤ _ at this
        omega
      · simp only [hxa, hya, ↓reduceIte] at hxy
        have := h.le x
        rw [hxy] at this
        change (w.next + 1).toNat ≤ _ at this
        omega
      · simp only [hxa, hya, ↓reduceIte] at hx hxy
        exact h.inj x y hx hxy

/-- **An account that holds a word is never registered again.** -/
theorem World.registered_fixed (w : World A) (a : A) (k : D4) (h : (w.acct a).2 ≠ 0) :
    w.register a k = none := by
  unfold World.register Principal.register
  have : regOk (w.reg a) = false := by
    unfold regOk
    have : ((w.reg a).id == 0) = false := by simpa [World.reg] using h
    rw [this]
    simp
  rw [this]
  rfl

/-! ## The context of a registered principal's own call -/

/-- **The context words a cell's program requires are those of a principal calling on its own
    authority**: `caller` and `actor` the principal, the slice from `0` to the last word, and
    the era the context was verified at. -/
theorem self_context (p : PrincipalId) (t : Target) (era : BitVec 64) (bit : Nat) :
    (AuthCtx.self p t era).caller = p ∧ (AuthCtx.self p t era).actsFor bit = p ∧
      (AuthCtx.self p t era).grant.offset = 0 ∧ (AuthCtx.self p t era).sliceEnd = maxW ∧
      (AuthCtx.self p t era).verifiedEra = era := by
  refine ⟨rfl, ?_, rfl, ?_, rfl⟩
  · unfold AuthCtx.actsFor AuthCtx.actsForOn
    split <;> rfl
  · show (0#64 + 18446744073709551615#64 : BitVec 64) = maxW
    decide

/-! ## The registry's Solana program -/

/-- Byte offset of the root account's record; its data is the counter's 8 bytes. -/
def rootRecOff : Nat := 10344
/-- Byte offset of the principal account's record; its data is 40 bytes. -/
def acctRecOff : Nat := rootRecOff + 88 + 8 + 10240 + 8
/-- Byte offset of the instruction data's length, which is `0`. -/
def regIxLenOff : Nat := acctRecOff + 88 + 40 + 10240 + 8

/-- Arguments: the signer's key. Cells: the root's counter, then the principal account's five
    words. -/
def regLayout : Layout :=
  ⟨0, fun i => signerKeyOff + 8 * i,
    fun j => if j = 0 then rootRecOff + 88 else acctRecOff + 88 + 8 * (j - 1), 0x200000000⟩

/-- The checks of the registry's program, each with its own code. `2`: three accounts. `3`:
    account `0` signed. `4`: it has no data. `5`: account `1` is not a duplicate. `6`: it is
    the root. `7`: it has 8 bytes of data. `8`, `9`: account `2` is not a duplicate and has 40
    bytes of data. `10`: there is no instruction data. -/
def regPre (root : Addr) : List Pre :=
  [.chk (.is .b8 0 3 2), .chk (.is .b1 9 1 3), .chk (.is .b8 88 0 4),
   .chk (.is .b1 rootRecOff 0xff 5)] ++
  isAddr (rootRecOff + 8) root 6 ++
  [.chk (.is .b8 (rootRecOff + 80) 8 7), .chk (.is .b1 acctRecOff 0xff 8),
   .chk (.is .b8 (acctRecOff + 80) 40 9), .chk (.is .b8 regIxLenOff 0 10)]

/-- **The registry's Solana program**, for the root account at `root`. It rejects (code `1`)
    a principal account that is not zeros, and a counter at its last value. -/
def regProgram (root : Addr) : LcnfFun := cellFun regSg regLayout (regPre root) [] 6 regProg

end SolanaLift.Compile.Principal
