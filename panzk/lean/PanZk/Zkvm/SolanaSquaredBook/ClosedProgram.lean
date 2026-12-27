-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Closed

/-!
# The lane of a key that is a program

A program of the verifier machine (`AgileVerifier.Code`) is compiled into a lane of the closed step book (`compileCode`): a word of the machine is four wires, a
register is the wires that a `set` left, a loop is its body as many times, and a tape is read from the heap, where the claims' tape says its table is (`tpOf`).
So the lane does what the machine does on those tapes (`ClosedProgramSound.compileCode_bwp`), and nothing of the program is looked up while it runs.

A formula's lane value says that the formula holds, and not that it does not: of an `or` the hints name the side that is checked, and the other is not run. A
signature is checked where the hints say it is, and the run stops unless it is one. A product, a shift by a word, a carry-less product, a number of more than
256 bits and a sum that leaves them stop the run: the machine goes on in those, so the lane takes no step that the machine does not, and fewer.

The lane of a leg (`progProg`) makes the leg's claim as the step's own region made it, opens the key to the program's number, the asset of its second port and
the words of its tape, requires the tapes of the statement to be the leg's, and runs the program.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.ZkLean.AgileVerifier (Tm Fm Code bitsVal)
open PanZk.ZkLean.VaultFloor (Bits)

set_option autoImplicit false

/-! ## Tapes in the heap -/

/-- **The tapes a program's lane reads**: the table at `tb` has, of each of six tapes, where it is and how many words it has, and a word is a digest there. A word
past the end of its tape, and a tape past the sixth, is zero. -/
def tpOf (mem : Heap) (tb : Word) : Nat → Nat → Nat := fun t i =>
  if t < 6 then
    if i < (mem (tb + BitVec.ofNat 64 t)).2.toNat then
      (recAt mem ((mem (tb + BitVec.ofNat 64 t)).1 + (BitVec.ofNat 64 i <<< 1))).nat
    else 0
  else 0

/-- What a program's lane is given: where the table of its tapes is and where its hints are, and two constants. -/
structure PEnv where
  tb : W .u64
  hp : W .u64
  zero : W .u64
  one : W .u64

def PEnv.z (e : PEnv) : DW := ⟨e.zero, e.zero, e.zero, e.zero⟩

/-- A word of 64 bits as a word of the machine. -/
def PEnv.word (e : PEnv) (w : W .u64) : DW := ⟨w, e.zero, e.zero, e.zero⟩

/-! ## Fragments -/

/-- Stop the run. -/
def trapM : SemM Unit := do
  let f ← falseW
  requireW f

/-- Hint `k`: a cell. -/
def hintM (e : PEnv) (k : Nat) : SemM (W .u64 × W .u64) := do
  let p ← addKW e.hp (BitVec.ofNat 64 k)
  consReadW p.toConsPtr

/-- A number that is written in the program, which has to be a word of the machine. -/
def litM (b : Bits) : SemM DW := do
  let a ← constW (BitVec.ofNat 64 (bitsVal b))
  let b' ← constW (BitVec.ofNat 64 (bitsVal b / 2 ^ 64))
  let c ← constW (BitVec.ofNat 64 (bitsVal b / 2 ^ 128))
  let d ← constW (BitVec.ofNat 64 (bitsVal b / 2 ^ 192))
  if bitsVal b < 2 ^ 256 then pure ⟨a, b', c, d⟩
  else do
    trapM
    pure ⟨a, b', c, d⟩

/-- A word and a carry added to a word: the sum, and whether it left the word. -/
def limbM (x y k zero one : W .u64) : SemM (W .u64 × W .u64) := do
  let s ← x +w y
  let c ← s <w x
  let t ← s +w k
  let c' ← t <w s
  let o ← c ||w c'
  let k' ← muxW o one zero
  pure (t, k')

/-- The sum of two numbers, which has to be a word of the machine. -/
def add256M (e : PEnv) (x y : DW) : SemM DW := do
  let (a, k₀) ← limbM x.a y.a e.zero e.zero e.one
  let (b, k₁) ← limbM x.b y.b k₀ e.zero e.one
  let (c, k₂) ← limbM x.c y.c k₁ e.zero e.one
  let (d, k₃) ← limbM x.d y.d k₂ e.zero e.one
  requireEqW k₃ e.zero
  pure ⟨a, b, c, d⟩

/-- Whether two words of the machine are one. -/
def eqD (x y : DW) : SemM (W .mask) := do
  let a ← xorW x.a y.a
  let b ← xorW x.b y.b
  let c ← xorW x.c y.c
  let d ← xorW x.d y.d
  let e ← a ||w b
  let f ← c ||w d
  let o ← e ||w f
  isZeroW o

/-- Whether a word of the machine is below the word `n`. -/
def belowM (x : DW) (n : W .u64) : SemM (W .mask) := do
  let e ← x.b ||w x.c
  let f ← e ||w x.d
  let h ← isZeroW f
  let l ← x.a <w n
  h &&w l

/-- Word `i` of tape `t` (`tpOf`). -/
def rdM (e : PEnv) (t i : DW) : SemM DW := do
  let six ← constW 6#64
  let okT ← belowM t six
  let ts ← muxW okT t.a e.zero
  let ta ← e.tb +w ts
  let (base, len) ← consReadW ta.toConsPtr
  let okI ← belowM i len
  let is ← muxW okI i.a e.zero
  let off ← shlW is 1
  let addr ← base +w off
  let v ← readD addr
  let ok ← okT &&w okI
  muxD ok v e.z

/-- Operation `o` of the 64-bit unit, on the low words (`alu64`). The two words of a product, the shifts by a word and the carry-less products stop the run. -/
def aluM (e : PEnv) (o : Nat) (x y : DW) : SemM DW := do
  if o = 0 then
    let r ← x.a +w y.a
    pure (e.word r)
  else if o = 1 then
    let r ← x.a -w y.a
    pure (e.word r)
  else if o = 4 then
    let m ← x.a <w y.a
    let r ← muxW m e.one e.zero
    pure (e.word r)
  else if o = 5 then
    let r ← xorW x.a y.a
    pure (e.word r)
  else if o = 6 then
    let r ← andW x.a y.a
    pure (e.word r)
  else if o = 7 then
    let r ← orW x.a y.a
    pure (e.word r)
  else if 12 < o then pure e.z
  else do
    trapM
    pure e.z

/-- The one-time key for the nonce that is the low word of `r`, of the tree `key`, signs `m`: any of its generation, for how a program changes its keys is its own affair. The signature is where hint `k` says, with the salt of hint `k + 1`. One:
the run stops unless it is a signature. -/
def sigM (e : PEnv) (k : Nat) (key m r : DW) : SemM DW := do
  let (sig, ksib) ← hintM e k
  let (salt, _) ← hintM e (k + 1)
  signedM m key r.a salt sig ksib e.zero (2 ^ keyDepth)
  pure (e.word e.one)

/-! ## The program -/

/-- The hints a term, a formula and a program take: two a signature, one an `or`. -/
def tmHints : Tm → Nat
  | .lit _ => 0
  | .reg _ => 0
  | .rd t i => tmHints t + tmHints i
  | .hash a b => tmHints a + tmHints b
  | .add a b => tmHints a + tmHints b
  | .mul a b => tmHints a + tmHints b
  | .op _ a b => tmHints a + tmHints b
  | .sig k m r s => tmHints k + tmHints m + tmHints r + tmHints s + 2
  | .ext _ => 0

def fmHints : Fm → Nat
  | .tt => 0
  | .eq a b => tmHints a + tmHints b
  | .and f g => fmHints f + fmHints g
  | .or f g => fmHints f + fmHints g + 1

def codeHints : Code → Nat
  | .set t => tmHints t
  | .assert f => fmHints f
  | .seq c d => codeHints c + codeHints d
  | .loop n c => bitsVal n * codeHints c

/-- **A term**, at the registers `regs`, the most recent first; its hints are from `k` on. -/
def compileTm (e : PEnv) (regs : List DW) : Tm → Nat → SemM DW
  | .lit b, _ => litM b
  | .reg r, _ => pure (regs.getD r e.z)
  | .rd t i, k => do
    let x ← compileTm e regs t k
    let y ← compileTm e regs i (k + tmHints t)
    rdM e x y
  | .hash a b, k => do
    let x ← compileTm e regs a k
    let y ← compileTm e regs b (k + tmHints a)
    hashD x y
  | .add a b, k => do
    let x ← compileTm e regs a k
    let y ← compileTm e regs b (k + tmHints a)
    add256M e x y
  | .mul a b, k => do
    let _ ← compileTm e regs a k
    let _ ← compileTm e regs b (k + tmHints a)
    trapM
    pure e.z
  | .op o a b, k => do
    let x ← compileTm e regs a k
    let y ← compileTm e regs b (k + tmHints a)
    aluM e (bitsVal o) x y
  | .sig key m r s, k => do
    let x ← compileTm e regs key k
    let y ← compileTm e regs m (k + tmHints key)
    let z ← compileTm e regs r (k + tmHints key + tmHints m)
    let _ ← compileTm e regs s (k + tmHints key + tmHints m + tmHints r)
    sigM e (k + tmHints key + tmHints m + tmHints r + tmHints s) x y z
  | .ext _, _ => pure e.z

/-- **A formula**: a mask that, set, says the formula holds. Of an `or`, the hint after those of its sides says which side is run. -/
def compileFm (e : PEnv) (regs : List DW) : Fm → Nat → SemM (W .mask)
  | .tt, _ => trueW
  | .eq a b, k => do
    let x ← compileTm e regs a k
    let y ← compileTm e regs b (k + tmHints a)
    eqD x y
  | .and f g, k => do
    let x ← compileFm e regs f k
    let y ← compileFm e regs g (k + fmHints f)
    x &&w y
  | .or f g, k => do
    let (c, _) ← hintM e (k + fmHints f + fmHints g)
    let l ← bit0W c
    let x ← withGuard l (compileFm e regs f k)
    let r ← ~w l
    let y ← withGuard r (compileFm e regs g (k + fmHints f))
    muxW l x y

/-- A body `n` times, each turn with `h` hints of its own. -/
def loopM (body : List DW → Nat → SemM (List DW)) (h : Nat) : Nat → List DW → Nat → SemM (List DW)
  | 0, regs, _ => pure regs
  | n + 1, regs, k => do
    let r ← body regs k
    loopM body h n r (k + h)

/-- **A program**: the registers after it. An assertion that does not hold stops the run. -/
def compileCode (e : PEnv) : Code → List DW → Nat → SemM (List DW)
  | .set t, regs, k => do
    let v ← compileTm e regs t k
    pure (v :: regs)
  | .assert f, regs, k => do
    let b ← compileFm e regs f k
    requireW b
    pure regs
  | .seq c d, regs, k => do
    let r ← compileCode e c regs k
    compileCode e d r (k + codeHints c)
  | .loop n c, regs, k => loopM (fun r j => compileCode e c r j) (codeHints c) (bitsVal n) regs k

/-! ## The lane of a leg -/

/-- What comes in at a port by a signed amount, and what goes out (`flowIn`, `flowOut`). -/
def flowsM (d zero : W .u64) : SemM (W .u64 × W .u64) := do
  let s ← shrW d 63
  let neg ← bit0W s
  let inn ← muxW neg zero d
  let m ← zero -w d
  let out ← muxW neg m zero
  pure (inn, out)

/-- The `n` digests from the cell `p` on. -/
def digestsM (p : W .u64) : Nat → SemM (List DW)
  | 0 => pure []
  | n + 1 => do
    let x ← readD p
    let q ← addKW p 2#64
    let r ← digestsM q n
    pure (x :: r)

/-- Tape `t` of the table at `tb`, which has to have `len` words: where it is. -/
def tapeM (tb : W .u64) (t len : Nat) : SemM (W .u64) := do
  let p ← addKW tb (BitVec.ofNat 64 t)
  let (base, l) ← consReadW p.toConsPtr
  let n ← constW (BitVec.ofNat 64 len)
  requireEqW l n
  pure base

/-- A tape of two words, which have to be the words `x` and `y`. -/
def pairM (tb : W .u64) (t : Nat) (x y : DW) : SemM Unit := do
  let b ← tapeM tb t 2
  let u ← readD b
  sameD u x
  let q ← addKW b 2#64
  let v ← readD q
  sameD v y

/-- `32 + i`: a leg under the key that is program `i`. At `p`: the transaction, the account, the commitment after, `(lamports, asset)`, `(amount, the asset of the
key's second port)`, the commitment before, the key, `(count, slot)`, `(the table of the tapes, the hints)`. Tape `0` is the key's, `1` the commitment before, the
commitment after and the leg's digest, `2` and `3` what comes in and goes out at the two ports, `4` is empty, and `5` is the message. -/
def progProg (i : Nat) (pr : Prog) : SemM (W .u64) := do
  let p ← arg0W
  let acc : DW := dwAt 2
  let target : DW := dwAt 6
  let here : W .u64 × W .u64 × W .u64 := (⟨10⟩, ⟨11⟩, ⟨12⟩)
  let inst : DW := dwAt 13
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let tx ← readD p
  let p₁ ← addKW p 2#64
  let key ← readD p₁
  let p₂ ← addKW p 4#64
  let com ← readD p₂
  let p₃ ← addKW p 6#64
  let (d0, a) ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 7#64
  let (d1, asset) ← consReadW p₄.toConsPtr
  let p₅ ← addKW p 8#64
  let before ← readD p₅
  let p₆ ← addKW p 10#64
  let vk ← readD p₆
  let p₇ ← addKW p 12#64
  let (nonce, slot) ← consReadW p₇.toConsPtr
  let p₈ ← addKW p 13#64
  let (tb, hp) ← consReadW p₈.toConsPtr
  let y ← chainM z [tx, key, com, ⟨d0, a, d1, zero⟩, before, vk, inst, ⟨one, nonce, slot, zero⟩]
  let acc' ← hashD acc y
  -- The second port is of the key's asset.
  let none_ ← isZeroW d1
  let same ← a === asset
  let ok ← none_ ||w same
  requireW ok
  -- The key: the program's number, the asset and the words of its tape.
  let b₀ ← tapeM tb 0 pr.keyWords
  let ws ← digestsM b₀ pr.keyWords
  let c16 ← constW 16#64
  let ci ← constW (BitVec.ofNat 64 i)
  let c17 ← constW 17#64
  let k ← chainM ⟨c16, asset, ci, zero⟩ (ws ++ List.replicate keyDepth ⟨c17, zero, zero, zero⟩)
  sameD k vk
  -- The statement.
  let b₁ ← tapeM tb 1 3
  let h₀ ← readD b₁
  sameD h₀ before
  let q₁ ← addKW b₁ 2#64
  let h₁ ← readD q₁
  sameD h₁ com
  let q₂ ← addKW b₁ 4#64
  let h₂ ← readD q₂
  sameD h₂ y
  let (i0, o0) ← flowsM d0 zero
  let (i1, o1) ← flowsM d1 zero
  pairM tb 2 ⟨i0, zero, zero, zero⟩ ⟨i1, zero, zero, zero⟩
  pairM tb 3 ⟨o0, zero, zero, zero⟩ ⟨o1, zero, zero, zero⟩
  let _ ← tapeM tb 4 0
  -- The program.
  let _ ← compileCode ⟨tb, hp, zero, one⟩ pr.code [] 0
  let q ← addKW p 14#64
  nextM q acc' target here inst

/-! ## The book -/

def progSrc (i : Nat) (pr : Prog) : SemSrc := SemM.regionC (rProg + i) s!"ssq_program_{i}" 1 15 (progProg i pr)

/-- A lane a program, in the order of `programs`. -/
def progSrcs : List SemSrc := programs.zipIdx.map fun x => progSrc x.2 x.1

/-- The step book's regions but its entry. -/
def stepSrcs : List SemSrc := [climbSrc, sigSrc, haltSrc, tickSrc, depositSrc, beginSrc, writeSrc, legSrc, exitSrc, finishSrc, upgradeSrc,
    creditSrc, arriveSrc, createSrc, registerSrc, callSrc, bounceSrc, tokensSrc, bringSrc, sendSrc, drawSrc, treeSrc, nestSrc, loneSrc]

/-- **The closed step book.** -/
def closedStepBook : SemBook where
  name := "solana_squared_closed_step_v3"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := closeSrc :: (stepSrcs ++ [openSrc, endSrc, sentSrc, paidSrc, consentSrc, floorSrc, legClaimSrc, agreedSrc, memberSrc] ++ progSrcs)

end PanZk.Zkvm.SolanaSquared.Book
