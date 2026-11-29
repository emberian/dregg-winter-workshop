import PanZk.Zkvm.Events

/-! # The first slice: a message parser with a SHA-256 call

The program of `crates/panzk-zkvm`, as steps. Variables: `0` the base address, `1..4` the
public digest, `5` the result, `6, 7` the loaded magic and length, `8..11` the loaded digest,
`12..25` request variables and `26..31` response variables.

    x6 := Load base                      -- magic
    x7 := Load (base + 8)                -- length
    call sha256 [base+16 .. base+40] -> [base+48 .. base+72]
    x8..x11 := Load (base + 48 ..)       -- the digest the call wrote
    x5 := (x6 ^ MAGIC) | (x7 ^ 32) | (x8 ^ x1) | (x9 ^ x2) | (x10 ^ x3) | (x11 ^ x4)

`sliceExt` is what the compiler compiles, and `panzk-zkvm-emit` prints it as the crepLang
program of `crates/panzk-zkvm/sha-msg.sexp`. -/

namespace PanZk.Zkvm

open PanZk.Pancake PanZk.Compile

set_option autoImplicit false

/-- `"panzkv01"` as a little-endian word. -/
def magic : Word := 0x3130766b7a6e6170

/-- `base + k`, with `base` in variable `0`. -/
def at_ (k : Nat) : FExp := if k = 0 then .var 0 else .op .Add (.var 0) (.const (BitVec.ofNat 64 k))

def assignAddrs (first : Nat) (offset : Nat) : Nat → List FStmt
  | 0 => []
  | n + 1 => assignAddrs first offset n ++ [.assign (first + n) (at_ (offset + 8 * n))]

def mismatch : FExp :=
  let x (a b : FExp) : FExp := .op .Xor a b
  let o (a b : FExp) : FExp := .op .Or a b
  o (o (o (o (o (x (.var 6) (.const magic)) (x (.var 7) (.const 32))) (x (.var 8) (.var 1)))
    (x (.var 9) (.var 2))) (x (.var 10) (.var 3))) (x (.var 11) (.var 4))

def slice : List Step :=
  [ .load 6 12 26 (at_ 0),
    .load 7 13 27 (at_ 8),
    .call (seqAll (assignAddrs 14 16 4 ++ assignAddrs 18 48 4)) [14, 15, 16, 17] [18, 19, 20, 21],
    .load 8 22 28 (at_ 48),
    .load 9 23 29 (at_ 56),
    .load 10 24 30 (at_ 64),
    .load 11 25 31 (at_ 72),
    .pure (.assign 5 mismatch) ]

def sliceExt : FStmt := externalize slice

theorem slice_wf : ∀ st ∈ slice, st.WF := by
  intro st hst
  simp only [slice, List.mem_cons, List.mem_nil_iff, or_false] at hst
  rcases hst with h | h | h | h | h | h | h | h <;> subst h <;>
    simp [Step.WF, MemFreeE, MemFree, at_, mismatch, seqAll, assignAddrs]

/-- The slice's instance of `run_sound`: for any function `H` answering the call, if the
handlers accept the externalized run, the program with real loads and a real call runs from
the same variables and the handlers' initial memory to the same variables and the handlers'
final memory. -/
theorem slice_sound (H : List Word → List Word) (L : Layout) (e : MSt) (mem : List Word)
    (h : (run H L slice e (mem, true)).2.2 = true) :
    execAll H L slice (setMem e mem) =
      setMem (mexec (extLayout L) sliceExt true e) (run H L slice e (mem, true)).2.1 := by
  rw [run_sound H L slice slice_wf e mem h, run_ext]
  rfl

end PanZk.Zkvm
