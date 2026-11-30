import PanZk.Zkvm.Events

/-! # The slice: a message parser with a SHA-256 call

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

/-- Request variable `i`: the address of the slice's `i`-th event. -/
def reqVar (i : Nat) : Nat := 12 + i

/-- Response variable `i` of the slice with `k` payload words. -/
def respVar (k i : Nat) : Nat := 22 + k + i

/-- `(x6 ^ MAGIC) | (x7 ^ 8k) | (x8 ^ x1) | (x9 ^ x2) | (x10 ^ x3) | (x11 ^ x4)`. -/
def mismatchK (k : Nat) : FExp :=
  let x (a b : FExp) : FExp := .op .Xor a b
  let o (a b : FExp) : FExp := .op .Or a b
  o (o (o (o (o (x (.var 6) (.const magic)) (x (.var 7) (.const (BitVec.ofNat 64 (8 * k)))))
    (x (.var 8) (.var 1))) (x (.var 9) (.var 2))) (x (.var 10) (.var 3))) (x (.var 11) (.var 4))

/-- The message parser for a payload of `k` words. Cells: `0` magic, `1` length, `2 .. 2 + k`
the payload, `2 + k .. 6 + k` the digest buffer. Variables: `0` base, `1 .. 5` the public
digest, `5` the result, `6, 7` the loaded magic and length, `8 .. 12` the loaded digest,
`reqVar 0 .. reqVar (10 + k)` the requests, `respVar k 0 .. respVar k 6` the responses. -/
def sliceK (k : Nat) : List Step :=
  [ .load 6 (reqVar 0) (respVar k 0) (at_ 0),
    .load 7 (reqVar 1) (respVar k 1) (at_ 8),
    .call 0 (seqAll (assignAddrs (reqVar 2) 16 k ++ assignAddrs (reqVar (2 + k)) (16 + 8 * k) 4))
      ((List.range k).map fun i => reqVar (2 + i)) ((List.range 4).map fun j => reqVar (2 + k + j)) ] ++
    (List.range 4).map (fun j => .load (8 + j) (reqVar (6 + k + j)) (respVar k (2 + j)) (at_ (16 + 8 * k + 8 * j))) ++
    [ .pure (.assign 5 (mismatchK k)) ]

/-- The slice of `crates/panzk-zkvm`: a 32-byte payload. -/
def slice : List Step := sliceK 4

def sliceExt : FStmt := externalize slice

theorem memFreeE_at (n : Nat) : MemFreeE (at_ n) := by
  unfold at_; split <;> simp [MemFreeE]

theorem memFree_seqAll : ∀ l : List FStmt, (∀ s ∈ l, MemFree s) → MemFree (seqAll l)
  | [], _ => trivial
  | s :: l, h => ⟨h s List.mem_cons_self, memFree_seqAll l fun t ht => h t (List.mem_cons_of_mem s ht)⟩

theorem memFree_assignAddrs (first offset : Nat) : ∀ n, ∀ s ∈ assignAddrs first offset n, MemFree s
  | 0, _, h => by simp [assignAddrs] at h
  | n + 1, s, h => by
    simp only [assignAddrs, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact memFree_assignAddrs first offset n s h
    · subst h; exact memFreeE_at _

theorem sliceK_wf (k : Nat) : ∀ st ∈ sliceK k, st.WF := by
  intro st hst
  simp only [sliceK, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.mem_nil_iff, or_false, false_or] at hst
  obtain h | h | h | ⟨j, _, hj⟩ | h := hst
  · subst h; exact ⟨memFreeE_at _, by simp [reqVar], by simp [reqVar, respVar]; omega⟩
  · subst h; exact ⟨memFreeE_at _, by simp [reqVar], by simp [reqVar, respVar]; omega⟩
  · subst h
    refine memFree_seqAll _ fun s hs => ?_
    rcases List.mem_append.mp hs with hs | hs
    · exact memFree_assignAddrs _ _ _ s hs
    · exact memFree_assignAddrs _ _ _ s hs
  · subst hj; exact ⟨memFreeE_at _, by simp [reqVar]; omega, by simp [reqVar, respVar]; omega⟩
  · subst h; simp [Step.WF, MemFree, MemFreeE, mismatchK]

theorem slice_wf : ∀ st ∈ slice, st.WF := sliceK_wf 4

/-- The slice's instance of `run_sound`: for any function `H` answering the call, if the
handlers accept the externalized run, the program with real loads and a real call runs from
the same variables and the handlers' initial memory to the same variables and the handlers'
final memory. -/
theorem sliceK_sound (k : Nat) (H : Nat → List Word → List Word) (L : Layout) (e : MSt) (mem : List Word)
    (h : (run H L (sliceK k) e (mem, true)).2.2 = true) :
    execAll H L (sliceK k) (setMem e mem) =
      setMem (mexec (extLayout L) (externalize (sliceK k)) true e) (run H L (sliceK k) e (mem, true)).2.1 := by
  rw [run_sound H L (sliceK k) (sliceK_wf k) e mem h, run_ext]
  rfl

theorem slice_sound (H : Nat → List Word → List Word) (L : Layout) (e : MSt) (mem : List Word)
    (h : (run H L slice e (mem, true)).2.2 = true) :
    execAll H L slice (setMem e mem) =
      setMem (mexec (extLayout L) sliceExt true e) (run H L slice e (mem, true)).2.1 :=
  sliceK_sound 4 H L e mem h

end PanZk.Zkvm
