-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MosaicVkRegistry
import PanZk.Zkvm.SbpfWordSem
import PanZk.Zkvm.Rv64ImGptSpec
import PanZk.Zkvm.SbpfChipletSound.Budget
import PanZk.ZkLean.SkewRatchetBounty
import Dsig.Tactics.StdAxioms

/-!
# A single dispatch key for sparse execution and specialization

The semantics here are at the authenticated memory boundary. A program is the
read oracle named by the root. A static certificate is compared to that oracle
once per opened location. No assumption about the compiler or the number of
visits to a location enters the simulation. The cold tail has the original
machine state including its meter, registers and mutable memory.

The hash layer is separate. A Merkle path establishes an authenticated read
or gives two distinct inputs with the same digest. The simulation itself does
not assume an injective hash into a finite type.
-/

namespace PanZk.Zkvm.UniversalHolographicVk

set_option autoImplicit false

open SolanaSquared MosaicVkRegistry
open Dsig.Compiler.MosaicVk
open Dsig.Piop.MosaicGbf2Acc
open Dsig

abbrev Word := BitVec 64
abbrev Pair := Word × Word

/-- ASCII SSQUNIVK1, padded to the account key width. -/
def universalKey : Digest := Digest50.ofWords 0x4b56494e55515353#64 49#64 0#64 0#64 0#64 0#64 0#64

inductive Isa where
  | sbpf | rv64
  deriving DecidableEq

/-- A path is ordered from leaf to root. Its direction bits are taken from
the requested index, never from the party presenting the path. -/
def ascend {D : Type} (hash : D → D → D) : Nat → D → List D → D
  | _, x, [] => x
  | i, x, y :: ys => ascend hash (i / 2) (if i % 2 = 0 then hash x y else hash y x) ys

/-- The exact inputs to the compression function, in order. -/
def blocks {D : Type} (hash : D → D → D) : Nat → D → List D → List (D × D)
  | _, _, [] => []
  | i, x, y :: ys => (if i % 2 = 0 then (x,y) else (y,x)) ::
      blocks hash (i/2) (if i % 2 = 0 then hash x y else hash y x) ys

theorem path_binding {D : Type} (hash : D → D → D) (i : Nat) (x y : D) (xs ys : List D)
    (len : xs.length = ys.length) (same : ascend hash i x xs = ascend hash i y ys) :
    x = y ∨ ∃ u ∈ blocks hash i x xs, ∃ v ∈ blocks hash i y ys,
      hash u.1 u.2 = hash v.1 v.2 ∧ u ≠ v := by
  induction xs generalizing i x y ys with
  | nil => cases ys with
    | nil => exact .inl same
    | cons => simp at len
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      by_cases h : x = y
      · exact .inl h
      simp only [ascend] at same
      rcases ih _ _ _ _ len same with eq | bad
      · right
        rw [blocks, blocks]
        split at eq <;> rename_i side
        · simp only [ite_eq_left side]
          exact ⟨(x,a), .head _, (y,b), .head _, eq, fun e => h (congrArg Prod.fst e)⟩
        · simp only [ite_eq_right side]
          exact ⟨(a,x), .head _, (b,y), .head _, eq, fun e => h (congrArg Prod.snd e)⟩
      · obtain ⟨u, hu, v, hv, eq, ne⟩ := bad
        exact .inr ⟨u, .tail _ hu, v, .tail _ hv, eq, ne⟩

/-- The tree is a specification of a publisher's root. Verifiers can use
a fixed-depth path for any one read, without constructing the other leaves. -/
def subtree (hash : Digest → Digest → Digest) (leaf : Nat → Digest) : Nat → Nat → Digest
  | 0, i => leaf i
  | n + 1, i => hash (subtree hash leaf n (2*i)) (subtree hash leaf n (2*i+1))

theorem canonical_path (hash : Digest → Digest → Digest) (leaf : Nat → Digest) (depth i : Nat) :
    ∃ path, path.length = depth ∧ ascend hash i (leaf i) path = subtree hash leaf depth (i / 2^depth) := by
  induction depth generalizing leaf i with
  | zero => exact ⟨[], rfl, by simp [ascend, subtree]⟩
  | succ n ih =>
    let step := fun j => hash (leaf (2*j)) (leaf (2*j+1))
    have shift : ∀ k j, subtree hash step k j = subtree hash leaf (k+1) j := by
      intro k
      induction k with
      | zero => intro; rfl
      | succ k h => intro j; rw [subtree, h, h]; rfl
    obtain ⟨p, hp, eq⟩ := ih step (i / 2)
    rw [shift, Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at eq
    refine ⟨(if i % 2 = 0 then leaf (i+1) else leaf (i-1)) :: p, by simp [hp], ?_⟩
    rw [ascend, ← eq]
    have he : (if i % 2 = 0 then hash (leaf i) (if i % 2 = 0 then leaf (i+1) else leaf (i-1))
        else hash (if i % 2 = 0 then leaf (i+1) else leaf (i-1)) (leaf i)) = step (i/2) := by
      unfold step
      split <;> congr 2 <;> omega
    rw [he]

def leaves (read : Word → Pair) (i : Nat) : Digest :=
  let p := read (BitVec.ofNat 64 i)
  Digest50.ofWords p.1 p.2 0#64 0#64 0#64 0#64 0#64

def imageRoot (hash : Digest → Digest → Digest) (read : Word → Pair) : Digest :=
  subtree hash (leaves read) 64 0

/-- The model uses a 64-bit address space. A path for a different leaf
digest at that same address supplies a collision, without a hash axiom. -/
theorem authenticated_read (hash : Digest → Digest → Digest) (read : Word → Pair)
    (pc : Word) (x : Digest) (path : List Digest) (len : path.length = 64)
    (ok : ascend hash pc.toNat x path = imageRoot hash read) :
    x = leaves read pc.toNat ∨
      ∃ qs, qs.length = 64 ∧ ascend hash pc.toNat (leaves read pc.toNat) qs = imageRoot hash read ∧
      ∃ u ∈ blocks hash pc.toNat x path, ∃ v ∈ blocks hash pc.toNat (leaves read pc.toNat) qs,
        hash u.1 u.2 = hash v.1 v.2 ∧ u ≠ v := by
  obtain ⟨qs, hq, eq⟩ := canonical_path hash (leaves read) 64 pc.toNat
  rw [Nat.div_eq_of_lt pc.isLt] at eq
  exact (path_binding hash pc.toNat x _ path qs (len.trans hq.symm) (ok.trans eq.symm)).imp_right
    fun h => ⟨qs, hq, eq, h⟩

/-- An authenticated fetch and an instruction specialized at a static address.
The right summand of a successful execution is a clean exit. -/
structure Machine (State Op : Type) where
  isa : Isa
  address : State → Word
  read : Word → Pair
  rodata : Word → Pair
  lower : Word → Pair → Op
  execute : Op → State → Option (State ⊕ State)

variable {S O : Type}

def progMerkleRoot (hash : Digest → Digest → Digest) (m : Machine S O) : Digest :=
  hash (imageRoot hash m.read) (imageRoot hash m.rodata)

def cold (m : Machine S O) (s : S) : Option (S ⊕ S) :=
  let pc := m.address s
  m.execute (m.lower pc (m.read pc)) s

def guest (m : Machine S O) : Nat → S → Option S
  | 0, _ => none
  | n + 1, s =>
    match cold m s with
    | none => none
    | some (.inl t) => guest m n t
    | some (.inr t) => some t

abbrev OpenedSlots := List (Word × Pair)
abbrev Descriptor (Op : Type) := List (Word × Op)

def specialize (m : Machine S O) (opened : OpenedSlots) : Descriptor O :=
  opened.map fun p => (p.1, m.lower p.1 p.2)

/-- Static work only. Both passes have exactly one row per slot. -/
def checkFutamuraSuperblock [DecidableEq O] (m : Machine S O) (opened : OpenedSlots) (d : Descriptor O) : Bool :=
  opened.all (fun p => decide (m.read p.1 = p.2)) && decide (d = specialize m opened)

theorem check_cost [DecidableEq O] {m : Machine S O} {opened : OpenedSlots} {d : Descriptor O}
    (ok : checkFutamuraSuperblock m opened d = true) :
    d.length = opened.length ∧ (∀ p ∈ d, p.2 = m.lower p.1 (m.read p.1)) := by
  simp only [checkFutamuraSuperblock, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  rw [ok.2]
  refine ⟨by simp [specialize], ?_⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact congrArg (m.lower q.1) (ok.1 q hq).symm

/-- The only recursive edge is in the hot part. A miss transfers control
to the original interpreter at the current PC with *all* remaining fuel. -/
def stitchSkew (m : Machine S O) (d : Descriptor O) : Nat → S → Option S
  | 0, _ => none
  | n + 1, s =>
    match d.find? (fun p => p.1 == m.address s) with
    | none => guest m (n + 1) s
    | some p =>
      match m.execute p.2 s with
      | none => none
      | some (.inl t) => stitchSkew m d n t
      | some (.inr t) => some t

theorem handover {m : Machine S O} {d : Descriptor O} {s : S} (n : Nat)
    (miss : ∀ p ∈ d, p.1 ≠ m.address s) : stitchSkew m d n s = guest m n s := by
  cases n with
  | zero => rfl
  | succ n =>
    have absent : d.find? (fun p => p.1 == m.address s) = none := by
      rw [List.find?_eq_none]
      exact fun p hp e => miss p hp (beq_iff_eq.mp e)
    rw [stitchSkew, absent]

theorem stitchSkew_exact {m : Machine S O} {d : Descriptor O}
    (rows : ∀ p ∈ d, p.2 = m.lower p.1 (m.read p.1)) (fuel : Nat) (s : S) :
    stitchSkew m d fuel s = guest m fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [stitchSkew]
    cases h : d.find? (fun p => p.1 == m.address s) with
    | none => rfl
    | some p =>
      have atPc : p.1 = m.address s := beq_iff_eq.mp (List.find?_some (p := fun p : Word × O => p.1 == m.address s) h)
      simp only [rows p (List.mem_of_find?_eq_some h), atPc, ih, guest, cold]

/-! ## Checking an untrusted sparse certificate

`checkSparse` takes just the two subtree roots and paths. Its static check
has no fuel argument and does not inspect either image. The run consumes
the supplied code table on every cold fetch. Data accesses in the guest
operation itself retain the machine's authenticated memory semantics. -/

structure Opening where
  pc : Word
  value : Pair
  path : List Digest

def Opening.leaf (o : Opening) : Digest :=
  Digest50.ofWords o.value.1 o.value.2 0#64 0#64 0#64 0#64 0#64

def Opening.check (hash : Digest → Digest → Digest) (root : Digest) (o : Opening) : Bool :=
  decide (o.path.length = 64) && decide (ascend hash o.pc.toNat o.leaf o.path = root)

/-- Both blocks are located on the two paths for this particular address. -/
def Opening.conflict (hash : Digest → Digest → Digest) (read : Word → Pair) (o : Opening) : Prop :=
  ∃ qs, qs.length = 64 ∧ ascend hash o.pc.toNat (leaves read o.pc.toNat) qs = imageRoot hash read ∧
    ∃ u ∈ blocks hash o.pc.toNat o.leaf o.path, ∃ v ∈ blocks hash o.pc.toNat (leaves read o.pc.toNat) qs,
      hash u.1 u.2 = hash v.1 v.2 ∧ u ≠ v

theorem Opening.correct (hash : Digest → Digest → Digest) (read : Word → Pair) (o : Opening)
    (ok : o.check hash (imageRoot hash read) = true) :
    o.value = read o.pc ∨ o.conflict hash read := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases authenticated_read hash read o.pc o.leaf o.path ok.1 ok.2 with same | bad
  · left
    have words := congrArg Digest50.toWords same
    simp [leaf, leaves, Digest50.toWords_ofWords] at words
    exact Prod.ext words.1 words.2
  · exact .inr bad

theorem Opening.available (hash : Digest → Digest → Digest) (read : Word → Pair) (pc : Word) :
    ∃ path, (Opening.mk pc (read pc) path).check hash (imageRoot hash read) = true := by
  obtain ⟨p, len, eq⟩ := canonical_path hash (leaves read) 64 pc.toNat
  rw [Nat.div_eq_of_lt pc.isLt] at eq
  refine ⟨p, ?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, leaf, imageRoot]
  refine ⟨len, ?_⟩
  simp [leaves] at eq
  exact decide_eq_true eq

structure SparseReceipt where
  codeRoot : Digest
  dataRoot : Digest
  hot : List Opening
  tail : List Opening
  data : List Opening

def checkSparse [DecidableEq O] (hash : Digest → Digest → Digest) (m : Machine S O)
    (root : Digest) (p : SparseReceipt) (d : Descriptor O) : Bool :=
  decide (hash p.codeRoot p.dataRoot = root) &&
  (p.hot ++ p.tail).all (Opening.check hash p.codeRoot) &&
  p.data.all (Opening.check hash p.dataRoot) &&
  decide (d = specialize m (p.hot.map fun o => (o.pc, o.value)))

/-- A miss consumes the current instruction from the cold table and empties
the compiled descriptor for every subsequent iteration, even on re-entry. -/
def runOpened (m : Machine S O) (tail : List Opening) : Descriptor O → Nat → S → Option S
  | _, 0, _ => none
  | d, n + 1, s => do
    let (op, rest) ← match d.find? (fun p => p.1 == m.address s) with
      | some row => some (row.2, d)
      | none => (tail.find? (fun o => o.pc == m.address s)).map fun o => (m.lower o.pc o.value, [])
    match ← m.execute op s with
    | .inl t => runOpened m tail rest n t
    | .inr t => some t

theorem runOpened_exact {m : Machine S O} {tail : List Opening} {d : Descriptor O}
    (hot : ∀ p ∈ d, p.2 = m.lower p.1 (m.read p.1))
    (reads : ∀ o ∈ tail, o.value = m.read o.pc) (fuel : Nat) (s t : S)
    (done : runOpened m tail d fuel s = some t) : guest m fuel s = some t := by
  induction fuel generalizing d s with
  | zero => contradiction
  | succ n ih =>
    rw [runOpened] at done
    have go (rest : Descriptor O) (h : ∀ p ∈ rest, p.2 = m.lower p.1 (m.read p.1))
        (step : (do
          match ← cold m s with
          | .inl x => runOpened m tail rest n x
          | .inr x => some x) = some t) : guest m (n+1) s = some t := by
      rw [guest]
      cases hx : cold m s with
      | none => simp [hx] at step
      | some x =>
        cases x with
        | inl x => exact ih h x (by simpa [hx] using step)
        | inr x => simpa [hx] using step
    cases found : d.find? (fun p => p.1 == m.address s) with
    | some p =>
      have pos : p.1 = m.address s := beq_iff_eq.mp (List.find?_some (p := fun v : Word × O => v.1 == m.address s) found)
      apply go d hot
      simpa [found, hot p (List.mem_of_find?_eq_some found), pos, cold] using done
    | none =>
      cases atPC : tail.find? (fun o => o.pc == m.address s) with
      | none => simp [found, atPC] at done
      | some o =>
        have pos : o.pc = m.address s := beq_iff_eq.mp (List.find?_some (p := fun v : Opening => v.pc == m.address s) atPC)
        apply go [] (by simp)
        simpa [found, atPC, reads o (List.mem_of_find?_eq_some atPC), pos, cold] using done

def SparseReceipt.conflict (hash : Digest → Digest → Digest) (m : Machine S O) (p : SparseReceipt) : Prop :=
  (hash p.codeRoot p.dataRoot = progMerkleRoot hash m ∧
    (p.codeRoot, p.dataRoot) ≠ (imageRoot hash m.read, imageRoot hash m.rodata)) ∨
  (∃ o ∈ p.hot ++ p.tail, o.conflict hash m.read) ∨ (∃ o ∈ p.data, o.conflict hash m.rodata)

theorem sparse_execution [DecidableEq O] (hash : Digest → Digest → Digest) (m : Machine S O)
    (p : SparseReceipt) (d : Descriptor O) (fuel : Nat) (s t : S)
    (ok : checkSparse hash m (progMerkleRoot hash m) p d = true)
    (done : runOpened m p.tail d fuel s = some t) :
    (guest m fuel s = some t ∧ (∀ o ∈ p.data, o.value = m.rodata o.pc)) ∨ p.conflict hash m := by
  simp only [checkSparse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨root, code⟩, data⟩, desc⟩ := ok
  by_cases bad : p.conflict hash m
  · exact .inr bad
  have roots : (p.codeRoot, p.dataRoot) = (imageRoot hash m.read, imageRoot hash m.rodata) :=
    Classical.byContradiction fun h => bad (.inl ⟨root, h⟩)
  rw [show p.codeRoot = imageRoot hash m.read from congrArg Prod.fst roots] at code
  rw [show p.dataRoot = imageRoot hash m.rodata from congrArg Prod.snd roots] at data
  have good : ∀ o ∈ p.hot ++ p.tail, o.value = m.read o.pc := fun o h =>
    (o.correct hash m.read (code o h)).resolve_right fun e => bad (.inr (.inl ⟨o, h, e⟩))
  have checked : checkFutamuraSuperblock m (p.hot.map fun o => (o.pc, o.value)) d = true := by
    simp only [checkFutamuraSuperblock, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨?_, desc⟩
    intro row mem
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp mem
    exact (good o (List.mem_append_left _ ho)).symm
  exact .inl ⟨runOpened_exact (check_cost checked).2 (fun o h => good o (List.mem_append_right _ h)) fuel s t done,
    fun o h => (o.correct hash m.rodata (data o h)).resolve_right fun e => bad (.inr (.inr ⟨o,h,e⟩))⟩

#assert_std_axioms Opening.correct Opening.available runOpened_exact sparse_execution

/-- Untrusted U0 (empty descriptor) or U1. The verifier never derives the
publisher's tree. It only hashes a fixed-size path for each static opening. -/
def verifySparse [DecidableEq O] (hash : Digest → Digest → Digest) (m : Machine S O)
    (key : Digest) (tag : Isa) (root : Digest) (p : SparseReceipt) (d : Descriptor O)
    (fuel : Nat) (start : S) : Option S :=
  if key = universalKey ∧ tag = m.isa ∧ checkSparse hash m root p d = true then
    runOpened m p.tail d fuel start
  else none

theorem verifySparse_sound [DecidableEq O] {hash : Digest → Digest → Digest} {m : Machine S O}
    {key : Digest} {tag : Isa} {p : SparseReceipt} {d : Descriptor O} {fuel : Nat} {s t : S}
    (ok : verifySparse hash m key tag (progMerkleRoot hash m) p d fuel s = some t) :
    key = universalKey ∧ tag = m.isa ∧
      (guest m fuel s = some t ∨ p.conflict hash m) := by
  unfold verifySparse at ok
  split at ok
  · rename_i h
    exact ⟨h.1, h.2.1, (sparse_execution hash m p d fuel s t h.2.2 ok).imp_left And.left⟩
  · contradiction

/-- The private constructor retains the checked lowering when the openings
are discarded. A registered call never runs the certificate checker. -/
structure Promoted (m : Machine S O) where
  private mk ::
  program : MosaicRegisteredProgram
  descriptor : Descriptor O
  checked : ∀ p ∈ descriptor, p.2 = m.lower p.1 (m.read p.1)

inductive Gear (m : Machine S O) where
  | u0
  | u1 (opened : OpenedSlots) (d : Descriptor O)
  | u2 (account : VkAccount) (entry : Promoted m)

def verify [DecidableEq O] (hash : Digest → Digest → Digest) (m : Machine S O)
    (key : Digest) (tag : Isa) (root : Digest) (gear : Gear m)
    (fuel : Nat) (start : S) : Option S :=
  if key = universalKey ∧ tag = m.isa ∧ root = progMerkleRoot hash m then
    match gear with
    | .u0 => guest m fuel start
    | .u1 opened d => if checkFutamuraSuperblock m opened d then stitchSkew m d fuel start else none
    | .u2 a p => if a.vk = p.program.vkDigest then stitchSkew m p.descriptor fuel start else none
  else none

theorem universalHolographicVk_sound [DecidableEq O] {m : Machine S O} {key : Digest} {tag : Isa}
    {hash : Digest → Digest → Digest} {root : Digest} {gear : Gear m} {fuel : Nat} {start finish : S}
    (ok : verify hash m key tag root gear fuel start = some finish) :
    key = universalKey ∧ tag = m.isa ∧ root = progMerkleRoot hash m ∧ guest m fuel start = some finish := by
  unfold verify at ok
  split at ok
  · rename_i h
    refine ⟨h.1, h.2.1, h.2.2, ?_⟩
    cases gear with
    | u0 => exact ok
    | u1 opened d =>
      simp only at ok
      split at ok
      · rename_i hc
        rwa [stitchSkew_exact (check_cost hc).2] at ok
      · contradiction
    | u2 a p =>
      simp only at ok
      split at ok
      · rwa [stitchSkew_exact p.checked] at ok
      · contradiction
  · contradiction

/-! Promotion pins the actual static inputs. The descriptor key includes
the ISA, image identifier, addresses and both halves of every opened row. -/

open Dsig.Compiler.SlabCircuit

def parameters (isa : Isa) (root : Digest) (opened : OpenedSlots) : List Word :=
  (match isa with | .sbpf => 1#64 | .rv64 => 2#64) ::
    (root.toWords ++ opened.flatMap fun p => [p.1, p.2.1, p.2.2])

/-- A call-free constant schedule. Each parameter has a single defining row.
A receiver recomputes both the Mosaic layout and the structure commitment. -/
def staticCircuit (ps : List Word) : Dsig.Compiler.SlabCall.Circuit where
  base := {
    numWords := ps.length
    pubIoWords := List.range ps.length
    andRows := ps.zipIdx.map fun p => ⟨.const p.1, .const (BitVec.allOnes 64), .word p.2⟩
  }
  calls := []

def schedule (ps : List Word) : List Dsig.Compiler.SlabCall.Def :=
  (List.range ps.length).map fun i => .row i i

def register (ps : List Word) (budget : Nat) : Option MosaicRegisteredProgram :=
  let c := staticCircuit ps
  let layout := deriveCircuitMosaicDesc c
  let root := deriveCircuitGbfRoot c
  if h : (schedule ps).length ≤ budget ∧
      admitsMosaicRegistration c (fun _ => none) [] (schedule ps) layout root = true then
    some ⟨c, [], schedule ps, layout, root, rfl, h.2⟩
  else none

def promote [DecidableEq O] (hash : Digest → Digest → Digest) (m : Machine S O) (opened : OpenedSlots)
    (d : Descriptor O) (budget : Nat) : Option (Promoted m) :=
  if h : checkFutamuraSuperblock m opened d = true then
    (register (parameters m.isa (progMerkleRoot hash m) opened) budget).map fun p => ⟨p, d, (check_cost h).2⟩
  else none

/-- The actual constants of the descriptor satisfy all public ports and
all defining rows. There are no unconstrained private advice words. -/
theorem static_sat (ps : List Word) :
    (staticCircuit ps).Sat ps (fun i => ps.getD i 0#64) := by
  refine ⟨⟨by simp [staticCircuit], ?_, ?_, by simp [staticCircuit],
    by simp [staticCircuit, SlabCircuit.allShoutReads]⟩, by simp [staticCircuit]⟩
  · intro i hi hw
    simp [staticCircuit, List.getD, hi]
  · intro row mem
    simp only [staticCircuit, SlabCircuit.allAndRows, List.flatMap_nil] at mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have h : i < ps.length := by simpa using hi
    rw [List.getElem_zipIdx, Nat.zero_add]
    change (ps[i] &&& BitVec.allOnes 64) ^^^ (0#64 ^^^ ps.getD i 0#64) = 0#64
    rw [BitVec.and_allOnes]
    simp [List.getD, h]

/-- The row budget covers synthesis from an empty advice tape. This
conclusion uses the admission checker and a constructed satisfying witness. -/
theorem registered_realization {ps : List Word} {budget : Nat} {p : MosaicRegisteredProgram}
    (ok : register ps budget = some p) :
    p.defs.length = ps.length ∧ p.defs.length ≤ budget ∧
      ∀ i (hi : i < ps.length), p.synthesizeWitness [] i = ps[i] := by
  have shape : p.circuit = staticCircuit ps ∧ p.inputs = [] ∧
      p.defs.length = ps.length ∧ p.defs.length ≤ budget := by
    simp only [register] at ok
    split at ok
    · rename_i gate
      cases ok
      exact ⟨rfl, rfl, by simp [schedule], gate.1⟩
    · contradiction
  obtain ⟨circuit, inputs, len, bound⟩ := shape
  refine ⟨len, bound, ?_⟩
  have fn : Dsig.Compiler.SlabCall.FnOkOn p.circuit (fun _ => none) (fun _ _ => True) := by
    intro _ _ _ _ h
    cases h
  have adm := admitsMosaicRegistration_sound p.circuit (fun _ => none) fn
    p.inputs p.defs p.desc p.gbfStructureRoot p.admitted
  intro i hi
  have sat : p.circuit.Sat ps (fun k => ps.getD k 0#64) := circuit.symm ▸ static_sat ps
  have atWord := adm.2.2.2.2.2 ps _ (fun k => ([] : List Word).getD k 0#64) sat
    (fun _ _ _ _ _ _ _ => trivial) (by simp [inputs]) i (by simpa [circuit, staticCircuit] using hi)
  simpa [MosaicRegisteredProgram.synthesizeWitness, List.getD, hi] using atWord

theorem promoted_realization [DecidableEq O] {hash : Digest → Digest → Digest} {m : Machine S O}
    {opened : OpenedSlots} {d : Descriptor O} {budget : Nat} {p : Promoted m}
    (ok : promote hash m opened d budget = some p) :
    let ps := parameters m.isa (progMerkleRoot hash m) opened
    p.program.defs.length = 8 + 3 * opened.length ∧ p.program.defs.length ≤ budget ∧
      ∀ i (hi : i < ps.length), p.program.synthesizeWitness [] i = ps[i] := by
  have count : ∀ xs : OpenedSlots, (xs.flatMap fun p => [p.1,p.2.1,p.2.2]).length = 3 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
      omega
  have reg : register (parameters m.isa (progMerkleRoot hash m) opened) budget = some p.program := by
    unfold promote at ok
    split at ok
    · cases h : register (parameters m.isa (progMerkleRoot hash m) opened) budget <;> simp [h] at ok
      subst p
      rfl
    · contradiction
  obtain ⟨len, bound, vals⟩ := registered_realization reg
  refine ⟨?_, bound, vals⟩
  rw [len]
  simp only [parameters, List.length_cons, List.length_append, Digest50.toWords_length, count]
  omega

#assert_std_axioms static_sat registered_realization promoted_realization

theorem promotion_equivalence [DecidableEq O] {hash : Digest → Digest → Digest} {m : Machine S O} {opened : OpenedSlots}
    {d : Descriptor O} {budget : Nat} {p : Promoted m}
    (ok : promote hash m opened d budget = some p) (a : VkAccount) (fuel : Nat) (s : S) :
    p.program.defs.length ≤ budget ∧
    p.program.vk32 = circuitMosaicVk (staticCircuit (parameters m.isa (progMerkleRoot hash m) opened)) ∧
    verify hash m universalKey m.isa (progMerkleRoot hash m) (.u1 opened d) fuel s =
      verify hash m universalKey m.isa (progMerkleRoot hash m) (.u2 { a with vk := p.program.vkDigest } p) fuel s := by
  unfold promote at ok
  split at ok
  · rename_i checked
    simp only [register] at ok
    split at ok
    · rename_i gate
      cases ok
      refine ⟨gate.1, rfl, ?_⟩
      simp [verify, checked]
    · contradiction
  · contradiction

/-- A registered call resolves its account key in a table of already
admitted entries. The caller supplies no descriptor or opening. -/
def registered [DecidableEq O] (hash : Digest → Digest → Digest) (m : Machine S O)
    (reg : List (Promoted m)) (a : VkAccount) (root : Digest) (fuel : Nat) (s : S) : Option S :=
  match reg.find? (fun p => p.program.vkDigest == a.vk) with
  | none => none
  | some p => verify hash m universalKey m.isa root (.u2 a p) fuel s

theorem registered_sound [DecidableEq O] {hash : Digest → Digest → Digest} {m : Machine S O}
    {reg : List (Promoted m)} {a : VkAccount} {root : Digest} {fuel : Nat} {s t : S}
    (ok : registered hash m reg a root fuel s = some t) :
    root = progMerkleRoot hash m ∧ guest m fuel s = some t ∧
      ∃ p ∈ reg, lookupMosaicProgram (reg.map Promoted.program) a.vk = some p.program := by
  unfold registered at ok
  split at ok
  · contradiction
  · rename_i p h
    have native := (universalHolographicVk_sound ok).2.2
    refine ⟨native.1, native.2, p, List.mem_of_find?_eq_some h, ?_⟩
    unfold lookupMosaicProgram
    rw [List.find?_map]
    change Option.map Promoted.program (reg.find? (fun p => p.program.vkDigest == a.vk)) = _
    rw [h]
    rfl

theorem promotion_lookup [DecidableEq O] {hash : Digest → Digest → Digest} {m : Machine S O}
    {opened : OpenedSlots} {d : Descriptor O} {budget : Nat} {p : Promoted m}
    (ok : promote hash m opened d budget = some p) (reg : List (Promoted m)) (a : VkAccount) (fuel : Nat) (s : S) :
    registered hash m (p :: reg) { a with vk := p.program.vkDigest } (progMerkleRoot hash m) fuel s =
      verify hash m universalKey m.isa (progMerkleRoot hash m) (.u1 opened d) fuel s := by
  rw [(promotion_equivalence ok a fuel s).2.2]
  simp [registered]

#assert_std_axioms registered_sound promotion_lookup verifySparse_sound

open Dsig.Piop Dsig.BinField CommRingOps LawfulCommRing in
/-- The registered layout is checked at admission. Each structure query in
a subcube reduces to the same evaluation in the one global table. -/
theorem registered_subcube {E : Type} [LawfulCommRing E] {m : Machine S O} (p : Promoted m)
    (tables : Nat → List E) (slot : MosaicSubcubeSlot) (r : List E)
    (sizes : ∀ s ∈ p.program.desc.slots, (tables s.tableId).length = 2 ^ s.logSize)
    (mem : slot ∈ p.program.desc.slots) (point : r.length = slot.logSize) :
    let d := p.program.desc
    mleEvalPoly (assembleMosaicTable E d tables) (r ++ slot.suffixPoint E d.totalVars) =
      mleEvalPoly (tables slot.tableId) r := by
  have hFn : Dsig.Compiler.SlabCall.FnOkOn p.program.circuit (fun _ => none) (fun _ _ => True) := by
    intro _ _ _ _ h
    cases h
  have valid := (admitsMosaicRegistration_sound p.program.circuit (fun _ => none) hFn
    p.program.inputs p.program.defs p.program.desc p.program.gbfStructureRoot p.program.admitted).2.1
  exact (mosaicSubcube_complete p.program.desc tables slot r valid sizes mem point).2.2

section
open PanZk.ZkLean.SkewRatchetBounty
open Dsig.Compiler.SlabSupercompile (Weights)

/-- Under a ratchet the holder can synthesize every word of the new witness
from its given inputs within the checked schedule, without an external oracle. -/
theorem realize_bounded {W : Weights} {b : Budgets} {old new : Kernel}
    (cert : ReifiedSkewRatchetCert W noFns b old new) {io : List Word}
    (accepted : ∃ w, old.circuit.Sat io w) {initial : Nat → Word} (given : new.Given io initial) :
    ∃ w, new.circuit.Sat io w ∧
      (∀ i, i < new.circuit.base.numWords → new.circuit.run noFns new.order initial i = w i) ∧
      new.order.length ≤ b.maxSteps ∧ new.nodes ≤ b.maxNodes := by
  have calls : Dsig.Compiler.SlabCall.FnOk new.circuit noFns := by
    intro _ _ _ _ h
    cases h
  obtain ⟨w, h, eq, le⟩ := ransom_free_exit cert calls accepted given
  exact ⟨w, h, eq, le, cert.ratchets.2.2⟩
end

#assert_std_axioms promotion_equivalence realize_bounded

/-! The two reference machines. -/

open SbpfWordSem in
def sbpf (cfg : Cfg) (code : Word → Word) (ro : Bytes) (sys : Sys) : Machine St (Option Insn) where
  isa := .sbpf
  address := St.pc
  read := fun pc => (code pc, code (pc + 1#64))
  rodata := fun a => ((ro a).setWidth 64, 0#64)
  lower := fun pc w => decode cfg.ver cfg.numSlots pc w.1 w.2
  execute := fun ins s =>
    if s.cu < cfg.budget ∧ s.pc < cfg.numSlots then
      (ins.bind fun i => exec cfg ro sys i s).map fun
        | .cont t => .inl t
        | .exit t => .inr t
    else none

open SbpfWordSem in
theorem sbpf_exact (cfg : Cfg) (code : Word → Word) (ro : Bytes) (sys : Sys) (fuel : Nat) (s : St) :
    guest (sbpf cfg code ro sys) fuel s = SbpfWordSem.run cfg code ro sys fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [guest, SbpfWordSem.run]
    simp only [cold, sbpf, step]
    by_cases budget : s.cu < cfg.budget ∧ s.pc < cfg.numSlots
    · simp only [ite_eq_left budget]
      cases (decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64))).bind (fun i => exec cfg ro sys i s) with
      | none => rfl
      | some out => cases out with
        | cont t => exact ih t
        | exit => rfl
    · simp [budget]

open Rv64ImGptMmap

/-- The arena cell reached by the execute-capability translation. A fault
still goes to the original trap logic. -/
def fetchCell (s : Rv64State) : Word :=
  match gptTranslate s.gpt s.pc protExec with
  | .ok res =>
    match res.leaf.backing with
    | .mmapVerifiedProofData ptr _ _ _ _ => ptr + (res.wordIdx >>> 1)
    | _ => 0
  | _ => 0

def rv64 (env : Rv64Env) : Machine Rv64State Pair where
  isa := .rv64
  address := fetchCell
  read := env.arena
  rodata := env.arena
  lower := fun _ w => w
  execute := fun w s =>
    let fixed : Rv64Env := { env with arena := fun j => if j = fetchCell s then w else env.arena j }
    match rv64Step fixed s with
    | .error _ => none
    | .ok (.running t _) => some (.inl t)
    | .ok (.halted _ t) => some (.inr t)

theorem rv64_exact (env : Rv64Env) (fuel : Nat) (s t : Rv64State)
    (ok : guest (rv64 env) fuel s = some t) :
    ∃ ret events, rv64ExecSteps env fuel s = .ok (.halted ret t, events) := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ n ih =>
    have replace : (fun j => if j = fetchCell s then env.arena (fetchCell s) else env.arena j) = env.arena := by
      funext i
      split
      · rename_i h; rw [h]
      · rfl
    rw [guest] at ok
    simp only [cold, rv64, replace] at ok
    rw [rv64ExecSteps]
    cases h : rv64Step env s with
    | error e => simp [h] at ok
    | ok out =>
      cases out with
      | halted ret fin =>
        simp [h] at ok
        subst fin
        exact ⟨ret, [], rfl⟩
      | running next event =>
        simp [h] at ok
        obtain ⟨ret, events, done⟩ := ih next ok
        exact ⟨ret, match event with | some e => e :: events | none => events, by cases event <;> simp [done]⟩

open SbpfWordSem in
theorem accepted_sbpf (hash : Digest → Digest → Digest) (cfg : Cfg) (code : Word → Word)
    (ro : Bytes) (sys : Sys) (root : Digest) (gear : Gear (sbpf cfg code ro sys)) (fuel : Nat) (s t : St)
    (ok : verify hash (sbpf cfg code ro sys) universalKey .sbpf root gear fuel s = some t) :
    root = progMerkleRoot hash (sbpf cfg code ro sys) ∧ SbpfWordSem.run cfg code ro sys fuel s = some t := by
  obtain ⟨_, _, eq, run⟩ := universalHolographicVk_sound ok
  exact ⟨eq, (sbpf_exact cfg code ro sys fuel s).symm.trans run⟩

theorem accepted_rv64 (hash : Digest → Digest → Digest) (env : Rv64Env) (root : Digest)
    (gear : Gear (rv64 env)) (fuel : Nat) (s t : Rv64State)
    (ok : verify hash (rv64 env) universalKey .rv64 root gear fuel s = some t) :
    root = progMerkleRoot hash (rv64 env) ∧
    ∃ ret events, rv64ExecSteps env fuel s = .ok (.halted ret t, events) := by
  obtain ⟨_, _, eq, run⟩ := universalHolographicVk_sound ok
  exact ⟨eq, rv64_exact env fuel s t run⟩

open SbpfWordSem in
theorem sparse_sbpf (hash : Digest → Digest → Digest) (cfg : Cfg) (code : Word → Word)
    (ro : Bytes) (sys : Sys) (p : SparseReceipt) (d : Descriptor (Option Insn)) (fuel : Nat) (s t : St)
    (ok : verifySparse hash (sbpf cfg code ro sys) universalKey .sbpf
      (progMerkleRoot hash (sbpf cfg code ro sys)) p d fuel s = some t) :
    SbpfWordSem.run cfg code ro sys fuel s = some t ∨ p.conflict hash (sbpf cfg code ro sys) :=
  (verifySparse_sound ok).2.2.imp_left fun h => (sbpf_exact cfg code ro sys fuel s).symm.trans h

theorem sparse_rv64 (hash : Digest → Digest → Digest) (env : Rv64Env) (p : SparseReceipt)
    (d : Descriptor Pair) (fuel : Nat) (s t : Rv64State)
    (ok : verifySparse hash (rv64 env) universalKey .rv64
      (progMerkleRoot hash (rv64 env)) p d fuel s = some t) :
    (∃ ret events, rv64ExecSteps env fuel s = .ok (.halted ret t, events)) ∨ p.conflict hash (rv64 env) :=
  (verifySparse_sound ok).2.2.imp_left (rv64_exact env fuel s t)

#assert_std_axioms sparse_sbpf sparse_rv64

#assert_std_axioms canonical_path authenticated_read registered_subcube accepted_sbpf accepted_rv64

#assert_std_axioms path_binding check_cost handover stitchSkew_exact universalHolographicVk_sound sbpf_exact rv64_exact


/-! A sparse sBPF proof starts its compute meter at zero. Carry the
prefix's spent units through every step of the suffix. A system service
observes the absolute meter and returns a relative one to the suffix. -/
namespace Resume
open SbpfWordSem

def shift (u : Word) (s : St) : St := { s with cu := u + s.cu }

def shiftOut (u : Word) : Out → Out
  | .cont s => .cont (shift u s)
  | .exit s => .exit (shift u s)

def relative (u : Word) (sys : Sys) : Sys := fun h s =>
  (sys h (shift u s)).map (shift (-u))

def remaining (cfg : Cfg) (u : Word) : Cfg := { cfg with budget := cfg.budget - u }

theorem exec_shift (cfg : Cfg) (ro : Bytes) (sys : Sys) (u : Word) (i : Insn) (s : St) :
    SbpfWordSem.exec cfg ro sys i (shift u s) =
      (SbpfWordSem.exec (remaining cfg u) ro (relative u sys) i s).map (shiftOut u) := by
  have cancel (w : Word) : u + (-u + w) = w := by
    rw [← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]
  cases i <;> simp only [SbpfWordSem.exec, remaining, relative, shift, shiftOut, BitVec.add_assoc,
    Option.map_map, Function.comp_def, Option.map_some, cancel] <;>
    first | rfl | split <;> first | rfl | (simp only [*, ↓reduceIte] <;> rfl)

theorem run_shift (cfg : Cfg) (code : Word → Word) (ro : Bytes) (sys : Sys) (u : Word)
    (le : u ≤ cfg.budget) (n : Nat) (s t : St)
    (ok : run (remaining cfg u) code ro (relative u sys) n s = some t) :
    run cfg code ro sys n (shift u s) = some (shift u t) := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [run, step] at ok ⊢
    simp only [remaining] at ok
    by_cases h : s.cu < cfg.budget - u ∧ s.pc < cfg.numSlots
    · simp only [h] at ok
      have room : u + s.cu < cfg.budget := by
        have hc : s.cu < cfg.budget - u := h.1
        rw [BitVec.lt_def, BitVec.toNat_sub_of_le le] at hc
        have hb := cfg.budget.isLt
        rw [BitVec.lt_def, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [show (shift u s).cu < cfg.budget ∧ (shift u s).pc < cfg.numSlots from ⟨room, h.2⟩]
      simp only [shift]
      cases hdec : decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) with
      | none => simp [hdec] at ok
      | some i =>
        simp only [hdec, Option.bind_some] at ok ⊢
        rw [show SbpfWordSem.exec cfg ro sys i { s with cu := u + s.cu } = _ from exec_shift cfg ro sys u i s]
        change (match SbpfWordSem.exec (remaining cfg u) ro (relative u sys) i s with
          | some (.cont a) => run (remaining cfg u) code ro (relative u sys) n a
          | some (.exit a) => some a
          | none => none) = some t at ok
        cases e : SbpfWordSem.exec (remaining cfg u) ro (relative u sys) i s with
        | none => simp [e] at ok
        | some o =>
          rw [e] at ok
          cases o with
          | cont a => exact ih a ok
          | exit a => exact congrArg (Option.map (shift u)) (show some a = some t from ok)
    · simp [h] at ok

/-- Execute exactly n hot instructions. A miss, fault or early halt
cannot be used to fabricate a boundary for a sparse suffix. -/
def hot (m : Machine S O) (d : Descriptor O) : Nat → S → Option S
  | 0, s => some s
  | n + 1, s => do
    let row ← d.find? (fun p => p.1 == m.address s)
    let .inl a ← m.execute row.2 s | none
    hot m d n a

theorem hot_append (m : Machine S O) (d : Descriptor O)
    (rows : ∀ p ∈ d, p.2 = m.lower p.1 (m.read p.1)) (n k : Nat) (s a : S)
    (ok : hot m d n s = some a) : guest m (n+k) s = guest m k a := by
  induction n generalizing s with
  | zero =>
    simp [hot] at ok
    subst a
    rw [Nat.zero_add]
  | succ n ih =>
    rw [hot] at ok
    cases h : d.find? (fun p => p.1 == m.address s) with
    | none => simp [h] at ok
    | some p =>
      have atPc : p.1 = m.address s :=
        beq_iff_eq.mp (List.find?_some (p := fun p : Word × O => p.1 == m.address s) h)
      simp only [Nat.succ_add, guest, cold, ← atPc, ← rows p (List.mem_of_find?_eq_some h)]
      cases he : m.execute p.2 s with
      | none => simp [h, he] at ok
      | some v =>
        cases v with
        | inr t => simp [h, he] at ok
        | inl t => exact ih t (by simpa [h, he] using ok)

def stitched (cfg : Cfg) (code : Word → Word) (ro : Bytes) (sys : Sys)
    (opened : OpenedSlots) (d : Descriptor (Option Insn)) (n k : Nat) (s : St) : Option St :=
  if checkFutamuraSuperblock (sbpf cfg code ro sys) opened d then
    (hot (sbpf cfg code ro sys) d n s).bind fun a =>
      if a.cu ≤ cfg.budget then
        (run (remaining cfg a.cu) code ro (relative a.cu sys) k { a with cu := 0 }).map (shift a.cu)
      else none
  else none

theorem stitched_sound (cfg : Cfg) (code : Word → Word) (ro : Bytes) (sys : Sys)
    (opened : OpenedSlots) (d : Descriptor (Option Insn)) (n k : Nat) (s t : St)
    (ok : stitched cfg code ro sys opened d n k s = some t) :
    run cfg code ro sys (n+k) s = some t := by
  unfold stitched at ok
  split at ok <;> try contradiction
  rename_i cert
  obtain ⟨a, ha, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i limit
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [← sbpf_exact, hot_append _ _ (check_cost cert).2 n k s a ha, sbpf_exact]
  have h := run_shift cfg code ro sys a.cu limit k _ _ hr
  simpa [shift] using h

#assert_std_axioms exec_shift run_shift hot_append stitched_sound

/-! ### The syscalls the book serves, and its call records, across the cut

`run_shift` asks for the suffix under `relative u sys`. Here that is discharged for the machine whose runs the
sparse book proves: the served syscalls (`SbpfChipletSound.servedSys`), each a charge followed by work that
does not read the meter, and the recorded calls (`recordSys`), whose record names the units consumed when the
call starts. A record of the suffix is the whole run's with `u` added to that one word (`absolute`). So a run
of the suffix under the budget that remains, with its meter at zero, is the run of the whole budget from the
meter at `u` with every record restated: `runRec_shift`. The Rust receiver of a loop receipt restates the
records the other way and checks the suffix proof against their digest. -/

open SbpfChipletSound (servedSys isRecorded Served)

/-- A record of the suffix as the whole run counts it: `u` units were consumed before the cut. -/
def absolute (u : Word) (r : CallRecord) : CallRecord := { r with spent := u + r.spent }

theorem consume_shift {cfg : Cfg} {u : Word} (le : u ≤ cfg.budget) {s s1 : St} {cost : Word}
    (h : consume (remaining cfg u) s cost = some s1) : consume cfg (shift u s) cost = some (shift u s1) := by
  unfold consume at h ⊢
  have e : (remaining cfg u).budget.toNat = cfg.budget.toNat - u.toNat := BitVec.toNat_sub_of_le le
  have hle : u.toNat ≤ cfg.budget.toNat := BitVec.le_def.mp le
  have hb := cfg.budget.isLt
  split at h
  · rename_i room
    obtain rfl := Option.some.inj h
    have cu : (shift u s).cu.toNat = u.toNat + s.cu.toNat := by
      show (u + s.cu).toNat = _
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos (show (shift u s).cu.toNat + cost.toNat ≤ cfg.budget.toNat by omega)]
    simp only [shift, BitVec.add_assoc]
  · cases h

/-- A charge, then work that goes through whatever the meter reads. -/
theorem bind_shift {cfg : Cfg} {u : Word} (le : u ≤ cfg.budget) {s s' : St} {cost : Word} {g : St → Option St}
    (hg : ∀ s1 s2, g s1 = some s2 → g (shift u s1) = some (shift u s2))
    (h : (consume (remaining cfg u) s cost).bind g = some s') :
    (consume cfg (shift u s) cost).bind g = some (shift u s') := by
  obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  rw [consume_shift le h1]
  exact hg s1 s' h2

theorem ret0_shift (u : Word) {s s' : St} {r : Word} (h : ret0 s r = some s') :
    ret0 (shift u s) r = some (shift u s') := by
  obtain rfl := Option.some.inj h; rfl

theorem ret0_mem_shift (u : Word) {s s' : St} {r : Word} {m : Bytes} (h : ret0 { s with mem := m } r = some s') :
    ret0 { shift u s with mem := m } r = some (shift u s') := by
  obtain rfl := Option.some.inj h; rfl

theorem writeAll_remaining (cfg : Cfg) (u : Word) (cs : List Chunk) (m : Bytes) :
    writeAll (remaining cfg u) m cs = writeAll cfg m cs :=
  SbpfChipletSound.writeAll_budget cfg (cfg.budget - u) cs m

/-- The syscalls the regions serve. -/
theorem served_shift {cfg : Cfg} {sc : SysCfg} {ro : Bytes} {u : Word} (le : u ≤ cfg.budget) {h : BitVec 32} {s s' : St}
    (hs : servedSys (remaining cfg u) sc ro h s = some s') : servedSys cfg sc ro h (shift u s) = some (shift u s') := by
  by_cases hv : Served h
  case neg => simp [servedSys, hv] at hs
  have e : ∀ c : Cfg, servedSys c sc ro h = builtinSys c sc ro h := fun c => by
    funext t; simp only [servedSys, hv, ↓reduceIte]
  simp only [e] at hs ⊢
  have copy : ∀ o : Bool, sysCopy (remaining cfg u) ro o s = some s' →
      sysCopy cfg ro o (shift u s) = some (shift u s') := fun o hs => by
    refine bind_shift le (fun s1 s2 h => ?_) hs
    simp only [Option.ite_none_left_eq_some, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨hc, bs, hbs, m, hm, h⟩ := h
    exact ⟨hc, bs, hbs, m, hm, ret0_mem_shift u h⟩
  unfold Served at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [SbpfChipletSound.builtin_log64] at hs ⊢
    exact bind_shift le (fun s1 s2 h => ret0_shift u h) hs
  · simp only [SbpfChipletSound.builtin_logUnits] at hs ⊢
    exact bind_shift le (fun s1 s2 h => ret0_shift u h) hs
  · simp only [SbpfChipletSound.builtin_height] at hs ⊢
    exact bind_shift le (fun s1 s2 h => ret0_shift u h) hs
  · simp only [SbpfChipletSound.builtin_memcpy] at hs ⊢; exact copy _ hs
  · simp only [SbpfChipletSound.builtin_memmove] at hs ⊢; exact copy _ hs
  · simp only [SbpfChipletSound.builtin_memset] at hs ⊢
    refine bind_shift le (fun s1 s2 h => ?_) hs
    simp only [Option.bind_eq_some_iff] at h ⊢
    obtain ⟨m, hm, h⟩ := h
    exact ⟨m, hm, ret0_mem_shift u h⟩
  · simp only [SbpfChipletSound.builtin_memcmp] at hs ⊢
    refine bind_shift le (fun s1 s2 h => ?_) hs
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h ⊢
    obtain ⟨a, ha, b, hb, m, hm, al, h⟩ := h
    exact ⟨a, ha, b, hb, m, hm, al, ret0_mem_shift u h⟩

/-- A recorded call: the same record with the whole run's count of units. -/
theorem record_shift {cfg : Cfg} {ro : Bytes} {u : Word} (le : u ≤ cfg.budget) {r : CallRecord} {s s' : St}
    (hs : recordSys (remaining cfg u) ro r s = some s') :
    recordSys cfg ro (absolute u r) (shift u s) = some (shift u s') := by
  unfold recordSys at hs ⊢
  split at hs
  case isFalse => cases hs
  rename_i hc
  have hc' : argsOf (shift u s) = (absolute u r).args ∧ (shift u s).cu = (absolute u r).spent ∧
      (absolute u r).reads.all (holds cfg (shift u s).mem ro) = true :=
    ⟨hc.1, congrArg (u + ·) hc.2.1, hc.2.2⟩
  rw [if_pos hc']
  simp only [writeAll_remaining] at hs
  refine bind_shift le (fun s1 s2 h => ?_) hs
  simp only [Option.bind_eq_some_iff] at h ⊢
  obtain ⟨m, hm, h⟩ := h
  exact ⟨m, hm, ret0_mem_shift u h⟩

/-- The syscalls of one step. -/
theorem tape_shift {cfg : Cfg} {sc : SysCfg} {ro : Bytes} {u : Word} (le : u ≤ cfg.budget) {o : Option CallRecord}
    {h : BitVec 32} {s s' : St}
    (hs : tapeSys (remaining cfg u) ro isRecorded (servedSys (remaining cfg u) sc ro) o h s = some s') :
    tapeSys cfg ro isRecorded (servedSys cfg sc ro) (o.map (absolute u)) h (shift u s) = some (shift u s') := by
  cases hi : isRecorded h with
  | false =>
    have e : ∀ (c : Cfg) (o : Option CallRecord), tapeSys c ro isRecorded (servedSys c sc ro) o h = servedSys c sc ro h :=
      fun c o => by funext t; unfold tapeSys; rw [hi]; rfl
    rw [e] at hs ⊢
    exact served_shift le hs
  | true =>
    cases o with
    | none => unfold tapeSys at hs; rw [hi] at hs; exact absurd hs (by simp)
    | some r =>
      have e : ∀ (c : Cfg) (r : CallRecord), tapeSys c ro isRecorded (servedSys c sc ro) (some r) h =
          fun t => if r.hash = h then recordSys c ro r t else none := fun c r => by
        funext t; unfold tapeSys; rw [hi]; rfl
      rw [e] at hs
      show tapeSys cfg ro isRecorded (servedSys cfg sc ro) (some (absolute u r)) h (shift u s) = _
      rw [e]
      by_cases hr : r.hash = h
      · have hs' : recordSys (remaining cfg u) ro r s = some s' := by
          have := hs; simp only [hr, ↓reduceIte] at this; exact this
        show (if (absolute u r).hash = h then recordSys cfg ro (absolute u r) (shift u s) else none) = _
        rw [if_pos (show (absolute u r).hash = h from hr)]
        exact record_shift le hs'
      · have := hs; simp only [hr, ↓reduceIte] at this; exact absurd this (by simp)

/-- An instruction that is no syscall asks none. -/
theorem exec_sys_irrel (cfg : Cfg) (ro : Bytes) (sys sys' : Sys) {i : Insn} (s : St) (hi : ∀ h, i ≠ .callSyscall h) :
    SbpfWordSem.exec cfg ro sys i s = SbpfWordSem.exec cfg ro sys' i s := by
  cases i with
  | callSyscall k => exact absurd rfl (hi k)
  | _ => unfold SbpfWordSem.exec; rfl

/-- One step of the suffix is the step of the whole run. -/
theorem step_shift {cfg : Cfg} {sc : SysCfg} {ro : Bytes} {code : Word → Word} {u : Word} (le : u ≤ cfg.budget)
    {o : Option CallRecord} {s : St} {out : Out}
    (h : SbpfWordSem.step (remaining cfg u) code ro
      (tapeSys (remaining cfg u) ro isRecorded (servedSys (remaining cfg u) sc ro) o) s = some out) :
    SbpfWordSem.step cfg code ro (tapeSys cfg ro isRecorded (servedSys cfg sc ro) (o.map (absolute u))) (shift u s) =
      some (shiftOut u out) := by
  unfold SbpfWordSem.step at h
  split at h
  case isFalse => cases h
  rename_i hc
  obtain ⟨i, hd, hx⟩ := Option.bind_eq_some_iff.1 h
  have hd' : decode cfg.ver cfg.numSlots (shift u s).pc (code (shift u s).pc) (code ((shift u s).pc + 1#64)) = some i := hd
  have hx' : SbpfWordSem.exec (remaining cfg u) ro
      (tapeSys (remaining cfg u) ro isRecorded (servedSys (remaining cfg u) sc ro) o) i s = some out := hx
  have room : (shift u s).cu < cfg.budget ∧ (shift u s).pc < cfg.numSlots := by
    refine ⟨?_, hc.2⟩
    have hc1 : s.cu < cfg.budget - u := hc.1
    rw [BitVec.lt_def, BitVec.toNat_sub_of_le le] at hc1
    have hle : u.toNat ≤ cfg.budget.toNat := BitVec.le_def.mp le
    have hb := cfg.budget.isLt
    show u + s.cu < cfg.budget
    rw [BitVec.lt_def, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  unfold SbpfWordSem.step
  rw [if_pos room, hd']
  show SbpfWordSem.exec cfg ro (tapeSys cfg ro isRecorded (servedSys cfg sc ro) (o.map (absolute u))) i (shift u s) = _
  by_cases hi : ∃ k, i = .callSyscall k
  · obtain ⟨k, rfl⟩ := hi
    obtain ⟨t, h2, rfl⟩ := Option.map_eq_some_iff.1 (show (tapeSys (remaining cfg u) ro isRecorded
      (servedSys (remaining cfg u) sc ro) o k { s with cu := s.cu + 1#64, pc := s.pc + 1#64 }).map Out.cont = _ from hx')
    have e : ({ shift u s with cu := (shift u s).cu + 1#64, pc := (shift u s).pc + 1#64 } : St) =
        shift u { s with cu := s.cu + 1#64, pc := s.pc + 1#64 } := by
      simp only [shift, BitVec.add_assoc]
    have e2 := tape_shift le h2
    rw [← e] at e2
    exact congrArg (Option.map Out.cont) e2
  · have hi : ∀ k, i ≠ .callSyscall k := fun k e => hi ⟨k, e⟩
    have e1 := exec_shift cfg ro (tapeSys cfg ro isRecorded (servedSys cfg sc ro) (o.map (absolute u))) u i s
    rw [exec_sys_irrel (remaining cfg u) ro _
      (tapeSys (remaining cfg u) ro isRecorded (servedSys (remaining cfg u) sc ro) o) s hi, hx'] at e1
    exact e1

/-- **The suffix with its meter at zero is the rest of the whole run.** A run of the machine that the sparse
book proves, under the budget that remains after `u` units and with records counted from the cut, is the run
under the whole budget from the meter at `u`, with each record counted from the start. -/
theorem runRec_shift {cfg : Cfg} {sc : SysCfg} {ro : Bytes} {code : Word → Word} {u : Word} (le : u ≤ cfg.budget) :
    ∀ (fuel : Nat) (s t : St) (tape : List CallRecord),
      runRec (remaining cfg u) code ro isRecorded (servedSys (remaining cfg u) sc ro) fuel s tape = some t →
      runRec cfg code ro isRecorded (servedSys cfg sc ro) fuel (shift u s) (tape.map (absolute u)) =
        some (shift u t) := by
  intro fuel
  induction fuel with
  | zero => intro s t tape h; cases h
  | succ n ih =>
    intro s t tape h
    have hh : (tape.map (absolute u)).head? = tape.head?.map (absolute u) := by cases tape <;> rfl
    have ht : (tape.map (absolute u)).tail = tape.tail.map (absolute u) := by cases tape <;> rfl
    have he : (tape.map (absolute u)).isEmpty = tape.isEmpty := by cases tape <;> rfl
    unfold runRec at h ⊢
    cases hst : SbpfWordSem.step (remaining cfg u) code ro
        (tapeSys (remaining cfg u) ro isRecorded (servedSys (remaining cfg u) sc ro) tape.head?) s with
    | none => rw [hst] at h; cases h
    | some out =>
      rw [hst] at h
      rw [hh, step_shift le hst]
      cases out with
      | cont s' =>
        dsimp only at h
        show runRec cfg code ro isRecorded (servedSys cfg sc ro) n (shift u s')
          (if atRecorded (remaining cfg u) code isRecorded s then (tape.map (absolute u)).tail
            else tape.map (absolute u)) = some (shift u t)
        rw [ht]
        by_cases hrec : atRecorded (remaining cfg u) code isRecorded s = true
        · rw [if_pos hrec] at h ⊢; exact ih s' t _ h
        · rw [if_neg hrec] at h ⊢; exact ih s' t _ h
      | exit s' =>
        dsimp only at h
        split at h
        case isFalse => cases h
        rename_i hempty
        have e : s' = t := Option.some.inj h
        show (if (tape.map (absolute u)).isEmpty then some (shift u s') else none) = some (shift u t)
        rw [he, if_pos hempty, e]

/-- Steps that are not recorded calls and do not end the run: they leave the tape as it is. -/
def ahead (cfg : Cfg) (code : Word → Word) (ro : Bytes) (base : Sys) (next : Option CallRecord) : Nat → St → Option St
  | 0, s => some s
  | n + 1, s =>
    if atRecorded cfg code isRecorded s then none
    else match SbpfWordSem.step cfg code ro (tapeSys cfg ro isRecorded base next) s with
      | some (.cont s') => ahead cfg code ro base next n s'
      | _ => none

theorem ahead_append {cfg : Cfg} {code : Word → Word} {ro : Bytes} {base : Sys} {tape : List CallRecord} (k : Nat) :
    ∀ (n : Nat) (s a : St), ahead cfg code ro base tape.head? n s = some a →
      runRec cfg code ro isRecorded base (n + k) s tape = runRec cfg code ro isRecorded base k a tape := by
  intro n
  induction n with
  | zero => intro s a h; obtain rfl := Option.some.inj h; rw [Nat.zero_add]
  | succ n ih =>
    intro s a h
    unfold ahead at h
    split at h
    case isTrue => cases h
    rename_i hrec
    rw [show n + 1 + k = n + k + 1 by omega, runRec]
    cases hst : SbpfWordSem.step cfg code ro (tapeSys cfg ro isRecorded base tape.head?) s with
    | none => rw [hst] at h; cases h
    | some out =>
      rw [hst] at h
      cases out with
      | exit s' => cases h
      | cont s' =>
        dsimp only at h ⊢
        rw [if_neg hrec]
        exact ih s' a h

/-- **A prefix without recorded calls, then the suffix from a meter at zero with its own records.** The prefix
is `n` steps of the whole run that leave it at `a`. The suffix runs under what remains of the budget. Its
records, with the prefix's units added to each, are the records of the whole run. -/
theorem resumed_recorded_sound {cfg : Cfg} {sc : SysCfg} {ro : Bytes} {code : Word → Word} (n k : Nat) (s a t : St)
    (tape : List CallRecord) (le : a.cu ≤ cfg.budget)
    (pre : ahead cfg code ro (servedSys cfg sc ro) (tape.map (absolute a.cu)).head? n s = some a)
    (rest : runRec (remaining cfg a.cu) code ro isRecorded (servedSys (remaining cfg a.cu) sc ro) k
      { a with cu := 0#64 } tape = some t) :
    runRec cfg code ro isRecorded (servedSys cfg sc ro) (n + k) s (tape.map (absolute a.cu)) = some (shift a.cu t) := by
  rw [ahead_append k n s a pre]
  have h := runRec_shift le k _ _ _ rest
  simpa [shift] using h

/-! One run meets the premises of `resumed_recorded_sound` together: an addition, then a recorded call and
the exit. The record is the suffix's, made one unit after the cut. In the whole run it is made after two. -/
namespace Met

def cfg : Cfg :=
  { ver := .v3, numSlots := 3#64, textVaddr := 0x100000000#64, gaps := false, roVaddr := 0#64, roLen := 0#64,
    stackLen := 0#64, heapLen := 0#64, inputLen := 0#64, budget := 10#64 }

def sc : SysCfg :=
  { checkAligned := true, inputHostBase := 0, paramAddrRestrict := false, stackHeight := 1#64, sysvars := [],
    sha256 := fun _ => [], onCurve := fun _ => false }

def ro : Bytes := fun _ => 0#8

/-- `add64 r2, 3`, a call of `sol_get_rent_sysvar`, `exit`. -/
def code : Word → Word := fun pc =>
  if pc = 0#64 then 0x0000000300000207#64 else if pc = 1#64 then 0xbf7188f600000085#64 else 0x95#64

def start : St := { regs := fun _ => 0#64, pc := 0#64, cu := 0#64, frames := [], mem := fun _ => 0#8 }

def record : CallRecord :=
  { hash := 0xbf7188f6#32, args := [0#64, 3#64, 0#64, 0#64, 0#64], spent := 1#64, units := 5#64, reads := [],
    writes := [], r0 := 0#64 }

def mid : St := (ahead cfg code ro (servedSys cfg sc ro) ([record].map (absolute 1#64)).head? 1 start).getD start

def fin : St :=
  (runRec (remaining cfg 1#64) code ro isRecorded (servedSys (remaining cfg 1#64) sc ro) 2 { mid with cu := 0#64 }
    [record]).getD start

theorem eq_some_getD {α : Type} (o : Option α) (d : α) (h : o.isSome = true) : o = some (o.getD d) := by
  cases o with
  | none => cases h
  | some x => rfl

theorem whole : runRec cfg code ro isRecorded (servedSys cfg sc ro) 3 start [absolute 1#64 record] =
    some (shift 1#64 fin) ∧ (absolute 1#64 record).spent = 2#64 ∧ (shift 1#64 fin).cu = 8#64 := by
  have hcu : mid.cu = 1#64 := by decide +kernel
  have pre : ahead cfg code ro (servedSys cfg sc ro) ([record].map (absolute mid.cu)).head? 1 start = some mid := by
    rw [hcu]; exact eq_some_getD _ _ (by decide +kernel)
  have rest : runRec (remaining cfg mid.cu) code ro isRecorded (servedSys (remaining cfg mid.cu) sc ro) 2
      { mid with cu := 0#64 } [record] = some fin := by
    rw [hcu]; exact eq_some_getD _ _ (by decide +kernel)
  have h := resumed_recorded_sound 1 2 start mid fin [record] (by rw [hcu]; decide +kernel) pre rest
  rw [hcu] at h
  exact ⟨h, by decide +kernel, by decide +kernel⟩

end Met

#assert_std_axioms consume_shift served_shift record_shift tape_shift step_shift runRec_shift ahead_append
  resumed_recorded_sound Met.whole

end Resume
end PanZk.Zkvm.UniversalHolographicVk
