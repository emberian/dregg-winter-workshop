-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.CoReceiptFillSlabEmit
import Dsig.Tooth

/-!
# A run of the sBPF book, and the claim it answers, without saying which

A batch of a step ledger leaves a claim for each leg under a key its program does not read, as a digest; the batch's proof has the digest
of the claims' digests. A proof of the sBPF book has one digest of all it is about: program, entry state, memory before and after, result.
Whoever is shown a claim and a run learns the account and what its program did.

`linkCircuit L` says of three digests (the claims' chain before and after one more claim, and a run's root) that somebody knows an account
of a private program, and a call of it, of which both are. It is proved in hiding mode, so its receiver has the digests alone. A claim's
digest has the transaction's, which has a salt of 256 bits; a run's root has a commitment with a salt of 256 bits.

**A private program's account** has the key `appKey` of the digest of a program, and its commitment is of the words of its data
(`commit`). The program is any sBPF program that takes one account in the runtime's own serialization (`Layout.abi`): the account's address,
owner and data, then the instruction's, which begins with the address of the caller, an account with a leg in the same transaction. The first
three words of the data are the lamports, the units of the asset and the asset that the ledger's port has for the account: the leg
moves the changes of the first two.

* `linkCircuit_sound`: a satisfying trace has a call (`Call`) with `Call.Ok`: the claim is of the leg that moves the account from the commitment
  of the data before to that of the data after, and the run starts from the runtime's serialization of the one and ends in the other.
* `tooth_untouched_word_changed`, `tooth_moves_what_the_data_does_not`: a word the run did not touch is as it was, and a leg moves nothing else.
-/

namespace PanZk.Zkvm.PrivateRun

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Pool.PoolSpend (hash32Lo poolDomain)
open PanZk.Pool.CoReceiptFill (selectMaskVec selectMaskVec_sound turboShake1Block32_eq_hash32Lo)

set_option autoImplicit false

abbrev Word := BitVec 64

/-! ## Digests -/

/-- The compression function of both books: one block of 64 bytes. -/
def H (a b : List Word) : List Word := hash32Lo [] (a ++ b)

theorem H_length (a b : List Word) : (H a b).length = 4 := rfl

attribute [irreducible] H

def zero4 : List Word := List.replicate 4 0#64

def chainFrom (x : List Word) (l : List (List Word)) : List Word := l.foldl H x

/-- `chain` of the step book. -/
def chain (l : List (List Word)) : List Word := chainFrom zero4 l

/-- A chain over cells with their places and a tag: `chainT` of the sBPF book, from place `i`. -/
def cells (tag : Word) : Nat → List Word → List (Word × Word) → List Word
  | _, x, [] => x
  | i, x, c :: l => cells tag (i + 1) (H x [c.1, c.2, BitVec.ofNat 64 i, tag]) l

theorem cells_snoc (tag : Word) (c : Word × Word) : ∀ (l : List (Word × Word)) (i : Nat) (x : List Word),
    cells tag i x (l ++ [c]) = H (cells tag i x l) [c.1, c.2, BitVec.ofNat 64 (i + l.length), tag]
  | [], _, _ => rfl
  | d :: l, i, x => by
    rw [List.cons_append, cells, cells, cells_snoc tag c l, List.length_cons, show i + 1 + l.length = i + (l.length + 1) by omega]

/-! ## The layout of the input -/

/-- What is at a word of the input. -/
inductive Cell where
  | const (c : Word)
  | key (j : Nat)
  | owner (j : Nat)
  | caller (j : Nat)
  | arg (j : Nat)
  | data (j : Nat)

/-- What the circuit is made for: the version, the digests of the entry registers and of no invocation, how many words of stack and heap the
run may touch, where the input is and what it has, and how many blocks of four words the data has beyond the first. -/
structure Layout where
  ver : Word
  regs : List Word
  calls : List Word
  scratch : Nat
  base : Word
  abi : List (Word × Cell)
  args : Nat
  more : Nat

/-- A touched word: address, before, after. -/
structure Entry where
  addr : Word
  before : Word
  after : Word
  deriving DecidableEq

/-- The key of the accounts of the program with the digest `prog`. -/
def appKey (L : Layout) (prog : List Word) : List Word := H prog [0x70727673626c6b#64, L.ver, BitVec.ofNat 64 L.args, BitVec.ofNat 64 L.more]

/-- Four words at a time. -/
def quads : List Word → List (List Word)
  | a :: b :: c :: d :: l => [a, b, c, d] :: quads l
  | _ => []

/-- The commitment to an account's data. -/
def commit (data : List Word) : List Word := chain (quads data)

/-- A call of a private program, opened. -/
structure Call where
  prog : List Word
  key : List Word
  caller : List Word
  /-- The transaction's salt and exits, as one digest. -/
  head : List Word
  nonce : Word
  slot : Word
  units : Word
  bus : List Word
  args : List Word
  before : List Word
  after : List Word
  /-- What the leg moves in: lamports, and the asset's units. -/
  lam : Word
  tok : Word
  /-- The words the run touched, in the order of the run's digest. -/
  dict : List Entry

def Call.cell (L : Layout) (c : Call) (data : List Word) : Cell → Word
  | .const x => x
  | .key j => c.key.getD j 0#64
  | .owner j => (appKey L c.prog).getD j 0#64
  | .caller j => c.caller.getD j 0#64
  | .arg j => c.args.getD j 0#64
  | .data j => data.getD j 0#64

/-- The input as the runtime lays it out: each word before and after. -/
def Call.input (L : Layout) (c : Call) : List Entry :=
  L.abi.map fun x => ⟨x.1, c.cell L c.before x.2, c.cell L c.after x.2⟩

/-- `D` are the entries of `l` that were touched; the others are after as they were before. -/
inductive Shows : List Entry → List Entry → Prop where
  | nil : Shows [] []
  | hit (e : Entry) {l D : List Entry} (t : Shows l D) : Shows (e :: l) (e :: D)
  | skip {e : Entry} {l D : List Entry} (same : e.after = e.before) (t : Shows l D) : Shows (e :: l) D

/-- The digest of the transaction: of its salt and exits, the caller and the account. -/
def Call.tx (c : Call) : List Word := chain [c.head, c.caller, c.key]

/-- The digest of the claim: `legOf` of the step book. -/
def Call.claim (L : Layout) (c : Call) (inst : List Word) : List Word :=
  chain [c.tx, c.key, commit c.after, [c.lam, c.before.getD 2 0#64, c.tok, 0#64], commit c.before, appKey L c.prog, inst, [1#64, c.nonce, c.slot, 0#64]]

def domSettled : Word := 0x53425046_53544C44#64

/-- The root of the run: `rootOf` of the sBPF book, of an exit code of zero. -/
def Call.root (L : Layout) (c : Call) : List Word :=
  let pre := cells 1#64 0 zero4 (c.dict.map fun e => (e.addr, e.before))
  let post := cells 2#64 0 zero4 (c.dict.map fun e => (e.addr, e.after))
  let lo := H [domSettled, L.ver, 0#64, c.units] (c.bus.take 4)
  let hi := H [domSettled ^^^ 1#64, c.bus.getD 4 0#64, c.bus.getD 5 0#64, 0#64] lo
  H (H (H (H c.prog L.regs) (H pre post)) hi) L.calls

structure Call.Ok (L : Layout) (inst accIn accOut root : List Word) (c : Call) : Prop where
  prog : c.prog.length = 4
  key : c.key.length = 4
  caller : c.caller.length = 4
  head : c.head.length = 4
  bus : c.bus.length = 6
  args : c.args.length = L.args
  data : c.before.length = 4 * (L.more + 1) ∧ c.after.length = 4 * (L.more + 1)
  /-- The leg moves what the data says the account has more of; its asset stays. -/
  lam : c.after.getD 0 0#64 = c.before.getD 0 0#64 + c.lam
  tok : c.after.getD 1 0#64 = c.before.getD 1 0#64 + c.tok
  asset : c.after.getD 2 0#64 = c.before.getD 2 0#64
  /-- The run touched some words under the input, which were zero, and some of the input's. -/
  dict : ∃ s D, c.dict = s ++ D ∧ s.length ≤ L.scratch ∧ (∀ e ∈ s, e.addr.toNat < L.base.toNat ∧ e.before = 0#64) ∧ Shows (c.input L) D
  root : root = c.root L
  claim : accOut = H accIn (c.claim L inst)

/-! ## The circuit -/

def constW (c : Word) : SlabM WWord := do
  let x ← allocPrivWord
  assertEqConstW x c
  return x

@[simp] theorem constW_pubIoRev (c : Word) (s : SlabSt) : ((constW c).run s).2.pubIoRev = s.pubIoRev := by simp [constW]

theorem constW_sound (w : Nat → Word) (c : Word) : SlabSound w (constW c) (fun x => x.val w = c) := by
  unfold constW
  apply (allocPrivWord_sound w).step; intro x _
  apply (assertEqConstW_sound w x c).step; intro _ h
  exact SlabSound.pure w x h

/-- Four wires as a digest. -/
def four (a b c d : WWord) : WVec 4 := ⟨[a, b, c, d], rfl⟩

@[simp] theorem four_vals (w : Nat → Word) (a b c d : WWord) : (four a b c d).vals w = [a.val w, b.val w, c.val w, d.val w] := rfl

def hashW (a b : WVec 4) : SlabM (WVec 4) := turboShake1BlockW [] (a ++w b) poolDomain

@[simp] theorem hashW_pubIoRev (a b : WVec 4) (s : SlabSt) : ((hashW a b).run s).2.pubIoRev = s.pubIoRev := by simp [hashW]

theorem hashW_sound (w : Nat → Word) (a b : WVec 4) : SlabSound w (hashW a b) (fun o => o.vals w = H (a.vals w) (b.vals w)) := by
  refine (turboShake1BlockW_sound w [] (a ++w b) poolDomain).weaken fun o h => ?_
  simpa [turboShake1Block32_eq_hash32Lo, H] using h

def chainW : WVec 4 → List (WVec 4) → SlabM (WVec 4)
  | x, [] => pure x
  | x, y :: l => do
    let z ← hashW x y
    chainW z l

@[simp] theorem chainW_pubIoRev : ∀ (l : List (WVec 4)) (x : WVec 4) (s : SlabSt), ((chainW x l).run s).2.pubIoRev = s.pubIoRev
  | [], _, _ => rfl
  | y :: l, x, s => by simp [chainW, chainW_pubIoRev l]

theorem chainW_sound (w : Nat → Word) : ∀ (l : List (WVec 4)) (x : WVec 4),
    SlabSound w (chainW x l) (fun o => o.vals w = chainFrom (x.vals w) (l.map (·.vals w)))
  | [], x => SlabSound.pure w x rfl
  | y :: l, x => by
    unfold chainW
    apply (hashW_sound w x y).step; intro z hz
    refine (chainW_sound w l z).weaken fun o h => ?_
    rw [h, hz]; rfl

/-- `a + d` is `b`, in 64 bits. -/
def changeW (a b : WWord) : SlabM WWord := do
  let d ← allocPrivWord
  let c ← allocPrivWord
  emitRows [carryRow a.lin d.lin SlabLin.zero c.idx, SlabAndRow.eqLin ((a.lin.xor d.lin).xor ((sl1 c.idx).xor SlabLin.zero)) b.lin]
  return d

@[simp] theorem changeW_pubIoRev (a b : WWord) (s : SlabSt) : ((changeW a b).run s).2.pubIoRev = s.pubIoRev := by simp [changeW]

theorem changeW_sound (w : Nat → Word) (a b : WWord) : SlabSound w (changeW a b) (fun d => b.val w = a.val w + d.val w) := by
  unfold changeW
  apply (allocPrivWord_sound w).step; intro d _
  apply (allocPrivWord_sound w).step; intro c _
  apply (emitRows_sound w _).step; intro _ rows
  apply SlabSound.pure
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at rows
  obtain ⟨r₁, r₂⟩ := rows
  have s := (carryRow_spec (by rw [eval_zero]; exact zero_bits) r₁).2
  rw [eqLin_sat_iff] at r₂
  simp only [eval_xor, eval_sl1, eval_zero, WWord.eval_lin] at r₂ s
  rw [r₂] at s
  apply BitVec.eq_of_toNat_eq
  rw [s, BitVec.toNat_add]; rfl

structure Consts where
  zero : WWord
  one : WWord
  two : WWord
  base : WWord

structure Dict where
  pre : WVec 4
  post : WVec 4
  count : WWord

/-- One word that may have been touched. -/
def touchM (k : Consts) (addr before after : WWord) (t : Dict) : SlabM Dict := do
  let hit ← allocPrivWord
  assertBoolW hit
  emitRow ⟨hit.lin.not, after.lin.xor before.lin, SlabLin.zero⟩
  let p ← hashW t.pre (four addr before t.count k.one)
  let q ← hashW t.post (four addr after t.count k.two)
  let pre ← selectMaskVec hit p t.pre
  let post ← selectMaskVec hit q t.post
  let more ← selectMaskW hit k.one k.zero
  let count ← addNoOverflowW t.count more
  return { pre, post, count }

@[simp] theorem touchM_pubIoRev (k : Consts) (a b c : WWord) (t : Dict) (s : SlabSt) : ((touchM k a b c t).run s).2.pubIoRev = s.pubIoRev := by
  simp [touchM]

/-- The digests are of the entries `D`. -/
structure Dict.Are (w : Nat → Word) (t : Dict) (D : List Entry) : Prop where
  pre : t.pre.vals w = cells 1#64 0 zero4 (D.map fun e => (e.addr, e.before))
  post : t.post.vals w = cells 2#64 0 zero4 (D.map fun e => (e.addr, e.after))
  count : (t.count.val w).toNat = D.length

structure Consts.Are (k : Consts) (w : Nat → Word) (base : Word) : Prop where
  zero : k.zero.val w = 0#64
  one : k.one.val w = 1#64
  two : k.two.val w = 2#64
  base : k.base.val w = base

theorem touchM_sound (w : Nat → Word) {base : Word} {k : Consts} (hk : k.Are w base) (addr before after : WWord) {t : Dict} {D : List Entry}
    (ht : t.Are w D) : SlabSound w (touchM k addr before after t) (fun t' =>
      t'.Are w (D ++ [⟨addr.val w, before.val w, after.val w⟩]) ∨ (after.val w = before.val w ∧ t'.Are w D)) := by
  unfold touchM
  apply (allocPrivWord_sound w).step; intro hit _
  apply (assertBoolW_sound w hit).step; intro _ hb
  apply (emitRow_sound w _).step; intro _ same
  apply (hashW_sound w _ _).step; intro p hp
  apply (hashW_sound w _ _).step; intro q hq
  apply (selectMaskVec_sound w hit p t.pre).step; intro pre ⟨p₁, p₀⟩
  apply (selectMaskVec_sound w hit q t.post).step; intro post ⟨q₁, q₀⟩
  apply (selectMaskW_sound w hit k.one k.zero).step; intro more ⟨_, m₁, m₀⟩
  apply (addNoOverflowW_sound w t.count more).step; intro count hc
  apply SlabSound.pure
  rw [andZero_sat_iff] at same
  simp only [eval_not, eval_xor, WWord.eval_lin] at same
  have cnt : t.count.val w = BitVec.ofNat 64 D.length := by rw [← ht.count]; simp
  rcases hb with h | h
  · refine .inr ⟨?_, ⟨(p₀ h).trans ht.pre, (q₀ h).trans ht.post, ?_⟩⟩
    · rw [h, BitVec.not_zero, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at same; exact same
    · rw [← hc, m₀ h, hk.zero, ht.count]; rfl
  · refine .inl ⟨?_, ?_, ?_⟩
    · show pre.vals w = _
      rw [p₁ h, hp, ht.pre, four_vals, hk.one, cnt, List.map_append, List.map_cons, List.map_nil, cells_snoc, Nat.zero_add, List.length_map]
    · show post.vals w = _
      rw [q₁ h, hq, ht.post, four_vals, hk.two, cnt, List.map_append, List.map_cons, List.map_nil, cells_snoc, Nat.zero_add, List.length_map]
    · show (count.val w).toNat = _
      rw [← hc, m₁ h, hk.one, ht.count, List.length_append]; rfl

/-- Words of the stack and the heap, zero before the run. -/
def scratchM (k : Consts) : Nat → Dict → SlabM Dict
  | 0, t => pure t
  | n + 1, t => do
    let addr ← allocPrivWord
    let after ← allocPrivWord
    assertLtW addr k.base
    let t' ← touchM k addr k.zero after t
    scratchM k n t'

theorem scratchM_pubIoRev (k : Consts) : ∀ (n : Nat) (t : Dict) (s : SlabSt), ((scratchM k n t).run s).2.pubIoRev = s.pubIoRev
  | 0, _, _ => rfl
  | n + 1, t, s => by simp only [scratchM, SlabM.run_bind, scratchM_pubIoRev k n]; simp

theorem scratchM_sound (w : Nat → Word) {base : Word} {k : Consts} (hk : k.Are w base) : ∀ (n : Nat) {t : Dict} {D : List Entry}, t.Are w D →
    SlabSound w (scratchM k n t) (fun t' => ∃ s : List Entry, t'.Are w (D ++ s) ∧ s.length ≤ n ∧
      ∀ e ∈ s, e.addr.toNat < base.toNat ∧ e.before = 0#64)
  | 0, t, D, ht => SlabSound.pure w t ⟨[], by simpa using ht, Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | n + 1, t, D, ht => by
    unfold scratchM
    apply (allocPrivWord_sound w).step; intro addr _
    apply (allocPrivWord_sound w).step; intro after _
    apply (assertLtW_sound w addr k.base).step; intro _ lt
    rw [hk.base] at lt
    apply (touchM_sound w hk addr k.zero after ht).step
    intro t' h
    rcases h with h | ⟨_, h⟩
    · refine (scratchM_sound w hk n h).weaken fun t'' ⟨s, a, l, b⟩ => ⟨_ :: s, by simpa using a, by simp only [List.length_cons]; omega, ?_⟩
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨lt, hk.zero⟩
      · exact b e he
    · exact (scratchM_sound w hk n h).weaken fun t'' ⟨s, a, l, b⟩ => ⟨s, a, by omega, b⟩

/-- The wires a cell may be of. -/
structure Env where
  key : WVec 4
  owner : WVec 4
  caller : WVec 4
  args : List WWord
  before : List WWord
  after : List WWord

/-- A cell's wires, before and after. -/
def cellM (k : Consts) (v : Env) : Cell → SlabM (WWord × WWord)
  | .const c => do
    let x ← constW c
    return (x, x)
  | .key j => pure (v.key.words.getD j k.zero, v.key.words.getD j k.zero)
  | .owner j => pure (v.owner.words.getD j k.zero, v.owner.words.getD j k.zero)
  | .caller j => pure (v.caller.words.getD j k.zero, v.caller.words.getD j k.zero)
  | .arg j => pure (v.args.getD j k.zero, v.args.getD j k.zero)
  | .data j => pure (v.before.getD j k.zero, v.after.getD j k.zero)

@[simp] theorem cellM_pubIoRev (k : Consts) (v : Env) (c : Cell) (s : SlabSt) : ((cellM k v c).run s).2.pubIoRev = s.pubIoRev := by
  cases c <;> simp [cellM]

def inputM (k : Consts) (v : Env) : List (Word × Cell) → Dict → SlabM Dict
  | [], t => pure t
  | (a, c) :: l, t => do
    let addr ← constW a
    let x ← cellM k v c
    let t' ← touchM k addr x.1 x.2 t
    inputM k v l t'

theorem inputM_pubIoRev (k : Consts) (v : Env) : ∀ (l : List (Word × Cell)) (t : Dict) (s : SlabSt), ((inputM k v l t).run s).2.pubIoRev = s.pubIoRev
  | [], _, _ => rfl
  | (a, c) :: l, t, s => by simp only [inputM, SlabM.run_bind, inputM_pubIoRev k v l]; simp

def vals (w : Nat → Word) (l : List WWord) : List Word := l.map (·.val w)

theorem getD_val (w : Nat → Word) {z : WWord} (hz : z.val w = 0#64) : ∀ (l : List WWord) (j : Nat), (l.getD j z).val w = (vals w l).getD j 0#64
  | [], j => by simpa [vals] using hz
  | x :: l, 0 => rfl
  | x :: l, j + 1 => by simpa [vals] using getD_val w hz l j

/-- What the wires are, for a call. -/
structure Env.Are (v : Env) (w : Nat → Word) (L : Layout) (c : Call) : Prop where
  key : v.key.vals w = c.key
  owner : v.owner.vals w = appKey L c.prog
  caller : v.caller.vals w = c.caller
  args : vals w v.args = c.args
  before : vals w v.before = c.before
  after : vals w v.after = c.after

theorem cellM_sound (w : Nat → Word) {base : Word} {k : Consts} (hk : k.Are w base) {v : Env} {L : Layout} {c : Call} (hv : v.Are w L c) (x : Cell) :
    SlabSound w (cellM k v x) (fun y => y.1.val w = c.cell L c.before x ∧ y.2.val w = c.cell L c.after x) := by
  have g := getD_val w hk.zero
  cases x with
  | const a =>
    unfold cellM
    apply (constW_sound w a).step; intro y hy
    exact SlabSound.pure w _ ⟨hy, hy⟩
  | key j => exact SlabSound.pure w _ (by simp only [Call.cell, g]; rw [← hv.key]; exact ⟨rfl, rfl⟩)
  | owner j => exact SlabSound.pure w _ (by simp only [Call.cell, g]; rw [← hv.owner]; exact ⟨rfl, rfl⟩)
  | caller j => exact SlabSound.pure w _ (by simp only [Call.cell, g]; rw [← hv.caller]; exact ⟨rfl, rfl⟩)
  | arg j => exact SlabSound.pure w _ (by simp only [Call.cell, g]; rw [hv.args]; exact ⟨rfl, rfl⟩)
  | data j => exact SlabSound.pure w _ (by simp only [Call.cell, g]; rw [hv.before, hv.after]; exact ⟨rfl, rfl⟩)

theorem inputM_sound (w : Nat → Word) {base : Word} {k : Consts} (hk : k.Are w base) {v : Env} {L : Layout} {c : Call} (hv : v.Are w L c) :
    ∀ (l : List (Word × Cell)) {t : Dict} {D : List Entry}, t.Are w D → SlabSound w (inputM k v l t) (fun t' => ∃ E : List Entry,
      t'.Are w (D ++ E) ∧ Shows (l.map fun x => ⟨x.1, c.cell L c.before x.2, c.cell L c.after x.2⟩) E)
  | [], t, D, ht => SlabSound.pure w t ⟨[], by simpa using ht, .nil⟩
  | (a, x) :: l, t, D, ht => by
    unfold inputM
    apply (constW_sound w a).step; intro addr ha
    apply (cellM_sound w hk hv x).step; intro y ⟨y₁, y₂⟩
    apply (touchM_sound w hk addr y.1 y.2 ht).step
    intro t' h
    rw [ha, y₁, y₂] at h
    rcases h with h | ⟨same, h⟩
    · exact (inputM_sound w hk hv l h).weaken fun t'' ⟨E, e, s⟩ => ⟨_ :: E, by simpa using e, .hit _ s⟩
    · exact (inputM_sound w hk hv l h).weaken fun t'' ⟨E, e, s⟩ => ⟨E, e, .skip same s⟩

/-- `n` digests' worth of wires. -/
def blocksM : Nat → SlabM (List (WVec 4))
  | 0 => pure []
  | n + 1 => do
    let x ← allocPrivVec 4
    let l ← blocksM n
    return x :: l

@[simp] theorem blocksM_pubIoRev : ∀ (n : Nat) (s : SlabSt), ((blocksM n).run s).2.pubIoRev = s.pubIoRev
  | 0, _ => rfl
  | n + 1, s => by simp [blocksM, blocksM_pubIoRev n]

theorem blocksM_sound (w : Nat → Word) : ∀ n : Nat, SlabSound w (blocksM n) (fun l => l.length = n)
  | 0 => SlabSound.pure w _ rfl
  | n + 1 => by
    unfold blocksM
    apply (allocPrivVec_sound w 4).step; intro x _
    apply (blocksM_sound w n).step; intro l h
    exact SlabSound.pure w _ (by simp [h])

/-- The wires of blocks. -/
def wires (l : List (WVec 4)) : List WWord := l.flatMap WVec.words

theorem quads_wires (w : Nat → Word) : ∀ l : List (WVec 4), quads (vals w (wires l)) = l.map (·.vals w)
  | [] => rfl
  | ⟨x, h⟩ :: l => by
    match x, h with
    | [a, b, c, d], _ =>
      have := quads_wires w l
      simp only [wires, vals, List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, quads] at this ⊢
      rw [this]; rfl

theorem wires_length (w : Nat → Word) : ∀ l : List (WVec 4), (vals w (wires l)).length = 4 * l.length
  | [] => rfl
  | x :: l => by
    have := wires_length w l
    simp only [wires, vals, List.flatMap_cons, List.map_append, List.length_append, List.length_map, x.len_eq, List.length_cons] at this ⊢
    omega

structure PubWires where
  inst : WVec 4
  accIn : WVec 4
  accOut : WVec 4
  root : WVec 4

def PubWires.words (p : PubWires) (w : Nat → Word) : List Word := p.inst.vals w ++ p.accIn.vals w ++ p.accOut.vals w ++ p.root.vals w

def allocPub : SlabM PubWires := do
  let inst ← allocPubVec 4
  let accIn ← allocPubVec 4
  let accOut ← allocPubVec 4
  let root ← allocPubVec 4
  return { inst, accIn, accOut, root }

def constsM (l : List Word) : SlabM (WVec 4) := do
  let a ← constW (l.getD 0 0#64)
  let b ← constW (l.getD 1 0#64)
  let c ← constW (l.getD 2 0#64)
  let d ← constW (l.getD 3 0#64)
  return four a b c d

@[simp] theorem constsM_pubIoRev (l : List Word) (s : SlabSt) : ((constsM l).run s).2.pubIoRev = s.pubIoRev := by simp [constsM]

theorem constsM_sound (w : Nat → Word) {l : List Word} (h : l.length = 4) : SlabSound w (constsM l) (fun x => x.vals w = l) := by
  match l, h with
  | [a, b, c, d], _ =>
    unfold constsM
    apply (constW_sound w _).step; intro x₁ h₁
    apply (constW_sound w _).step; intro x₂ h₂
    apply (constW_sound w _).step; intro x₃ h₃
    apply (constW_sound w _).step; intro x₄ h₄
    refine SlabSound.pure w _ ?_
    rw [four_vals, h₁, h₂, h₃, h₄]; rfl

def bodyM (L : Layout) (p : PubWires) : SlabM Unit := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let base ← constW L.base
  let k : Consts := { zero, one, two, base }
  let none4 := four zero zero zero zero
  let prog ← allocPrivVec 4
  let key ← allocPrivVec 4
  let caller ← allocPrivVec 4
  let head ← allocPrivVec 4
  let nonce ← allocPrivWord
  let slot ← allocPrivWord
  let units ← allocPrivWord
  let bus ← allocPrivVec 4
  let bus₄ ← allocPrivWord
  let bus₅ ← allocPrivWord
  let args ← allocPrivVec L.args
  let before ← blocksM (L.more + 1)
  let after ← blocksM (L.more + 1)
  -- The account's key.
  let shape ← constsM [0x70727673626c6b#64, L.ver, BitVec.ofNat 64 L.args, BitVec.ofNat 64 L.more]
  let owner ← hashW prog shape
  -- What the leg moves.
  let x := wires before
  let y := wires after
  let lam ← changeW (x.getD 0 zero) (y.getD 0 zero)
  let tok ← changeW (x.getD 1 zero) (y.getD 1 zero)
  assertEqW (y.getD 2 zero) (x.getD 2 zero)
  -- The run.
  let d₀ ← scratchM k L.scratch { pre := none4, post := none4, count := zero }
  let d ← inputM k { key, owner, caller, args := args.words, before := x, after := y } L.abi d₀
  let regs ← constsM L.regs
  let calls ← constsM L.calls
  let ver ← constW L.ver
  let dom ← constW domSettled
  let dom' ← constW (domSettled ^^^ 1#64)
  let pr ← hashW prog regs
  let ram ← hashW d.pre d.post
  let left ← hashW pr ram
  let lo ← hashW (four dom ver zero units) bus
  let hi ← hashW (four dom' bus₄ bus₅ zero) lo
  let run ← hashW left hi
  let root ← hashW run calls
  assertEqVec p.root root
  -- The claim.
  let tx ← chainW none4 [head, caller, key]
  let was ← chainW none4 before
  let now ← chainW none4 after
  let claim ← chainW none4 [tx, key, now, four lam (x.getD 2 zero) tok zero, was, owner, p.inst, four one nonce slot zero]
  let acc ← hashW p.accIn claim
  assertEqVec p.accOut acc

def linkM (L : Layout) : SlabM PubWires := do
  let p ← allocPub
  bodyM L p
  return p

/-- The circuit. -/
def linkCircuit (L : Layout) : SlabCircuit := SlabM.build (linkM L)

/-- It has no public word. -/
def Quiet {α : Type} (m : SlabM α) : Prop := ∀ s : SlabSt, (m.run s).2.pubIoRev = s.pubIoRev

theorem Quiet.bind {α β : Type} {m : SlabM α} {k : α → SlabM β} (hm : Quiet m) (hk : ∀ a, Quiet (k a)) : Quiet (m >>= k) := fun s => by
  rw [SlabM.run_bind]; exact (hk _ _).trans (hm s)

theorem bodyM_pubIoRev (L : Layout) (p : PubWires) : Quiet (bodyM L p) := by
  unfold bodyM
  repeat refine Quiet.bind (fun s => by first | exact scratchM_pubIoRev _ _ _ s | exact inputM_pubIoRev _ _ _ _ s | simp) fun _ => ?_
  exact fun s => by simp

/-- The digests of the layout are digests. -/
structure Layout.Shaped (L : Layout) : Prop where
  regs : L.regs.length = 4
  calls : L.calls.length = 4

theorem bodyM_sound (w : Nat → Word) {L : Layout} (hL : L.Shaped) (p : PubWires) :
    SlabSound w (bodyM L p) (fun _ => ∃ c : Call, c.Ok L (p.inst.vals w) (p.accIn.vals w) (p.accOut.vals w) (p.root.vals w)) := by
  unfold bodyM
  apply (constW_sound w _).step; intro zero hz
  apply (constW_sound w _).step; intro one h1
  apply (constW_sound w _).step; intro two h2
  apply (constW_sound w _).step; intro base hb
  apply (allocPrivVec_sound w 4).step; intro prog _
  apply (allocPrivVec_sound w 4).step; intro key _
  apply (allocPrivVec_sound w 4).step; intro caller _
  apply (allocPrivVec_sound w 4).step; intro head _
  apply (allocPrivWord_sound w).step; intro nonce _
  apply (allocPrivWord_sound w).step; intro slot _
  apply (allocPrivWord_sound w).step; intro units _
  apply (allocPrivVec_sound w 4).step; intro bus _
  apply (allocPrivWord_sound w).step; intro bus₄ _
  apply (allocPrivWord_sound w).step; intro bus₅ _
  apply (allocPrivVec_sound w L.args).step; intro args _
  apply (blocksM_sound w (L.more + 1)).step; intro before lb
  apply (blocksM_sound w (L.more + 1)).step; intro after la
  apply (constsM_sound w (l := [0x70727673626c6b#64, L.ver, BitVec.ofNat 64 L.args, BitVec.ofNat 64 L.more]) rfl).step; intro shape hs
  apply (hashW_sound w prog shape).step; intro owner ho
  apply (changeW_sound w _ _).step; intro lam hlam
  apply (changeW_sound w _ _).step; intro tok htok
  apply (assertEqW_sound w _ _).step; intro _ has
  have hk : Consts.Are ⟨zero, one, two, base⟩ w L.base := ⟨hz, h1, h2, hb⟩
  have z4 : (four zero zero zero zero).vals w = zero4 := by rw [four_vals, hz]; rfl
  apply (scratchM_sound w hk L.scratch (t := ⟨four zero zero zero zero, four zero zero zero zero, zero⟩) (D := []) ⟨z4, z4, by rw [hz]; rfl⟩).step
  intro d₀ ⟨s, hd₀, ls, bs⟩
  let c₀ : Call := ⟨prog.vals w, key.vals w, caller.vals w, head.vals w, nonce.val w, slot.val w, units.val w,
    bus.vals w ++ [bus₄.val w, bus₅.val w], args.vals w, vals w (wires before), vals w (wires after), lam.val w, tok.val w, []⟩
  rw [hs] at ho
  have hv : Env.Are ⟨key, owner, caller, args.words, wires before, wires after⟩ w L c₀ := ⟨rfl, ho, rfl, rfl, rfl, rfl⟩
  apply (inputM_sound w hk hv L.abi hd₀).step
  intro d ⟨E, hd, shows_⟩
  apply (constsM_sound w hL.regs).step; intro regs hr
  apply (constsM_sound w hL.calls).step; intro calls hc
  apply (constW_sound w _).step; intro ver hver
  apply (constW_sound w _).step; intro dom hdom
  apply (constW_sound w _).step; intro dom' hdom'
  apply (hashW_sound w _ _).step; intro pr e₁
  apply (hashW_sound w _ _).step; intro ram e₂
  apply (hashW_sound w _ _).step; intro left e₃
  apply (hashW_sound w _ _).step; intro lo e₄
  apply (hashW_sound w _ _).step; intro hi e₅
  apply (hashW_sound w _ _).step; intro run e₆
  apply (hashW_sound w _ _).step; intro root e₇
  apply (assertEqVec_sound w _ _).step; intro _ e₈
  apply (chainW_sound w _ _).step; intro tx t₁
  apply (chainW_sound w _ _).step; intro was t₂
  apply (chainW_sound w _ _).step; intro now t₃
  apply (chainW_sound w _ _).step; intro claim t₄
  apply (hashW_sound w _ _).step; intro acc t₅
  refine (assertEqVec_sound w _ _).weaken fun _ t₆ => ?_
  have g := getD_val w hz
  rw [g, g] at hlam htok has
  refine ⟨{ c₀ with dict := s ++ E }, ⟨prog.vals_length w, key.vals_length w, caller.vals_length w, head.vals_length w,
    by simp [c₀, WVec.vals_length], args.vals_length w,
    ⟨by rw [← lb]; exact wires_length w before, by rw [← la]; exact wires_length w after⟩, hlam, htok, has,
    ⟨s, E, rfl, ls, bs, shows_⟩, ?_, ?_⟩⟩
  · -- The run's root.
    have b4 : (bus.vals w ++ [bus₄.val w, bus₅.val w]).take 4 = bus.vals w := List.take_left' (bus.vals_length w)
    have b₄ : (bus.vals w ++ [bus₄.val w, bus₅.val w]).getD 4 0#64 = bus₄.val w := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [bus.vals_length w]; exact Nat.le_refl _), bus.vals_length w]; rfl
    have b₅ : (bus.vals w ++ [bus₄.val w, bus₅.val w]).getD 5 0#64 = bus₅.val w := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [bus.vals_length w]; decide), bus.vals_length w]; rfl
    simp only [List.nil_append] at hd
    rw [e₈, e₇, e₆, e₃, e₁, e₂, e₅, e₄, hr, hc, hd.pre, hd.post, four_vals, four_vals, hdom, hdom', hver, hz]
    simp only [Call.root, c₀, b4, b₄, b₅]
  · -- The claim.
    rw [t₆, t₅, t₄]
    simp only [List.map_cons, List.map_nil, four_vals, z4, t₁, t₂, t₃, h1, hz, g, ho]
    simp only [Call.claim, Call.tx, commit, chain, quads_wires, c₀, appKey]

theorem linkM_sound (w : Nat → Word) {L : Layout} (hL : L.Shaped) : SlabSoundPub w (linkM L) (fun p => p.words w)
    (fun p => ∃ c : Call, c.Ok L (p.inst.vals w) (p.accIn.vals w) (p.accOut.vals w) (p.root.vals w)) := by
  unfold linkM
  refine SlabSoundPub.then_priv (pub₁ := fun p => p.words w) (P := fun _ => True) ⟨fun s => ?_, ⟨fun _ _ => trivial⟩⟩ ?_ ?_ ?_
  · simp [allocPub, allocPubVec, PubWires.words, List.append_assoc]
  · intro p s; simp only [SlabM.run_bind, SlabM.run_pure]; exact bodyM_pubIoRev L p s
  · intro p s; rfl
  · intro p _
    apply (bodyM_sound w hL p).step; intro _ h
    exact SlabSound.pure w p h

/-- **A satisfying trace knows a call.** The public words are the instance, the chain of claims before and after, and the run's root. No hash is
assumed anything of. -/
theorem linkCircuit_sound {L : Layout} (hL : L.Shaped) {inst accIn accOut root : List Word} (h₁ : inst.length = 4) (h₂ : accIn.length = 4)
    (h₃ : accOut.length = 4) {w : Nat → Word} (sat : (linkCircuit L).Sat (inst ++ accIn ++ accOut ++ root) w) :
    ∃ c : Call, c.Ok L inst accIn accOut root := by
  obtain ⟨hio, c, ok⟩ := SlabM.run_sound (linkM_sound w hL) sat
  generalize ((linkM L).run SlabSt.empty).1 = p at hio ok
  simp only [PubWires.words] at hio
  obtain ⟨hio, e₄⟩ := List.append_inj hio (by simp [h₁, h₂, h₃, WVec.vals_length])
  obtain ⟨hio, e₃⟩ := List.append_inj hio (by simp [h₁, h₂, WVec.vals_length])
  obtain ⟨e₁, e₂⟩ := List.append_inj hio (by simp [h₁, WVec.vals_length])
  rw [e₁, e₂, e₃, e₄]
  exact ⟨c, ok⟩

/-! ## What a call says of the account's data -/

/-- Every word of the input is, after the run, what the run's digest says, or what it was. -/
theorem Shows.after {l D : List Entry} (h : Shows l D) : ∀ e ∈ l, e ∈ D ∨ e.after = e.before := by
  induction h with
  | nil => intro e h; cases h
  | hit e _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl List.mem_cons_self
    · exact (ih x hx).imp (List.mem_cons_of_mem _) id
  | skip same _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr same
    · exact ih x hx

/-- Every touched word is one of the input's, as it was before. -/
theorem Shows.sub {l D : List Entry} (h : Shows l D) : ∀ e ∈ D, e ∈ l := by
  induction h with
  | nil => intro e h; cases h
  | hit e _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih x hx)
  | skip _ _ ih => exact fun x hx => List.mem_cons_of_mem _ (ih x hx)

/-- A word that the run's digest does not have is after the run what it was: no call has data that changes there. -/
#tooth tooth_untouched_word_changed : ∀ {L : Layout} {inst a b r : List Word} {c : Call}, c.Ok L inst a b r → ∀ {x : Word} {j : Nat},
    (x, Cell.data j) ∈ L.abi → (∀ e ∈ c.dict, e.addr ≠ x) → c.after.getD j 0#64 = c.before.getD j 0#64 := by
  intro L inst a b r c ok x j mem out
  obtain ⟨s, D, e, _, _, sh⟩ := ok.dict
  rcases sh.after ⟨x, c.before.getD j 0#64, c.after.getD j 0#64⟩ (List.mem_map.2 ⟨_, mem, rfl⟩) with h | h
  · exact absurd rfl (out _ (by rw [e]; exact List.mem_append_right _ h))
  · exact h

/-- A leg that moves something where the data's balances do not change is of no call. -/
#tooth tooth_moves_what_the_data_does_not : ∀ {L : Layout} {inst a b r : List Word} {c : Call},
    c.after.getD 0 0#64 = c.before.getD 0 0#64 → c.lam ≠ 0#64 → ¬ c.Ok L inst a b r := by
  intro L inst a b r c same ne ok
  have h := ok.lam
  rw [same] at h
  exact ne (by have := congrArg (· - c.before.getD 0 0#64) h; simpa [BitVec.add_comm, BitVec.add_sub_cancel] using this.symm)

/-! ## The layout of one account -/

def inputBase : Word := 0x400000000#64

/-- The digest of the entry registers `r1 .. r10`, the lengths of the stack, the heap and the input, and the depth: `regsDigest` of the sBPF book. -/
def regsOf (H : List Word → List Word → List Word) (r1 r10 stack heap input : Word) : List Word :=
  H (H (H [0x53425046_52454753#64, r1, 0#64, 0#64] [0#64, 0#64, 0#64, 0#64]) [0#64, 0#64, r10, 0#64]) [stack, heap, input, 1#64]

/-- The digest of no invocation: `transcript` of the sBPF book, of no record. -/
def noCalls (H : List Word → List Word → List Word) : List Word :=
  let dom : List Word := [0x53425046_43414C4C#64, 0#64, 0#64, 0#64]
  H (H dom [0#64, 0#64, 0#64, 1#64]) [1#64, 0x53425046_43414C4C#64, 0#64, 0#64]

/-- **The runtime's input for one writable account and an instruction** (`Svm.Spec.Runtime.Serialize`, one buffer): `4 (more + 1)` words of
data, and instruction data of the caller's address and `args` words. The 10,240 bytes an account may grow by are not among the words a run may touch. -/
def oneAccount (args more : Nat) : List (Word × Cell) :=
  let data := 4 * (more + 1)
  let at_ := fun n : Nat => inputBase + BitVec.ofNat 64 n
  let four := fun (b : Nat) (f : Nat → Cell) => (List.range 4).map fun j => (at_ (b + 8 * j), f j)
  let end_ := 96 + 8 * data + 10240
  [(at_ 0, .const 1#64), (at_ 8, .const 0x100ff#64)] ++ four 16 .key ++ four 48 .owner ++
    [(at_ 80, .const 0#64), (at_ 88, .const (BitVec.ofNat 64 (8 * data)))] ++ ((List.range data).map fun j => (at_ (96 + 8 * j), .data j)) ++
    [(at_ end_, .const (BitVec.allOnes 64)), (at_ (end_ + 8), .const (BitVec.ofNat 64 (8 * (4 + args))))] ++ four (end_ + 16) .caller ++
    ((List.range args).map fun j => (at_ (end_ + 48 + 8 * j), .arg j)) ++ four (end_ + 48 + 8 * args) .owner

/-- sBPF v3, a stack of 64 frames and a heap of 32 KiB. The emitter evaluates it with a compiled hash in the place of `H`. -/
def layoutWith (H : List Word → List Word → List Word) (args more : Nat) : Layout where
  ver := 3#64
  regs := regsOf H inputBase 0x200001000#64 0x40000#64 0x8000#64 (BitVec.ofNat 64 (96 + 32 * (more + 1) + 10240 + 48 + 8 * args + 32))
  calls := noCalls H
  scratch := 4
  base := inputBase
  abi := oneAccount args more
  args
  more

def layout : Nat → Nat → Layout := layoutWith H

theorem layout_shaped (args more : Nat) : (layout args more).Shaped := ⟨H_length _ _, H_length _ _⟩

#assert_std_axioms cells_snoc hashW_sound chainW_sound changeW_sound touchM_sound scratchM_sound inputM_sound bodyM_sound linkCircuit_sound
  Shows.after Shows.sub tooth_untouched_word_changed tooth_moves_what_the_data_does_not

end PanZk.Zkvm.PrivateRun
