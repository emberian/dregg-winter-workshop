-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Leaves
import SolanaLift.Vault.Bystanders

/-!
# The turns of the queue write their records, and of the vault what the port does not have

`RESOLVE` takes as many records as it is given, and rewrites each: it is no longer sealed, and has its link. Its loop is gone through round by round (`entry_turned`), each a run on symbols in which the record is
a region of its own; it has the tag of an entry, which the vault has not. Of each it writes the kind, the digest and the chain (`turnedAt`), and it is this program's, at the address of an entry (`Turned`).
`resolve_turns` is all that it writes; so the vault's account is the port that it was (`resolve_leaves`).
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Life SealedQueue

set_option autoImplicit false

section
variable {S : Runtime} {g0 g g' m m' : GuestMem} {c D l : Nat} {A L : Nat → Nat}

/-- A run from any memory of which some words are known, and some facts, with regions wherever they are. -/
theorem sweep_logged (T : Tidy' S) (Y : SystemDoes S) (F : Flat m) {base ext : Nat → Nat} {U : List Nat} (Ly : Lay base ext U) (gd : Ground ⟨base, ext, fun _ => 0, m⟩ U) {ws : List (Nat × V)}
    (hp : ∀ x ∈ ws, heap ≤ x.1 ∧ x.2.before 0 = true ∧ Says m .b8 x.1 (x.2.val ⟨base, ext, fun _ => 0, m⟩)) {fs : List (List Fact)} (hf : ∀ c ∈ fs, ∃ f ∈ c, f.holds ⟨base, ext, fun _ => 0, m⟩)
    (sf : ∀ c ∈ fs, ∀ f ∈ c, f.a.before 0 = true ∧ f.b.before 0 = true) {J : List Join} {n : Nat} {ss : List Stm} {outs : List Trail} (e : sweep U J n ⟨⟨{ words ws with facts := fs }, [], ss⟩, []⟩ = some outs)
    (r : Runs S statements ss m m') : ∃ o ∈ outs, ∃ ε, ε.base = base ∧ ε.ext = ext ∧ ε.g0 = m ∧ Holds ε U o.at_.sym m' ∧ ∀ x ∈ o.at_.log, x.holds S ε U := by
  have H := fresh (ε := ⟨base, ext, fun _ => 0, m⟩) F Ly (ws := ws.map fun x => (x.1 - heap, x.2)) (fun x hx y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    refine (hp z hz).2.2 y ?_
    rw [← hy]; dsimp only; rw [show heap + (z.1 - heap) = z.1 by have := (hp z hz).1; omega]; rfl)
  have e' : (⟨(ws.map fun x => (x.1 - heap, x.2)).map fun x => .word .b8 0 x.1 x.2, [], 0⟩ : Sym) = words ws := by simp only [words, List.map_map]; rfl
  rw [e'] at H
  have sw : (words ws).scoped = true := by
    simp only [Sym.scoped, words, List.all_map, List.all_nil, Bool.and_true, List.all_eq_true]
    exact fun x hx => (hp x hx).2.1
  have H2 := H.found (l := fs) hf
  have s2 := facts_scoped (l := fs) sw sf
  have e2 : fs ++ (words ws).facts = fs := List.append_nil _
  rw [e2] at H2 s2
  obtain ⟨o, ho, ε, G, K, log, -⟩ := sweep_sound T Y n e (by simp only [Trail.tight, List.all_nil, Bool.and_true]; exact s2) H2 gd (fun _ h => by cases h) (fun _ h => by cases h) r
  exact ⟨o, ho, ε, G.base, G.ext, G.g0, K, log⟩

theorem sweep_words (T : Tidy' S) (Y : SystemDoes S) (F : Flat m) {base ext : Nat → Nat} {U : List Nat} (Ly : Lay base ext U) (gd : Ground ⟨base, ext, fun _ => 0, m⟩ U) {ws : List (Nat × V)}
    (hp : ∀ x ∈ ws, heap ≤ x.1 ∧ x.2.before 0 = true ∧ Says m .b8 x.1 (x.2.val ⟨base, ext, fun _ => 0, m⟩)) {fs : List (List Fact)} (hf : ∀ c ∈ fs, ∃ f ∈ c, f.holds ⟨base, ext, fun _ => 0, m⟩)
    (sf : ∀ c ∈ fs, ∀ f ∈ c, f.a.before 0 = true ∧ f.b.before 0 = true) {J : List Join} {n : Nat} {ss : List Stm} {outs : List Trail} (e : sweep U J n ⟨⟨{ words ws with facts := fs }, [], ss⟩, []⟩ = some outs)
    (r : Runs S statements ss m m') : ∃ o ∈ outs, ∃ ε, ε.base = base ∧ ε.ext = ext ∧ ε.g0 = m ∧ Holds ε U o.at_.sym m' := by
  obtain ⟨o, ho, ε, a, b, c, K, -⟩ := sweep_logged T Y F Ly gd hp hf sf e r
  exact ⟨o, ho, ε, a, b, c, K⟩

/-- Memory that is as it was where the vault's account is has the port. -/
theorem Held.kept {W : List (Nat × Nat)} (K : Keeps W g m) (F : Flat g) {a : Nat} (ha : a < 2 ^ 41) (o : ∀ w ∈ W, a + 10328 ≤ w.1 ∨ w.1 + w.2 ≤ a) {P : Port} {rent : Nat} (h : Held P rent g a) : Held P rent m a := by
  have same : ∀ {w : MemWidth} {p : Nat}, p + size w ≤ 10328 → m.load w (.ofNat (a + p)) = g.load w (.ofNat (a + p)) := fun {w p} hp => K.load F fun x hx => by
    rw [lit_toNat (by omega)]; have := o x hx; omega
  have dws : ∀ o ∈ fields, dw m a o = dw g a o := fun o ho => by
    have : ∀ o ∈ fields, aData + o + 8 ≤ 10328 := by decide
    exact same (w := .b8) (this o ho)
  have go : ∀ {o : Nat}, o ∈ fields → ∀ {p : UInt64 → Prop}, (∃ x, dw g a o = some x ∧ p x) → ∃ x, dw m a o = some x ∧ p x := fun ho _ ⟨x, e, q⟩ => ⟨x, (dws _ ho).trans e, q⟩
  refine ⟨(same (by decide)).trans h.frozen, go (by decide) h.made, go (by decide) h.sum, go (by decide) h.inbox, go (by decide) h.taken, go (by decide) h.exited, go (by decide) h.reclaimed, go (by decide) h.escaped,
    go (by decide) h.settled, go (by decide) h.lease, go (by decide) h.wind, go (by decide) h.window, go (by decide) h.gap, go (by decide) h.next, ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := h.root
    have : ∀ i, i < 4 → vState + 8 * i ∈ fields := by decide
    exact ⟨x, fun i hi => (dws _ (this i hi)).trans (hx i hi), e⟩
  · obtain ⟨x, hx, e⟩ := h.lamports
    exact ⟨x, (same (w := .b8) (by decide)).trans hx, e⟩

/-! ## The text, in three -/

def isLoop : Stm → Bool | .loop .. => true | _ => false
def resolvePre : List Stm := resolve.list.takeWhile (!isLoop ·)
def resolvePost : List Stm := (resolve.list.dropWhile (!isLoop ·)).drop 1
def turnRest : List Stm := turn.list.drop 1

theorem resolve_text : resolve.list = resolvePre ++ (.loop turn (lt (at_ rI) (at_ countAt)) :: resolvePost) := by decide +kernel
theorem turn_text : turn.list = put rRecord (w8 (lit table + .bin .lsh (at_ rI) 3)) :: turnRest := by decide +kernel

/-- The heap from the slices on, but for the word that says which instruction it is. -/
def heapW : List (Nat × Nat) := [(heap + 288, 888), (heap + 1184, 31584)]
def Cell.free (known : List Nat) : Cell → Bool
  | .word w r o _ => r == 0 && (decide (288 ≤ o ∧ o + size w ≤ 1176) || decide (1184 ≤ o ∧ o + size w ≤ 32768) || w = .b8 && known.contains o)
  | .gone r o n => r == 0 && (decide (288 ≤ o ∧ o + n ≤ 1176) || decide (1184 ≤ o ∧ o + n ≤ 32768))
  | .tail .. => false
/-- The bytes are of an account's data, from `o` on `n`. -/
def dataPart (r : Nat) (l : List (Nat × Nat)) (q p k : Nat) : Bool := q == r && l.any fun x => decide (aData + x.1 ≤ p ∧ p + k ≤ aData + x.1 + x.2)
def Cell.ofData (r : Nat) (l : List (Nat × Nat)) : Cell → Bool
  | .word w q p _ => dataPart r l q p (size w)
  | .gone q p n => dataPart r l q p n
  | .tail .. => false
/-- What a turn writes of a record: its chain, and its kind and digest. -/
def turnParts : List (Nat × Nat) := [(dChain, 32), (dKind, 40)]
/-- And what is written of the vault: how many are resolved, and the chain. -/
def vaultParts : List (Nat × Nat) := [(vResolved, 8), (vChain, 32)]
def partsAt (l : List (Nat × Nat)) (a : Nat) : List (Nat × Nat) := l.map fun x => (a + (aData + x.1), x.2)

def vaultTag : List (List Fact) := [[⟨.eq, .old .b8 1 (aData + 0), .lit (Kit.word "SSQVAULT"), true⟩]]
def vaultWord (o : Trail) : Bool := Sym.look .b8 0 (wVault - heap) o.at_.sym.cells = some (.ptr 1 0)

/-- The signatures' loops, and the one digest of all outcomes. -/
def resolveJ : List Join := vouched.loops.map (fun s => { stm := s, outs := [heapAt wI 48] })

/-- What a hash of a message, or a sealed entry that is opened, leaves is not followed: nor is which outcome an entry had. -/
def turnJ : List Join := (Stm.all turnRest).branches.map fun s =>
  { stm := s, outs := [heapAt slices 192, heapAt lanes 520, heapAt names 32, heapAt rOut 176, ⟨2, aData + dKind, some 40⟩] }

def progWord (o : Trail) : Bool := Sym.look .b8 0 (idAt - heap) o.at_.sym.cells = some (.ptr rProg 0)
/-- As many entries wait as there are records. -/
def waiting : Fact := ⟨.le, .bin .sub (.old .b8 0 (countAt - heap)) (.lit 2), .bin .sub (.old .b8 1 (aData + vDeposits)) (.old .b8 1 (aData + vResolved)), true⟩
/-- No more are resolved than there are entries: the instruction asks it of the vault itself. -/
def resolvedLeDeposits : Fact := ⟨.le, .old .b8 1 (aData + vResolved), .old .b8 1 (aData + vDeposits), true⟩
/-- The account in place `r` is this program's. -/
def oursAt (r : Nat) (o : Trail) : Bool := (List.range 4).all fun j => ([⟨.eq, .old .b8 r (aOwner + 8 * j), .old .b8 rProg (8 * j), true⟩] : List Fact) ∈ o.at_.sym.facts
def preSays (o : Trail) : Bool := (oursAt 1 o && [waiting] ∈ o.at_.sym.facts && [resolvedLeDeposits] ∈ o.at_.sym.facts && Sym.look .b8 0 (rAt - heap) o.at_.sym.cells = some (.old .b8 1 (aData + vResolved))) && progWord o && Sym.look .b8 0 (table - heap) o.at_.sym.cells = some (.ptr 1 0) && o.at_.sym.cells.all (·.free [8, 24, 32]) && vaultWord o && Sym.look .b8 0 (rI - heap) o.at_.sym.cells = some (.lit 2) && vaultTag.all (· ∈ o.at_.sym.facts)
theorem pre_runs : (match sweep [0, rData, rProg, 1] resolveJ 4000 ⟨⟨begins [0] id, [], resolvePre⟩, []⟩ with | some outs => outs.all preSays | none => false) = true := by decide +kernel

/-- One round, the record at region 2. -/
def turnWs (r : Nat) : List (Nat × V) := [(idAt, .ptr rProg 0), (wVault, .ptr 1 0), (rRecord, .ptr r 0)]
/-- The address of a name, a key of region `r` and the eight bytes at `p` of the heap was found. -/
def findsHeap (c : Call) (name : String) (r p : Nat) : Bool :=
  let l (q : Nat) (v : V) : Bool := Sym.look .b8 0 (q - heap) c.cells = some v
  c.name = sysFindPda && c.args = [.lit (.ofNat slices), .lit (.ofNat 3), .ptr rProg 0, .lit (.ofNat pdaAt), .lit (.ofNat bumpAt)] && c.cells.all Cell.inHeap &&
  c.notes = (List.range 4).map (fun j => (0, pdaAt - heap + 8 * j)) && l (nameAt 0) (.lit (Kit.word name)) &&
  l slices (.lit (.ofNat (nameAt 0))) && l (slices + 8) (.lit 8) && l (slices + 16) (.ptr r aKey) && l (slices + 24) (.lit 32) && l (slices + 32) (.lit (.ofNat p)) && l (slices + 40) (.lit 8)
/-- The record is this program's, of an entry, and at the address of a number. -/
def entryHere (o : Trail) : Bool := oursAt 2 o && ([⟨.eq, .old .b8 2 (aData + 0), .lit (Kit.word "SSQDEPST"), true⟩] : List Fact) ∈ o.at_.sym.facts &&
  o.at_.log.any fun c => findsHeap c "SSQDEPST" 1 rAt && (List.range 4).all fun j => ([⟨.eq, .old .b8 2 (aKey + 8 * j), .new (c.given + j), true⟩] : List Fact) ∈ o.at_.sym.facts
/-- The word at `p` is one more. -/
def oneMore (p : Nat) (o : Trail) : Bool := Sym.look .b8 0 (p - heap) o.at_.sym.cells = some (.bin .add (.old .b8 0 (p - heap)) (.lit 1))
theorem turn_runs : (match sweep [0, rProg, 1, 2] turnJ 4000 ⟨⟨{ words (turnWs 2) with facts := vaultTag }, [], turnRest⟩, []⟩ with
    | some outs => outs.all fun o => (o.at_.sym.cells.all fun c => c.free [24] || c.ofData 2 turnParts) && vaultWord o && progWord o && entryHere o && oneMore rAt o && oneMore rI o | none => false) = true := by decide +kernel
/-- It is not the vault. -/
theorem turn_not : (match sweep [0, rProg, 1] turnJ 4000 ⟨⟨{ words (turnWs 1) with facts := vaultTag }, [], turnRest⟩, []⟩ with | some [] => true | _ => false) = true := by decide +kernel
theorem post_leaves : (match sweep [0, 1] [] 4000 ⟨⟨{ words [(wVault, .ptr 1 0)] with facts := [] }, [], resolvePost⟩, []⟩ with | some outs => outs.all fun o => untouches o.at_ 1 && (o.at_.sym.cells.all fun c => c.inHeap || c.ofData 1 vaultParts) && Sym.look .b8 1 (aData + vResolved) o.at_.sym.cells = some (.old .b8 0 (rAt - heap)) | none => false) = true := by decide +kernel

/-! ## The loop -/

/-- What is written of the records of the accounts `t`. -/
def recordsW (A : Nat → Nat) (t : List Nat) : List (Nat × Nat) := t.flatMap fun j => partsAt turnParts (A j)

/-- What was written while the queue took its turns: the heap but for the accounts' table, and records. -/
def turnsW (A : Nat → Nat) (t : List Nat) : List (Nat × Nat) := [(heap + 24, 8)] ++ heapW ++ recordsW A t

/-- What a handler reads can be read: the heap, and what was given. -/
def Open (g : GuestMem) (D l : Nat) : Prop := Roomy 32768 g ∧ Given' (D + l + 32) g

/-- **Account `j` is the record of an entry of this program and this vault**, which is another account. -/
structure Turned (S : Runtime) (g : GuestMem) (A : Nat → Nat) (D l j : Nat) : Prop where
  other : A j ≠ A 0
  ours : ∀ i, i < 4 → ∀ x, wd g (A j + (aOwner + 8 * i)) = some x → ∀ y, wd g (D + l + 8 * i) = some y → x = y
  tag : (g.load .b8 (.ofNat (A j + (aData + 0)))).getD 0 = Kit.word "SSQDEPST"
  place : Open g D l → ∃ x, Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQDEPST", dgB (dgOf g (.ofNat (A 0 + aKey))), leB 8 x] (dgOf g (.ofNat (A j + aKey)))

/-- The handler is between two rounds, and the accounts `t` had their turns. -/
structure Turning (S : Runtime) (g m : GuestMem) (c : Nat) (A : Nat → Nat) (D l : Nat) (t : List Nat) : Prop where
  keeps : Keeps ([(heap + 8, 8), (heap + 32, 8)] ++ turnsW A t) g m
  prog : Says m .b8 idAt (.ofNat (D + l))
  first : Says m .b8 table (.ofNat (A 0))
  vault : Says m .b8 wVault (.ofNat (A 0))
  tag : (m.load .b8 (.ofNat (A 0 + (aData + 0)))).getD 0 = Kit.word "SSQVAULT"
  turned : ∀ j ∈ t, j < c ∧ Turned S g A D l j

/-- Where `n` more take their turns, no more are resolved than there are entries. -/
def Queued (g m : GuestMem) (A : Nat → Nat) (D l n : Nat) : Prop :=
  Open g D l → ∀ x y, dw g (A 0) vResolved = some x → dw g (A 0) vDeposits = some y → ∃ z, wd m rAt = some z ∧ z.toNat + n ≤ y.toNat

theorem mem_records {t : List Nat} {x : Nat × Nat} (h : x ∈ recordsW A t) : ∃ j ∈ t, x = (A j + (aData + dChain), 32) ∨ x = (A j + (aData + dKind), 40) := by
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.1 h
  simp only [partsAt, turnParts, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  exact ⟨j, hj, h⟩

theorem data_range {ε : Env} {r a : Nat} (b : ε.base r = a) {l : List (Nat × Nat)} {cl : Cell} (h : cl.ofData r l = true) : ∃ w ∈ partsAt l a, w.1 ≤ (cl.range ε.base ε.ext).1 ∧ (cl.range ε.base ε.ext).1 + (cl.range ε.base ε.ext).2 ≤ w.1 + w.2 := by
  have go : ∀ {q p k : Nat}, dataPart r l q p k = true → ∃ w ∈ partsAt l a, w.1 ≤ ε.base q + p ∧ ε.base q + p + k ≤ w.1 + w.2 := fun {q p k} h => by
    simp only [dataPart, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, x, hx, h1, h2⟩ := h
    exact ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, by dsimp only; omega, by dsimp only; omega⟩
  cases cl with
  | word => exact go h
  | gone => exact go h
  | tail => cases h

/-- The address that was found then. -/
theorem derived_heap (T : Tidy' S) {ε : Env} {U : List Nat} {c : Call} (h : c.holds S ε U) (h0 : 0 ∈ U) (R : Roomy 32768 ε.g0) {name : String} {r p : Nat} (is : findsHeap c name r p = true)
    (a1 : input ≤ ε.base r ∧ ε.base r < 2 ^ 41) (ap : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41) :
    ∃ x, Derived S (dgOf ε.g0 (ε.at_ rProg 0)) [tagB name, dgB (dgOf ε.g0 (ε.at_ r aKey)), leB 8 x] (dg4 fun j => ε.gave (c.given + j)) := by
  obtain ⟨g, m, H, e, k⟩ := h
  simp only [findsHeap, Bool.and_eq_true, decide_eq_true_eq] at is
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i5⟩, i6⟩, s1⟩, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := is
  have Kg := H.only_heap i3
  have c0 : heap = 12884901888 := rfl
  have cp : pdaAt = 12884902904 := rfl
  have w : ∀ {p : Nat} {v : V}, heap ≤ p → p + 8 ≤ heap + 32768 → Sym.look .b8 0 (p - heap) c.cells = some v → wd g p = some (v.val ε) := fun a b l => H.heap_word h0 R (Nat.le_refl _) a b l
  have dsame : ∀ {r : Nat}, input ≤ ε.base r ∧ ε.base r < 2 ^ 41 → ∀ (o : Nat), o < 32768 → dgOf g (ε.at_ r o) = dgOf ε.g0 (ε.at_ r o) := fun {r} a o ho => by
    have e : (ε.at_ r o).toNat = ε.base r + o := lit_toNat (by omega)
    exact Kg.dg (by rw [e]; exact off_heap (by omega)) (by rw [e]; omega)
  rw [i1, i2] at e
  have Km := T.tidy sysFindPda _ [(3, 32), (4, 1)] g 0 m H.flat rfl e
  have Rm := (R.keeps Kg).keeps Km
  have d := derived_at (S := S) H.flat (pr := ε.base rProg + 0) (k1 := ε.base r + aKey) (k2 := p) (n2 := 8) (w (by decide) (by decide) s1) (w (by decide) (by decide) s2) (w (by decide) (by decide) s3) (w (by decide) (by decide) s4)
    (w (by decide) (by decide) s5) (w (by decide) (by decide) s6) (w (by decide) (by decide) i6) e
  rw [show (8 : UInt64).toNat = 8 from rfl, bytes_word] at d
  refine ⟨wAt g (.ofNat p), ?_⟩
  rw [← dsame ap 0 (by decide), ← dsame a1 aKey (by decide)]
  suffices h : dgOf m (.ofNat pdaAt) = dg4 fun j => ε.gave (c.given + j) by rw [← h]; exact d
  refine Life.dg4_congr fun j hj => ?_
  have := k j 0 (pdaAt - heap + 8 * j) (by rw [i5, List.getElem?_map, List.getElem?_range hj]; rfl)
  obtain ⟨x, hx⟩ := Rm.word Km.flat (p := pdaAt + 8 * j) (by omega) (by omega)
  rw [ofNat_add, wAt_load Km.flat hx, this, show ε.at_ 0 (pdaAt - heap + 8 * j) = .ofNat (pdaAt + 8 * j) by show UInt64.ofNat (ε.base 0 + _) = _; rw [H.lay.heap]; exact congrArg _ (by omega),
    show m.load .b8 _ = _ from hx]; rfl

theorem free_range {ε : Env} (b0 : ε.base 0 = heap) {known : List Nat} {cl : Cell} (h : cl.free known = true) :
    (∃ w ∈ heapW, w.1 ≤ (cl.range ε.base ε.ext).1 ∧ (cl.range ε.base ε.ext).1 + (cl.range ε.base ε.ext).2 ≤ w.1 + w.2) ∨ ∃ o ∈ known, cl.range ε.base ε.ext = (heap + o, 8) := by
  cases cl with
  | word w r o v =>
    simp only [Cell.free, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
    obtain ⟨rfl, (h | h) | ⟨rfl, h⟩⟩ := h
    · exact .inl ⟨(heap + 288, 888), by simp [heapW], by simp only [Cell.range, b0]; omega⟩
    · exact .inl ⟨(heap + 1184, 31584), by simp [heapW], by simp only [Cell.range, b0]; omega⟩
    · exact .inr ⟨o, h, by simp only [Cell.range, b0, size]⟩
  | gone r o n =>
    simp only [Cell.free, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h | h⟩ := h
    · exact .inl ⟨(heap + 288, 888), by simp [heapW], by simp only [Cell.range, b0]; omega⟩
    · exact .inl ⟨(heap + 1184, 31584), by simp [heapW], by simp only [Cell.range, b0]; omega⟩
  | tail => cases h

/-- The vault and one account more, wherever that is in the table. -/
def pickBase (A : Nat → Nat) (D l k r : Nat) : Nat := if r = 2 then A k else baseOf A D l r
def pickExt (L : Nat → Nat) (k r : Nat) : Nat := if r = 2 then extOf L (k + 1) else extOf L r

theorem pick_lay (w : Walked g c A L D l) {k : Nat} (hk : k < c) (ne : A k ≠ A 0) : Lay (pickBase A D l k) (pickExt L k) [0, rProg, 1, 2] := by
  have few := w.few
  have k0 : k ≠ 0 := fun e => ne (by rw [e])
  have Ly := lay_on w (U := [0, rProg, 1, k + 1]) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr ⟨0, by omega, rfl⟩))
    · exact .inr (.inr (.inr ⟨k, hk, rfl⟩))) fun i j hi hj mi mj nij => by
      have rp : rProg = 34 := rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mi mj
      have hi' : i = 0 ∨ i = k := by omega
      have hj' : j = 0 ∨ j = k := by omega
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact absurd rfl nij
      · exact Ne.symm ne
      · exact ne
      · exact absurd rfl nij
  let f : Nat → Nat := fun r => if r = 2 then k + 1 else r
  have fb : ∀ r, pickBase A D l k r = baseOf A D l (f r) ∧ pickExt L k r = extOf L (f r) := fun r => by
    simp only [pickBase, pickExt, f]; split
    · exact ⟨(base_acct (by omega)).symm, rfl⟩
    · exact ⟨rfl, rfl⟩
  have fm : ∀ r ∈ [0, rProg, 1, 2], f r ∈ [0, rProg, 1, k + 1] ∧ room (f r) = room r ∧ (r ≤ 32 → f r ≤ 32) := fun r hr => by
    have rp : rProg = 34 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨by simp [f], rfl, fun _ => by simp [f]⟩
    · exact ⟨by simp [f, rp], rfl, fun h => absurd h (by decide)⟩
    · exact ⟨by simp [f], rfl, fun _ => by simp [f]⟩
    · refine ⟨by simp [f], ?_, fun _ => by simp only [f, ite_true]; omega⟩
      show room (k + 1) = 10328
      unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have inj : ∀ r ∈ [0, rProg, 1, 2], ∀ q ∈ [0, rProg, 1, 2], r ≠ q → f r ≠ f q := fun r hr q hq n => by
    have rp : rProg = 34 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hq
    simp only [f]
    split <;> split <;> omega
  exact ⟨by rw [(fb 0).1]; exact Ly.heap, fun r hr => by rw [(fb r).2, ← (fm r hr).2.1]; exact Ly.wide _ (fm r hr).1, fun r hr => by rw [(fb r).1, (fb r).2]; exact Ly.small _ (fm r hr).1,
    fun r hr q hq n le => by rw [(fb r).1, (fb r).2, (fb q).1, (fb q).2]; exact Ly.apart _ (fm r hr).1 _ (fm q hq).1 (inj r hr q hq n) ((fm r hr).2.2 le)⟩

theorem turns_off (w : Walked g c A L D l) {t : List Nat} (ht : ∀ j ∈ t, j < c) {p n : Nat} (h : heap ≤ p ∧ p + n ≤ heap + 24 ∨ heap + 32 ≤ p ∧ p + n ≤ heap + 288 ∨ heap + 1176 ≤ p ∧ p + n ≤ heap + 1184 ∨
    (∃ i, i < c ∧ A i ≤ p ∧ (p + n ≤ A i + aData + dChain ∨ A i + aData + dSum ≤ p ∧ p + n ≤ A i + aData + dKind ∨ A i + aData + dSlot ≤ p ∧ p + n ≤ A i + aData + L i + growth)) ∨
    (∃ i, i < c ∧ (∀ j ∈ t, A j ≠ A i) ∧ A i ≤ p ∧ p + n ≤ A i + aData + L i + growth)) : Off (turnsW A t) p n := fun x hx => by
  have few := w.few; have lo := w.walk.low
  have i0 : input = 17179869184 := rfl
  have ch : heap = 12884901888 := rfl
  have ad : aData = 88 := rfl
  have c1 : dChain = 74 := rfl
  have c2 : dSum = 106 := rfl
  have c3 : dKind = 178 := rfl
  have c4 : dSlot = 218 := rfl
  have gr : growth = 10240 := rfl
  have h' : heap ≤ p ∧ p + n ≤ heap + 24 ∨ heap + 32 ≤ p ∧ p + n ≤ heap + 288 ∨ heap + 1176 ≤ p ∧ p + n ≤ heap + 1184 ∨ input ≤ p := by
    rcases h with h | h | h | ⟨i, hi, h, -⟩ | ⟨i, hi, -, h, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · have := lo i hi; exact .inr (.inr (.inr (by omega)))
    · have := lo i hi; exact .inr (.inr (.inr (by omega)))
  simp only [turnsW, heapW, List.cons_append, List.nil_append, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | hx
  · simp only; omega
  · simp only; omega
  · simp only; omega
  · obtain ⟨j, hj, hx⟩ := mem_records hx
    have cj := ht j hj
    have lj := lo j cj
    have xs : A j + 162 ≤ x.1 ∧ x.1 + x.2 ≤ A j + 194 ∨ A j + 266 ≤ x.1 ∧ x.1 + x.2 ≤ A j + 306 := by rcases hx with rfl | rfl <;> simp only <;> omega
    rcases h with h | h | h | ⟨i, hi, h1, h2⟩ | ⟨i, hi, ne, h1, h2⟩
    · omega
    · omega
    · omega
    · by_cases e : A i = A j
      · rw [e] at h1 h2; omega
      · rcases w.walk.apart i j hi cj with ⟨q, -⟩ | q
        · exact absurd q e
        · simp only [span] at q; omega
    · rcases w.walk.apart i j hi cj with ⟨q, -⟩ | q
      · exact absurd q.symm (ne j hj)
      · simp only [span] at q; omega

set_option maxRecDepth 8000 in
theorem entry_turned (T : Tidy' S) (Y : SystemDoes S) (w : Walked g c A L D l) (F : Flat g) {t : List Nat} (I : Turning S g m c A D l t) {k : Nat} (hk : k < c) (hi : Says m .b8 rI (.ofNat k)) (cn : Queued g m A D l (c - k)) {n d : Nat}
    (r : turn.eval S statements (n + 1) d m = .ok m') : Turning S g m' c A D l (k :: t) ∧ Says m' .b8 rI (.ofNat (k + 1)) ∧ Queued g m' A D l (c - (k + 1)) := by
  have few := w.few; have high := w.high; have low := w.low
  have c0 : 0 < c := by omega
  have ci : input = 17179869184 := rfl
  have ch : heap = 12884901888 := rfl
  have ct : table = 12884901920 := rfl
  have cr : rRecord = 12884904408 := rfl
  have cv : wVault = 12884904192 := rfl
  have cp : idAt = 12884901912 := rfl
  have ca : rAt = 12884904392 := rfl
  have cI : rI = 12884904400 := rfl
  have ad : aData = 88 := rfl
  have al : aLen = 80 := rfl
  have dc : dChain = 74 := rfl
  have rp : rProg = 34 := rfl
  have ht : ∀ j ∈ t, j < c := fun j hj => (I.turned j hj).1
  have acc : ∀ i, i < c → input ≤ A i ∧ A i + 10328 + L i ≤ D ∧ L i ≤ 2 ^ 24 := fun i hi => by
    have h1 := w.walk.low i hi; have h2 := w.walk.top i hi; have h3 : L i ≤ 2 ^ 24 := w.walk.most i hi; simp only [span, growth] at h2; omega
  have a0 := acc 0 c0; have ak := acc k hk
  have r := (Runs.one r).list
  rw [turn_text] at r
  obtain ⟨n1, d1, m1, e1, r⟩ := r.cons
  obtain ⟨v, hv, hr, K1⟩ := put_word (by omega) I.keeps.flat e1
  -- Which account.
  have ⟨hv, hI⟩ : v = .ofNat (A k) ∧ wd m rI = some (.ofNat k) := by
    simp only [w8, E.val, at_val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨y, h, hv⟩ := hv
    obtain ⟨x, hx, h⟩ := h
    cases hx
    obtain ⟨x, ⟨z, hz, z', e3, rfl⟩, rfl⟩ := h
    cases e3
    refine ⟨?_, by rw [← hi z hz]; exact hz⟩
    rw [hi z hz] at hv
    have hv : m.load .b8 (UInt64.ofNat table + UInt64.ofNat k <<< ((3 : UInt64) &&& 63) + off (.ofNat 0)) = some v := hv
    rw [place_at k (by omega), off_zero, UInt64.add_zero] at hv
    by_cases k0 : k = 0
    · subst k0; exact I.first v hv
    · have := I.keeps.wd F (p := table + 8 * k) (by omega) (fun x hx => by
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · simp only; omega
        · simp only; omega
        · exact turns_off w ht (.inr (.inl ⟨by omega, by omega⟩)) x hx)
      rw [show wd m (table + 8 * k) = some v from hv, w.walk.table k hk] at this
      exact Option.some.inj this
  subst hv
  have F1 := K1.flat
  have rec_ : Says m1 .b8 rRecord (.ofNat (A k)) := fun y hy => by have hy : wd m1 rRecord = some y := hy; rw [hr] at hy; cases hy; rfl
  clear hr
  have one : ∀ {q : Nat} {x : UInt64}, q + 8 ≤ rRecord ∨ rRecord + 8 ≤ q → q < 2 ^ 60 → Says m .b8 q x → Says m1 .b8 q x := fun ho hq h y hy => h y (by
    rw [← hy]; exact (K1.wd I.keeps.flat (by omega) fun z hz => by cases List.mem_singleton.1 hz; simp only; omega).symm)
  have r1 : heap + 1184 ≤ rRecord := by omega
  have r2 : rRecord + 8 ≤ heap + 1184 + 31584 := by omega
  have K01 : Keeps ([(heap + 8, 8), (heap + 32, 8)] ++ turnsW A t) g m1 := I.keeps.trans (K1.widen fun z hz => by
    cases List.mem_singleton.1 hz; exact ⟨(heap + 1184, 31584), List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))), r1, r2⟩)
  have lens : ∀ i, i < c → aData + ((wd m1 (A i + aLen)).getD 0).toNat ≤ extOf L (i + 1) := fun i hi => by
    have ai := acc i hi
    rw [K01.wd F (by omega) (fun x hx => by
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · simp only; omega
      · simp only; omega
      · exact turns_off w ht (.inr (.inr (.inr (.inl ⟨i, hi, by omega, .inl (by omega)⟩)))) x hx), w.walk.len i hi, Option.getD_some, lit_toNat (by omega)]
    unfold extOf rData rProg; rw [ite_eq_right (by omega)]; show _ ≤ aData + L i + growth; omega
  have tag1 : (m1.load .b8 (.ofNat (A 0 + (aData + 0)))).getD 0 = Kit.word "SSQVAULT" := by
    rw [show m1.load .b8 (.ofNat (A 0 + (aData + 0))) = m.load .b8 (.ofNat (A 0 + (aData + 0))) from K1.wd I.keeps.flat (by omega) fun z hz => by cases List.mem_singleton.1 hz; simp only; omega]
    exact I.tag
  have scf : ∀ c ∈ vaultTag, ∀ f ∈ c, f.a.before 0 = true ∧ f.b.before 0 = true := by decide
  by_cases same : A k = A 0
  · -- It is not the vault.
    exfalso
    have tn := turn_not
    split at tn
    · rename_i hs
      obtain ⟨o, ho, -⟩ := sweep_words T Y F1 (base := baseOf A D l) (ext := extOf L) (lay_on w (U := [0, rProg, 1]) (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact .inl rfl
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr ⟨0, by omega, rfl⟩))) fun i j hi hj mi mj nij => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at mi mj; omega) ⟨fun r hr h1 h2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · omega
          · omega
          · exact lens 0 c0, fun r hr h1 h2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · omega
          · omega
          · exact a0.1⟩ (ws := turnWs 1) (fun x hx => by
          simp only [turnWs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨by decide, rfl, one (.inl (by omega)) (by omega) I.prog⟩
          · exact ⟨by decide, rfl, one (.inl (by omega)) (by omega) I.vault⟩
          · exact ⟨by decide, rfl, fun y hy => by rw [rec_ y hy, same]; rfl⟩) (fs := vaultTag) (fun x hx => by
          cases List.mem_singleton.1 hx; exact ⟨_, List.mem_singleton_self _, beq_iff_eq.2 tag1⟩) scf hs r
      cases ho
    · cases tn
  · have tn := turn_runs
    split at tn
    · rename_i outs hs
      obtain ⟨o, ho, ε, eb, ex, e0, K, log⟩ := sweep_logged T Y F1 (pick_lay w hk same) ⟨fun r hr h1 h2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · omega
          · omega
          · exact lens 0 c0
          · exact lens k hk, fun r hr h1 h2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · omega
          · omega
          · exact a0.1
          · exact ak.1⟩ (ws := turnWs 2) (fun x hx => by
          simp only [turnWs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨by decide, rfl, one (.inl (by omega)) (by omega) I.prog⟩
          · exact ⟨by decide, rfl, one (.inl (by omega)) (by omega) I.vault⟩
          · exact ⟨by decide, rfl, rec_⟩) (fs := vaultTag) (fun x hx => by
          cases List.mem_singleton.1 hx; exact ⟨_, List.mem_singleton_self _, beq_iff_eq.2 tag1⟩) scf hs r
      have ok := List.all_eq_true.mp tn o ho
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, vaultWord, progWord, oneMore, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨cells, vw⟩, pw⟩, eh⟩, ma⟩, mi⟩ := ok
      have b0 : ε.base 0 = heap := K.lay.heap
      have b2 : ε.base 2 = A k := by rw [eb]; rfl
      have K2 : Keeps (turnsW A (k :: t)) m1 m' := by
        have fr := K.frame
        rw [e0] at fr
        refine fr.widen fun x hx => ?_
        obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hx
        rcases cells cl hc with h | h
        · rcases free_range b0 (ε := ε) h with ⟨y, hy, q⟩ | ⟨o', ho', q⟩
          · exact ⟨y, by simp only [turnsW]; exact List.mem_append_left _ (List.mem_append_right _ hy), q⟩
          · cases List.mem_singleton.1 ho'; rw [q]; exact ⟨(heap + 24, 8), by simp [turnsW], Nat.le_refl _, Nat.le_refl _⟩
        · obtain ⟨y, hy, q⟩ := data_range b2 h
          exact ⟨y, List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_cons_self, hy⟩), q⟩
      have m0 : 0 ∈ [0, rProg, 1, 2] := List.mem_cons_self
      have b1 : ε.base 1 = A 0 := by rw [eb]; rfl
      have bp : ε.base rProg = D + l := by rw [eb]; rfl
      -- A header, and the name after it, are what they were at the start.
      have head : ∀ {i p : Nat}, i < c → p + 8 ≤ aData + dChain → wd m1 (A i + p) = wd g (A i + p) := fun {i p} hi hp => by
        have ai := acc i hi
        exact K01.wd F (by omega) (fun x hx => by
          simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · simp only; omega
          · simp only; omega
          · exact turns_off w ht (.inr (.inr (.inr (.inl ⟨i, hi, by omega, .inl (by omega)⟩)))) x hx)
      have past : ∀ {p : Nat}, D ≤ p → p < 2 ^ 41 → Off ([(heap + 8, 8), (heap + 32, 8)] ++ turnsW A t) p 32 := fun {p} hp _ x hx => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, turnsW, heapW] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | hx
        · simp only; omega
        · simp only; omega
        · simp only; omega
        · simp only; omega
        · simp only; omega
        · obtain ⟨j, hj, hx⟩ := mem_records hx
          have aj := acc j (ht j hj)
          have c3 : dKind = 178 := rfl
          rcases hx with rfl | rfl <;> simp only <;> omega
      have progw : ∀ {i : Nat}, i < 4 → wd m1 (D + l + 8 * i) = wd g (D + l + 8 * i) := fun {i} hi => K01.wd F (by omega) fun x hx => by have := past (p := D + l) (by omega) (by omega) x hx; omega
      simp only [entryHere, oursAt, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq] at eh
      obtain ⟨⟨eo, et⟩, cl, hc, fc, fk⟩ := eh
      have val : ∀ {r p a : Nat}, ε.base r = a → (V.old .b8 r p).val ε = (wd m1 (a + p)).getD 0 := fun hb => by show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [hb, e0]; rfl
      have turned : Turned S g A D l k := by
        refine ⟨same, fun i hi x hx y hy => ?_, ?_, fun ⟨R, G⟩ => ?_⟩
        · have f := K.fact (eo i hi)
          simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
          rw [val b2, val bp, head hk (by simp only [aOwner]; omega), progw hi, hx, hy] at f
          exact f
        · have f := K.fact et
          simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
          rw [val b2, head hk (by omega)] at f
          exact f
        · obtain ⟨x, d⟩ := derived_heap T (log cl hc) m0 (by rw [e0]; exact R.keeps K01) fc (by rw [b1]; omega) (by rw [bp]; omega)
          have ka : aKey = 8 := rfl
          have keyEq : ∀ {i}, i < c → dgOf m1 (.ofNat (A i + aKey)) = dgOf g (.ofNat (A i + aKey)) := fun {i} hi => Life.dg4_congr fun j hj => by
            have ai := acc i hi
            obtain ⟨z, hz⟩ := G.load F (w := .b8) (p := A i + (aKey + 8 * j)) (by omega) (by simp only [size]; omega)
            rw [ofNat_add, Nat.add_assoc, wAt_load F hz, wAt_load F1 ((head hi (by omega)).trans hz)]
          refine ⟨x, ?_⟩
          rw [show ε.at_ rProg 0 = .ofNat (D + l) from congrArg (fun a => UInt64.ofNat (a + 0)) bp, show ε.at_ 1 aKey = .ofNat (A 0 + aKey) from congrArg (fun a => UInt64.ofNat (a + aKey)) b1, e0,
            K01.dg (by rw [lit_toNat (by omega)]; exact past (by omega) (by omega)) (by rw [lit_toNat (by omega)]; omega), keyEq c0] at d
          suffices h : dgOf g (.ofNat (A k + aKey)) = dg4 fun j => ε.gave (cl.given + j) by rw [h]; exact d
          refine Life.dg4_congr fun j hj => ?_
          obtain ⟨z, hz⟩ := G.load F (w := .b8) (p := A k + (aKey + 8 * j)) (by omega) (by simp only [size]; omega)
          have f := K.fact (fk j hj)
          simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
          rw [val b2, head hk (by omega), show wd g _ = some z from hz] at f
          rw [ofNat_add, Nat.add_assoc, wAt_load F hz]; exact f
      have ht' : ∀ j ∈ k :: t, j < c ∧ Turned S g A D l j := fun j hj => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact ⟨hk, turned⟩
        · exact I.turned j hj
      have h0 : ∀ p, ε.at_ 0 p = .ofNat (heap + p) := fun p => congrArg (fun a => UInt64.ofNat (a + p)) b0
      have more : ∀ {p : Nat} {x : UInt64}, heap ≤ p → p + 8 ≤ heap + 32768 → p + 8 ≤ rRecord ∨ rRecord + 8 ≤ p → Sym.look .b8 0 (p - heap) o.at_.sym.cells = some (.bin .add (.old .b8 0 (p - heap)) (.lit 1)) → wd m p = some x → wd m' p = some (x + 1) := fun {p x} a b far hl hx => by
        have hx1 : wd m1 p = some x := (K1.wd I.keeps.flat (by omega) fun z hz => by cases List.mem_singleton.1 hz; simp only; omega).trans hx
        have pe : heap + (p - heap) = p := by omega
        have := K.field (w := .b8) (o := p - heap) m0 (by simp only [room, ite_true, size]; omega) hl (y := x) (by rw [e0, h0, pe]; exact hx1)
        rw [h0, pe] at this
        refine this.trans (congrArg some ?_)
        show V.val ε _ + 1 = _; rw [val b0, pe, hx1]; rfl
      refine ⟨⟨(K01.mono fun x hx => ?_).trans (K2.mono fun x hx => List.mem_append_right _ hx), fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, ?_, ht'⟩, fun y hy => ?_, fun op x y hx hy => ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_left _ hx
        · refine List.mem_append_right _ ?_
          simp only [turnsW, recordsW, List.flatMap_cons, List.mem_append] at hx ⊢
          rcases hx with hx | hx
          · exact .inl hx
          · exact .inr (.inr hx)
      · have := K.says (a := idAt) m0 (by decide) pw (by rw [b0]; rfl) y hy
        rw [this]; show UInt64.ofNat (ε.base rProg + 0) = _; rw [eb]; rfl
      · refine one (q := table) (.inl (by omega)) (by omega) I.first y ?_
        rw [← hy]; exact (K2.wd F1 (by omega) (turns_off w (fun j hj => (ht' j hj).1) (.inr (.inl ⟨by omega, by omega⟩)))).symm
      · have := K.says (a := wVault) m0 (by decide) vw (by rw [b0]; rfl) y hy
        rw [this]; show UInt64.ofNat (ε.base 1 + 0) = _; rw [eb]; rfl
      · rw [show m'.load .b8 (.ofNat (A 0 + (aData + 0))) = m1.load .b8 (.ofNat (A 0 + (aData + 0))) from K2.wd F1 (by omega) (turns_off w (fun j hj => (ht' j hj).1) (.inr (.inr (.inr (.inl ⟨0, c0, by omega, .inl (by omega)⟩)))))]
        exact tag1
      · have := more (p := rI) (by omega) (by omega) (.inl (by omega)) mi hI
        rw [show m'.load .b8 (.ofNat rI) = _ from this] at hy
        cases hy; exact ofNat_add k 1
      · obtain ⟨z, hz, le'⟩ := cn op x y hx hy
        refine ⟨z + 1, more (p := rAt) (by omega) (by omega) (.inl (by omega)) ma hz, ?_⟩
        have := y.toNat_lt
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; omega
    · cases tn

set_option maxRecDepth 8000 in
/-- The handler prefix bounds the first queue turn by the unresolved count.
In particular the unresolved suffix covers every account after the first two. -/
theorem resolve_start (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l)
    (c3 : 3 ≤ c) {m1 : GuestMem} (r1 : Runs S statements resolvePre g m1) :
    Turning S g m1 c A D l [] ∧ Says m1 .b8 rI (.ofNat 2) ∧ Queued g m1 A D l (c - 2) ∧ ∀ i, i < 4 → ∀ x, wd g (A 0 + (aOwner + 8 * i)) = some x → ∀ y, wd g (D + l + 8 * i) = some y → x = y := by
  have w := B.walked
  have F := B.flat
  have few := w.few; have high := w.high; have low := w.low
  have ci : input = 17179869184 := rfl
  have ch : heap = 12884901888 := rfl
  have ct : table = 12884901920 := rfl
  have cn : countAt = 12884901888 := rfl
  have cg : tagAt = 12884903064 := rfl
  have cv : wVault = 12884904192 := rfl
  have ad : aData = 88 := rfl
  have c0 : 0 < c := by omega
  have a0 : input ≤ A 0 ∧ A 0 + 10328 ≤ D := by have h1 := w.walk.low 0 c0; have h2 := w.walk.top 0 c0; simp only [span, growth] at h2; omega
  -- Up to the loop.
  have a0' : A 0 + 10328 + L 0 ≤ D := by have h2 := w.walk.top 0 c0; simp only [span, growth] at h2; omega
  have ca : rAt = 12884904392 := rfl
  have pr := pre_runs
  split at pr
  · rename_i outs hs
    obtain ⟨o, ho, ε, eb, -, e0, K, -, -⟩ := sweepOf_ran T Y B (K := [0]) (who := id) (fun i hi => by cases List.mem_singleton.1 hi; exact c0)
      ⟨fun i hi => ⟨hi, rfl, rfl⟩, fun i hi j hj _ _ ne => absurd ((List.mem_singleton.1 hi).trans (List.mem_singleton.1 hj).symm) ne⟩ hs r1
    have ok := List.all_eq_true.mp pr o ho
    simp only [preSays, oursAt, Bool.and_eq_true, List.all_eq_true, List.mem_range, vaultWord, progWord, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ow, wt⟩, ct⟩, aw⟩, pw⟩, tw⟩, cells⟩, vw⟩, iw⟩, tg⟩ := ok
    have b0 : ε.base 0 = heap := K.lay.heap
    have b1 : ε.base 1 = A 0 := by rw [eb]; exact base_acct (i := 0) (by decide)
    have m0 : 0 ∈ regionsOf [0] id := List.mem_cons_self
    have say : ∀ {p : Nat} {v : V}, heap ≤ p → p + 8 ≤ heap + 32768 → Sym.look .b8 0 (p - heap) o.at_.sym.cells = some v → Says m1 .b8 p (v.val ε) := fun h h' hl => K.says m0 (by simp only [room, ite_true, size]; omega) hl (by rw [b0]; omega)
    have K1 : Keeps ([(heap + 8, 8), (heap + 32, 8)] ++ turnsW A []) g m1 := by
      have fr := K.frame
      rw [e0] at fr
      refine fr.widen fun x hx => ?_
      obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hx
      rcases free_range b0 (ε := ε) (cells cl hc) with ⟨y, hy, q⟩ | ⟨o', ho', q⟩
      · exact ⟨y, by simp only [turnsW]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hy)), q⟩
      · rw [q]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
        rcases ho' with rfl | rfl | rfl
        · exact ⟨(heap + 8, 8), by simp, Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨(heap + 24, 8), by simp [turnsW], Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨(heap + 32, 8), by simp, Nat.le_refl _, Nat.le_refl _⟩
    have old : ∀ {r o a : Nat} {x : UInt64}, ε.base r = a → wd g (a + o) = some x → (V.old .b8 r o).val ε = x := fun hb e => by
      show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [hb, e0, show g.load .b8 _ = _ from e]; rfl
    refine ⟨⟨K1, ?_, ?_, ?_, ?_, fun _ h => by cases h⟩, say (by decide) (by decide) iw, fun ⟨R, _⟩ x y hx hy => ?_, fun i hi x hx y hy => ?_⟩
    · have := say (p := idAt) (by decide) (by decide) pw
      rwa [show (V.ptr rProg 0).val ε = .ofNat (D + l) by show UInt64.ofNat (ε.base rProg + 0) = _; rw [eb]; rfl] at this
    · have := say (p := table) (by decide) (by decide) tw
      rwa [show (V.ptr 1 0).val ε = .ofNat (A 0) by show UInt64.ofNat (ε.base 1 + 0) = _; rw [b1]; rfl] at this
    · have := say (p := wVault) (by decide) (by decide) vw
      rwa [show (V.ptr 1 0).val ε = .ofNat (A 0) by show UInt64.ofNat (ε.base 1 + 0) = _; rw [b1]; rfl] at this
    · have f := K.fact (tg _ (List.mem_singleton_self _))
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
      have f : (ε.g0.load .b8 (.ofNat (ε.base 1 + (aData + 0)))).getD 0 = Kit.word "SSQVAULT" := f
      rw [e0, b1] at f
      rw [show m1.load .b8 (.ofNat (A 0 + (aData + 0))) = g.load .b8 (.ofNat (A 0 + (aData + 0))) from K1.wd F (by omega) fun x hx => by
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · simp only; omega
        · simp only; omega
        · exact turns_off w (fun _ h => by cases h) (.inr (.inr (.inr (.inl ⟨0, c0, by omega, .inl (by have : dChain = 74 := rfl; omega)⟩)))) x hx]
      exact f
    · refine ⟨x, (K.heap_word m0 (by rw [e0]; exact R) (Nat.le_refl _) (p := rAt) (by decide) (by decide) aw).trans (congrArg some (old b1 hx)), ?_⟩
      have le : x.toNat ≤ y.toNat := by
        have f := K.fact ct
        simp only [resolvedLeDeposits, Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at f
        rwa [old b1 hx, old b1 hy] at f
      have f := K.fact wt
      have := x.toNat_lt; have := y.toNat_lt
      have cw : (V.old .b8 0 (countAt - heap)).val ε = .ofNat c := old b0 (by rw [show heap + (countAt - heap) = countAt from rfl]; exact w.count)
      simp only [waiting, Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at f
      rw [show (V.bin .sub (.old .b8 0 (countAt - heap)) (.lit 2)).val ε = .ofNat c - 2 by show V.val ε _ - 2 = _; rw [cw],
        show (V.bin .sub (.old .b8 1 (aData + vDeposits)) (.old .b8 1 (aData + vResolved))).val ε = y - x by show V.val ε _ - V.val ε _ = _; rw [old b1 hx, old b1 hy],
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le), UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, lit_toNat (n := c) (by omega)]; show 2 ≤ c; omega), lit_toNat (n := c) (by omega)] at f
      have : (2 : UInt64).toNat = 2 := rfl
      omega
    · have f := K.fact (ow i hi)
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
      rwa [old b1 hx, old (a := D + l) (by rw [eb]; rfl) hy] at f
  · cases pr

set_option maxRecDepth 8000 in
/-- **All that the queue's turns write**, however many entries take theirs: the records of the accounts `t`, and the vault's number of resolved entries, which is at most that of its entries whatever it was before, and its chain. -/
theorem resolve_turns (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {n d : Nat} (r : resolve.eval S statements (n + 1) d g = .ok g') :
    ∃ t, (∀ j ∈ t, j < c ∧ Turned S g A D l j) ∧ Keeps ([(heap, 32768)] ++ recordsW A t ++ partsAt vaultParts (A 0)) g g' ∧
      ((∀ i, i < 4 → ∀ x, wd g (A 0 + (aOwner + 8 * i)) = some x → ∀ y, wd g (D + l + 8 * i) = some y → x = y) ∧ (g.load .b8 (.ofNat (A 0 + (aData + 0)))).getD 0 = Kit.word "SSQVAULT") ∧
      (Open g D l → ∀ x y, dw g (A 0) vResolved = some x → dw g (A 0) vDeposits = some y → ∃ z, dw g' (A 0) vResolved = some z ∧ z.toNat ≤ y.toNat) ∧
      (∀ {P : Port} {rent : Nat}, Held P rent g (A 0) → Held P rent g' (A 0)) ∧ TagSame g g' := by
  have w := B.walked
  have F := B.flat
  have few := w.few; have high := w.high; have low := w.low
  have ci : input = 17179869184 := rfl
  have ch : heap = 12884901888 := rfl
  have ct : table = 12884901920 := rfl
  have cn : countAt = 12884901888 := rfl
  have cg : tagAt = 12884903064 := rfl
  have cv : wVault = 12884904192 := rfl
  have ad : aData = 88 := rfl
  have c3 : 3 ≤ c := by
    obtain ⟨m, h1, -⟩ := Res.bind_ok r
    obtain ⟨x, y, e1, e2, le⟩ := le_held (must_ok h1).1
    cases e1
    rw [at_val, w.count] at e2; cases e2
    rw [lit_toNat (n := 3) (by omega), lit_toNat (n := c) (by omega)] at le; exact le
  have c0 : 0 < c := by omega
  have a0 : input ≤ A 0 ∧ A 0 + 10328 ≤ D := by have h1 := w.walk.low 0 c0; have h2 := w.walk.top 0 c0; simp only [span, growth] at h2; omega
  have r := (Runs.one r).list
  rw [resolve_text] at r
  obtain ⟨m1, r1, r⟩ := Runs.cut r
  obtain ⟨n2, d2, m2, r2, r3⟩ := r
  have before := resolve_start T Y B c3 r1
  have ca : rAt = 12884904392 := rfl
  have a0' : A 0 + 10328 + L 0 ≤ D := by have h2 := w.walk.top 0 c0; simp only [span, growth] at h2; omega
  -- Its rounds.
  have vtag := before.1.tag
  obtain ⟨before, i2, cn2, ours⟩ := before
  let I (m : GuestMem) (b : Nat) : Prop := ∃ t k, k < c + b ∧ Turning S g m c A D l t ∧ Says m .b8 rI (.ofNat k) ∧ Queued g m A D l (c - k)
  obtain ⟨⟨t, k, -, I, -, cnt⟩, -⟩ := loop_ran (I := fun m => I m 0) (E := fun m => I m 1) (fun n d m m' ⟨t, k, hk, I, hi, cn⟩ e => by
      obtain ⟨a, b, e⟩ := entry_turned T Y w F I hk hi cn e
      exact ⟨k :: t, k + 1, by omega, a, b, e⟩)
    (fun m ⟨t, k, hk, I, hi, cn⟩ q => by
      obtain ⟨x, y, h1, h2, lt⟩ := lt_held q
      rw [at_val] at h1 h2
      have : wd m countAt = wd g countAt := I.keeps.wd F (by omega) fun x hx => by
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · simp only; omega
        · simp only; omega
        · exact turns_off w (fun j hj => (I.turned j hj).1) (.inl ⟨by omega, by omega⟩) x hx
      rw [this, w.count] at h2; cases h2
      rw [lit_toNat (n := c) (by omega), hi x h1, lit_toNat (n := k) (by omega)] at lt
      exact ⟨t, k, by omega, I, hi, cn⟩) _ _ ⟨[], 2, by omega, before, i2, cn2⟩ r2
  have ht : ∀ j ∈ t, j < c := fun j hj => (I.turned j hj).1
  have off0 : ∀ x ∈ [(heap + 8, 8), (heap + 32, 8)] ++ turnsW A t, A 0 + 10328 ≤ x.1 ∨ x.1 + x.2 ≤ A 0 := fun x hx => by
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · simp only; omega
    · simp only; omega
    · have g0 : growth = 10240 := rfl
      have := turns_off w ht (p := A 0) (n := 10328) (.inr (.inr (.inr (.inr ⟨0, c0, fun j hj => (I.turned j hj).2.other, Nat.le_refl _, by omega⟩)))) x hx
      exact this
  -- And after it.
  have pl := post_leaves
  split at pl
  · rename_i outs hs
    obtain ⟨o, ho, ε, eb, -, e0, K⟩ := sweep_words T Y I.keeps.flat (base := baseOf A D l) (ext := extOf L) (lay_on w (U := [0, 1]) (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact .inl rfl
        · exact .inr (.inr (.inr ⟨0, by omega, rfl⟩))) fun i j hi hj mi mj nij => by simp only [List.mem_cons, List.not_mem_nil, or_false] at mi mj; omega) ⟨fun r hr h1 h2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · omega
        · show aData + ((wd m2 (A 0 + aLen)).getD 0).toNat ≤ extOf L 1
          have h3 : L 0 ≤ 2 ^ 24 := w.walk.most 0 c0
          rw [I.keeps.wd F (by have : aLen = 80 := rfl; omega) (fun x hx => by have := off0 x hx; have : aLen = 80 := rfl; omega), w.walk.len 0 c0, Option.getD_some, lit_toNat (by omega)]
          show _ ≤ aData + L 0 + growth; omega, fun r hr h1 h2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · omega
        · exact a0.1⟩ (ws := [(wVault, .ptr 1 0)]) (fun x hx => by cases List.mem_singleton.1 hx; exact ⟨by decide, rfl, I.vault⟩) (fs := []) (fun _ h => by cases h) (fun _ h => by cases h) hs r3
    have ok := List.all_eq_true.mp pl o ho
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨un, cells⟩, rw_⟩ := ok
    have b0 : ε.base 0 = heap := K.lay.heap
    have b1 : ε.base 1 = A 0 := by rw [eb]; exact base_acct (i := 0) (by decide)
    have m0 : 0 ∈ [0, 1] := List.mem_cons_self
    have K3 : Keeps ([(heap, 32768)] ++ partsAt vaultParts (A 0)) m2 g' := by
      have fr := K.frame
      rw [e0] at fr
      refine fr.widen fun x hx => ?_
      obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hx
      rcases cells cl hc with h | h
      · refine ⟨(heap, 32768), List.mem_append_left _ (List.mem_singleton_self _), ?_⟩
        cases cl with
        | word => simp only [Cell.inHeap, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; obtain ⟨rfl, h⟩ := h; simp only [Cell.range, b0]; omega
        | gone => simp only [Cell.inHeap, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; obtain ⟨rfl, h⟩ := h; simp only [Cell.range, b0]; omega
        | tail => cases h
      · obtain ⟨y, hy, q⟩ := data_range b1 h
        exact ⟨y, List.mem_append_right _ hy, q⟩
    have K2 : Keeps ([(heap, 32768)] ++ recordsW A t) g m2 := I.keeps.widen fun x hx => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, turnsW, heapW] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | hx
      · exact ⟨_, List.mem_cons_self, by simp only; omega⟩
      · exact ⟨_, List.mem_cons_self, by simp only; omega⟩
      · exact ⟨_, List.mem_cons_self, by simp only; omega⟩
      · exact ⟨_, List.mem_cons_self, by simp only; omega⟩
      · exact ⟨_, List.mem_cons_self, by simp only; omega⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, Nat.le_refl _, Nat.le_refl _⟩
    have vtag0 : (g.load .b8 (.ofNat (A 0 + (aData + 0)))).getD 0 = Kit.word "SSQVAULT" := by
      rw [← I.tag, show m2.load .b8 (.ofNat (A 0 + (aData + 0))) = g.load .b8 (.ofNat (A 0 + (aData + 0))) from I.keeps.wd F (by omega) fun x hx => by have := off0 x hx; omega]
    refine ⟨t, I.turned, (K2.mono fun x hx => List.mem_append_left _ hx).trans (K3.mono fun x hx => ?_), ⟨ours, vtag0⟩, fun op x y hx hy => ?_,
      fun hV => (untouched K eb e0 (i := 0) (by decide) m0 (by decide) un (hV.kept I.keeps F (by omega) off0)).1, fun t' ht' => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
      · exact List.mem_append_right _ hx
    · obtain ⟨z, hz, le'⟩ := cnt op x y hx hy
      refine ⟨z, ?_, by omega⟩
      have vr : aData + vResolved + 8 ≤ 10328 := by decide
      have hx2 : wd m2 (A 0 + (aData + vResolved)) = some x := (I.keeps.wd F (by omega) fun x hx => by have := off0 x hx; omega).trans hx
      have at1 : ε.at_ 1 (aData + vResolved) = .ofNat (A 0 + (aData + vResolved)) := congrArg (fun a => UInt64.ofNat (a + _)) b1
      have := K.field (w := .b8) (r := 1) (by decide) (by decide) rw_ (y := x) (by rw [e0, at1]; exact hx2)
      rw [at1] at this
      refine this.trans (congrArg some ?_)
      show (ε.g0.load _ (.ofNat (ε.base 0 + _))).getD 0 = _
      rw [e0, b0, show heap + (rAt - heap) = rAt from rfl, show m2.load .b8 _ = _ from hz]; rfl
    simp only [untouches, Bool.and_eq_true, decide_eq_true_eq] at un
    refine tag_run (o := o.at_) K m0 e0 (decide_eq_true un.2) t' ?_
    have same : wd m2 tagAt = wd g tagAt := I.keeps.wd F (by omega) fun x hx => by
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · simp only; omega
      · simp only; omega
      · have e1 : tagAt = heap + 1176 := rfl
        have e2 : heap + 1176 ≤ tagAt ∧ tagAt + 8 ≤ heap + 1184 := by omega
        have e3 : Off (turnsW A t) tagAt 8 := turns_off w ht (.inr (.inr (.inl e2)))
        exact e3 x hx
    exact same.trans ht'
  · cases pl

/-- **The queue's turns leave the vault's port.** -/
theorem resolve_leaves (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {n d : Nat} (r : resolve.eval S statements (n + 1) d g = .ok g') {P : Port} {rent : Nat} (hV : Held P rent g (A 0)) :
    Held P rent g' (A 0) ∧ TagSame g g' := by
  obtain ⟨-, -, -, -, -, held, tag⟩ := resolve_turns T Y B r
  exact ⟨held hV, tag⟩
end

#assert_std_axioms resolve_start resolve_turns resolve_leaves
end SolanaLift.Vault
