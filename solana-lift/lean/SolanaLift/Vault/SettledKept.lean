-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.RecordsKept
import SolanaLift.Vault.Stages
import SolanaLift.Vault.ToldKept
import Dsig.Tooth

/-!
# A settlement keeps the records, whoever certifies

`settle_run` identifies the exact settlement. Its projection `settle_kept` supplies the common handler invariant. A settlement of any vault is the model's (`Acts.settle`) and leaves all its records right: of entries alone, of a committee or of stakers, with a step ledger or without. The handler is run
on symbols from its beginning to its end, for each way in which its accounts can be the same, in a few legs (`legs`): between two of them the states go that contradict themselves.

* The signatures and the chain's tip are run through as pieces of which only is asked where they write (`signedJ`, `tipJ`): the model's settlement asks for neither.
* The root over the exits, the sum of a slot and a wait, and the making of the new record are pieces that are told (`Act.piece`): `Ran.root`, `Ran.adds` and `Ran.record` say what they did. So are the vault's trail and its
  history, of which `SettledHistory` says it.
* Where the vault names a step ledger the exits are those that the check was told. Where it names none there is the word of who certified alone, so there `HeaderSays` is asked of the run: that the header
  is of some exits.
* Batches that settle at once are one settlement of the model, with all their exits. In the list of the batches the first of them has the exits and the others have none, and so have the records.
* `settle_foot`: what it did to the accounts of its transaction asks neither for that nor for right books, so another vault's books do not depend on it.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

/-! ## A run in legs -/

/-- Of one test it was found that it holds and that it does not. -/
def contra (s : Sym) : Bool := s.facts.any fun
  | [⟨.ne, a, b, x⟩] => s.facts.contains [⟨.eq, a, b, x⟩]
  | _ => false

/-- One part of the text after another. States that cannot be go after each. -/
def legs (U : List Nat) (J : List Join) (n : Nat) : List (List Stm) → Trail → Option (List Trail)
  | [], a => some [a]
  | p :: ps, a => (sweep U J n ⟨⟨a.at_.sym, a.at_.log, p⟩, a.evs⟩).bind fun outs =>
    let outs := outs.filter fun o => !(contra o.at_.sym || absurd_ o.at_.sym)
    if outs.all (·.tight) then (outs.mapM (legs U J n ps)).map List.flatten else none

/-- What a handler begins with, and that it has `n` accounts. -/
def beginsAt (K : List Nat) (who : Nat → Nat) (n : Nat) : Sym := { begins K who with cells := .word .b8 0 (countAt - heap) (.lit (.ofNat n)) :: (begins K who).cells }

/-- In each of these shapes, each state that the legs come to is as `ok` says. -/
def legsIn (ls : List (List Nat)) (K : List Nat) (n : Nat) (J : List Join) (ps : List (List Stm)) (ok : (Nat → Nat) → Trail → Bool) : Bool := ls.all fun l =>
  match legs (regionsOf K (whoAt K l)) J 4000 ps ⟨⟨beginsAt K (whoAt K l) n, [], []⟩, []⟩ with
  | some outs => outs.all (ok (whoAt K l))
  | none => false

section
variable {S : Runtime} {ε : Env} {U : List Nat} {s : Sym} {g0 g g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat}

theorem not_contra (H : Holds ε U s g) : contra s = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨m, hm, h⟩ := List.any_eq_true.1 h
  split at h
  · rename_i a b x
    have f1 := H.fact hm
    have f2 := H.fact (List.contains_iff_mem.1 h)
    simp only [Fact.holds, evalJcc64] at f1 f2
    have f1 : (!(a.val ε == b.val ε)) = x := f1
    rw [← f2] at f1
    cases h : (a.val ε == b.val ε) <;> rw [h] at f1 <;> cases f1
  · cases h

theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ a ∈ l, ∃ b ∈ l', f a = some b
  | [], _, _, a, ha => by cases ha
  | x :: l, l', h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hs, rfl⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨y, List.mem_cons_self, hy⟩
    · obtain ⟨b, h1, h2⟩ := mapM_get hs a ha; exact ⟨b, List.mem_cons_of_mem _ h1, h2⟩

theorem legs_ok (T : Tidy' S) (Y : SystemDoes S) {J : List Join} {n : Nat} : ∀ (ps : List (List Stm)) {a : Trail} {outs : List Trail} {ε : Env} {g : GuestMem}, legs U J n ps a = some outs → a.tight = true →
    Holds ε U a.at_.sym g → Ground ε U → (∀ c ∈ a.at_.log, c.holds S ε U) → (∀ e ∈ a.evs, e.holds S ε U) → Runs S statements ps.flatten g g' →
      ∃ o ∈ outs, ∃ ε', ε'.base = ε.base ∧ ε'.ext = ε.ext ∧ ε'.g0 = ε.g0 ∧ Holds ε' U o.at_.sym g' ∧ (∀ c ∈ o.at_.log, c.holds S ε' U) ∧ ∀ e ∈ o.evs, e.holds S ε' U
  | [], a, outs, ε, g, h, _, H, _, l, v, r => by
    cases h; cases r
    exact ⟨a, List.mem_singleton_self _, ε, rfl, rfl, rfl, H, l, v⟩
  | p :: ps, a, outs, ε, g, h, t, H, gd, l, v, r => by
    simp only [legs, Option.bind_eq_some_iff] at h
    obtain ⟨os, ho, h⟩ := h
    split at h
    · rename_i tt
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls, hl, rfl⟩ := h
      obtain ⟨m, r1, r2⟩ := Runs.cut (a := p) (b := ps.flatten) r
      obtain ⟨o, hm, ε1, G, H1, l1, v1⟩ := sweep_sound T Y n ho t H gd l v r1
      have hf : o ∈ os.filter fun o => !(contra o.at_.sym || absurd_ o.at_.sym) := List.mem_filter.2 ⟨hm, by rw [not_contra H1, not_absurd H1]; rfl⟩
      obtain ⟨x, hx, e⟩ := mapM_get hl o hf
      obtain ⟨o', ho', ε2, b1, b2, b3, rest⟩ := legs_ok T Y ps e (List.all_eq_true.mp tt o hf) H1 (gd.grows G) l1 v1 r2
      exact ⟨o', List.mem_flatten.2 ⟨x, hx, ho'⟩, ε2, b1.trans G.base, b2.trans G.ext, b3.trans G.g0, rest⟩
    · cases h

/-- **A run in legs whose last is one piece that is told**: `e` says what it began with, the memory `m`, and what it ends with is what the run ends with. -/
theorem legs_told (T : Tidy' S) (Y : SystemDoes S) {J : List Join} {j : Join} {n : Nat} {x y : Stm} (hj : (J.find? fun j => j.stm = .seq x y) = some j) (tl : j.told = true) :
    ∀ (ps : List (List Stm)) {a : Trail} {outs : List Trail} {ε : Env} {g : GuestMem}, legs U J (n + 2) (ps ++ [[.seq x y]]) a = some outs → a.tight = true → Holds ε U a.at_.sym g → Ground ε U → (∀ c ∈ a.at_.log, c.holds S ε U) →
      (∀ e ∈ a.evs, e.holds S ε U) → Runs S statements (ps.flatten ++ [.seq x y]) g g' → ∃ o ∈ outs, ∃ ε' e es m, ε'.base = ε.base ∧ ε'.ext = ε.ext ∧ ε'.g0 = ε.g0 ∧ Holds ε' U o.at_.sym g' ∧ (∀ c ∈ o.at_.log, c.holds S ε' U) ∧
        (∀ e ∈ o.evs, e.holds S ε' U) ∧ o.evs = e :: es ∧ e.act = .piece (.seq x y) ∧ Holds ε' U ⟨e.cells, [], e.given⟩ m ∧ Runs S statements [.seq x y] m g'
  | [], a, outs, ε, g, h, t, H, gd, l, v, r => by
    simp only [List.nil_append, legs, Option.bind_eq_some_iff] at h
    obtain ⟨os, ho, h⟩ := h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls, hl, rfl⟩ := h
      have one : ∀ o ∈ os, o.evs = ⟨.piece j.stm, a.at_.sym.cells, a.at_.sym.given, j.names⟩ :: a.evs := by
        have z := ho
        unfold sweep at z
        dsimp only at z
        rw [hj] at z
        dsimp only at z
        split at z
        · simp only [Option.bind_eq_some_iff] at z
          obtain ⟨l', -, z⟩ := z
          split at z
          · unfold sweep at z
            cases z
            intro o ho
            cases List.mem_singleton.1 ho
            simp only [Join.tell, tl, ite_true]
          · cases z
        · cases z
      obtain ⟨o, hm, ε1, G, H1, l1, v1⟩ := sweep_sound T Y (n + 2) ho t H gd l v r
      have hf : o ∈ os.filter fun o => !(contra o.at_.sym || absurd_ o.at_.sym) := List.mem_filter.2 ⟨hm, by rw [not_contra H1, not_absurd H1]; rfl⟩
      obtain ⟨z, hz, e⟩ := mapM_get hl o hf
      cases e
      have sc := t
      simp only [Trail.tight, Sym.scoped, Bool.and_eq_true] at sc
      refine ⟨o, List.mem_flatten.2 ⟨_, hz, List.mem_singleton_self _⟩, ε1, _, _, g, G.base, G.ext, G.g0, H1, l1, v1, one o hm, ?_, G.holds (s := ⟨a.at_.sym.cells, [], a.at_.sym.given⟩) ⟨H.flat, H.flat0, H.lay, H.reads, H.frame, fun _ h => by cases h⟩ sc.1.1.1 rfl, r⟩
      exact congrArg Act.piece (by simpa using List.find?_some hj)
    · cases h
  | p :: ps, a, outs, ε, g, h, t, H, gd, l, v, r => by
    simp only [List.cons_append, legs, Option.bind_eq_some_iff] at h
    obtain ⟨os, ho, h⟩ := h
    split at h
    · rename_i tt
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls, hl, rfl⟩ := h
      obtain ⟨m, r1, r2⟩ := Runs.cut (a := p) (b := ps.flatten ++ [.seq x y]) (by rw [← List.append_assoc]; exact r)
      obtain ⟨o, hm, ε1, G, H1, l1, v1⟩ := sweep_sound T Y (n + 2) ho t H gd l v r1
      have hf : o ∈ os.filter fun o => !(contra o.at_.sym || absurd_ o.at_.sym) := List.mem_filter.2 ⟨hm, by rw [not_contra H1, not_absurd H1]; rfl⟩
      obtain ⟨z, hz, e⟩ := mapM_get hl o hf
      obtain ⟨o', ho', ε2, e', es, m', b1, b2, b3, rest⟩ := legs_told T Y hj tl ps e (List.all_eq_true.mp tt o hf) H1 (gd.grows G) l1 v1 r2
      exact ⟨o', List.mem_flatten.2 ⟨z, hz, ho'⟩, ε2, e', es, m', b1.trans G.base, b2.trans G.ext, b3.trans G.g0, rest⟩
    · cases h

theorem begins_tight {K : List Nat} {n : Nat} : Trail.tight ⟨⟨beginsAt K who n, [], []⟩, []⟩ = true := by
  simp only [Trail.tight, Sym.scoped, beginsAt, begins, List.all_cons, List.all_nil, List.all_map, Bool.and_true, Bool.and_eq_true]
  exact ⟨rfl, rfl, rfl, List.all_eq_true.mpr fun _ _ => rfl⟩

/-- **A run in legs**, as `sweepsOf_ok`, of a handler that has `c` accounts, up to a last piece that is told. -/
theorem legsOf_told (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {K : List Nat} (nd : K.Nodup) (lt : ∀ i ∈ K, i < c) {J : List Join} {j : Join} {x y : Stm} (hj : (J.find? fun j => j.stm = .seq x y) = some j) (tl : j.told = true)
    {ps : List (List Stm)} {ok : (Nat → Nat) → Trail → Bool} (e : legsIn (shapes K.length) K c J (ps ++ [[.seq x y]]) ok = true) (r : Runs S statements (ps.flatten ++ [.seq x y]) g g') :
    ∃ who o ε e es m, SameOf K A who ∧ ok who o = true ∧ ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧ Holds ε (regionsOf K who) o.at_.sym g' ∧ (∀ x ∈ o.at_.log, x.holds S ε (regionsOf K who)) ∧
      (∀ e ∈ o.evs, e.holds S ε (regionsOf K who)) ∧ o.evs = e :: es ∧ e.act = .piece (.seq x y) ∧ Holds ε (regionsOf K who) ⟨e.cells, [], e.given⟩ m ∧ Runs S statements [.seq x y] m g' := by
  obtain ⟨w, hw, q⟩ := shapedOf A nd
  have := List.all_eq_true.mp e w hw
  split at this
  · rename_i outs ho
    have H0 := (begins_holds B.flat B.walked lt q).know (r := 0) (o := countAt - heap) (v := .lit (.ofNat c)) fun z hz => by
      have hz : wd g countAt = some z := hz
      rw [B.walked.count] at hz; exact (Option.some.inj hz).symm
    obtain ⟨o, hm, ε, e, es, m, e1, e2, e3, r⟩ := legs_told T Y (n := 3998) hj tl ps ho begins_tight H0 (ground B lt) (fun _ h => by cases h) (fun _ h => by cases h) r
    exact ⟨_, o, ε, e, es, m, q, List.all_eq_true.mp this o hm, e1, e2, e3, r⟩
  · cases this
end

/-- The first `n` of the statements that follow one another in it, and what comes after them as one. -/
def Stm.heads : Nat → Stm → List Stm
  | n + 1, .seq a b => a :: b.heads n
  | _, s => [s]

namespace Settle
open SealedQueue (wWord wI)

/-! ## The settlement, on symbols -/

/-- Where the signatures' check writes: not where the vault is noted, nor the digest of the header. -/
def signedO : List Span := [heapAt own 32, heapAt (own + 40) 160, heapAt wWord 48, heapAt yFound 48, heapAt slices 192, heapAt names 32]
def signedJ : List Join := { stm := certified, outs := signedO } :: certified.loops.map fun s => { stm := s, outs := [heapAt wI 48] }
def tipO : List Span := [heapAt tOld 128]
def tipJ : List Join := { stm := tipTests, outs := tipO } :: (spanF.loops ++ spanF.branches).map fun s => { stm := s, outs := tipO }
def rootNotes : List (Nat × Nat) := (List.range 4).map fun j => (0, zRoot - heap + 8 * j)
def rootO : List Span := exitsW.map fun w => heapAt w.1 w.2
def rootJ : List Join := { stm := exitsRoot, outs := rootO, names := rootNotes, told := true } :: (exitsRoot.loops ++ exitsRoot.branches).map fun s => { stm := s, outs := rootO }
def waited (o : Nat) : Stm := addTo zUntil (field vault o)
def addJ (o : Nat) : Join := { stm := waited o, outs := [heapAt zUntil 8], names := [(0, zUntil - heap)], told := true }
/-- The making of the new record's account. -/
def createStm : Stm := create (at_ zProver) (at_ zRecord) [(lit (nameAt 0), 8), (vault + lit aKey, 32), (vault + lit (aData + vSeq), 8)] (lit batchLen)
def batchNotes : List (Nat × Nat) := (3, aLen) :: (List.range 4).map (fun j => (3, aOwner + 8 * j)) ++ (List.range 4).map (fun j => (3, sf bClaimed + 8 * j)) ++ [(3, aLamports)]
def createJ : Join := { stm := createStm, outs := createOuts 1 3 batchLen, names := batchNotes, told := true }
/-- The vault's trail over the digests that are brought, and what is noted of it. -/
def digestNotes (p : Nat) : List (Nat × Nat) := (List.range 4).map fun j => (0, p - heap + 8 * j)
def rolledO : List Span := [heapAt zTrail 32, heapAt (nameAt 0) 8, heapAt yI 8, heapAt slices 192]
def rolledJ : List Join := { stm := rolled, outs := rolledO, names := digestNotes zTrail, told := true } :: rolled.loops.map fun s => { stm := s, outs := rolledO }
/-- What is asked of a batch that comes alone: it writes nothing. -/
def aloneJ : List Join := [same 493 50 ixd vault hPre (aData + vState), asTheHeader].map fun s => { stm := .unless (Kit.ne (at_ zMany) 0) s, outs := [] }
/-- Where the history is written. -/
def ringAt := aData + vEntries + 1
def historyO : List Span := [heapAt zAt 8, heapAt yI 8, ⟨2, ringAt, some 8192⟩]
def historyJ : Join := { stm := history, outs := historyO, told := true }
def settleJ : List Join := signedJ ++ tipJ ++ rootJ ++ [addJ vWindow, addJ vKeys, createJ] ++ rolledJ ++ aloneJ ++ historyJ :: history.loops.map fun s => { stm := s, outs := historyO, names := [(0, yI - heap)] }

/-- The text, with what it does last, the history, as one. -/
def text : List Stm := settle.heads 37
def settleLegs : List (List Stm) := [text.take 17, (text.drop 17).take 5, (text.drop 22).take 4, (text.drop 26).take 1, (text.drop 27).take 10]
theorem legs_text : settleLegs.flatten ++ [history] = text := by decide +kernel

/-! ### What is asked of each state that it ends in -/

def hasF (o : Trail) (f : Fact) : Bool := [f] ∈ o.at_.sym.facts
def lk (o : Trail) (q : Nat) : Option V := Sym.look .b8 2 (aData + q) o.at_.sym.cells
def stays : List Nat := fields.filter (fun x => !moved_.contains x) ++ [vResolved, vClaimed, vKeys]
/-- How many batches there are before the header's that have not settled; and where the data without their digests end. -/
def manyV : V := .bin .sub (hd hSeq) (was 2 vSeq)
def longV : V := .bin .sub (.old .b8 0 (lenAt - heap)) (.bin .lsh manyV (.lit 5))
/-- The vault's words, by those of the header and its own, and `tot`, which is paid. -/
def portSays (tot : V) (o : Trail) : Bool :=
  hasF o ⟨.eq, .old .b1 2 (aData + vFrozen), .lit 0, true⟩ && hasF o ⟨.le, was 2 vInbox, hd hInbox, true⟩ && hasF o ⟨.le, hd hInbox, was 2 vResolved, true⟩ && hasF o ⟨.le, tot, .bin .sub Life.most (was 2 vExited), true⟩ &&
  hasF o ⟨.ne, hd hSeq, Life.most, true⟩ && hasF o ⟨.lt, .lit (.ofNat headerLen), .old .b8 0 (lenAt - heap), true⟩ &&
  lk o vExited = some (.bin .add (was 2 vExited) tot) && lk o vInbox = some (hd hInbox) && lk o vSeq = some (.bin .add (hd hSeq) (.lit 1)) &&
  (List.range 4).all (fun j => lk o (vState + 8 * j) = some (hd (hPost + 8 * j))) && keeps o.at_.sym 2 stays &&
  Sym.look .b1 2 (aData + vFrozen) o.at_.sym.cells = some (.old .b1 2 (aData + vFrozen)) && Sym.look .b8 2 aLamports o.at_.sym.cells = some (.old .b8 2 aLamports) && tagFree o.at_ &&
  hasF o ⟨.le, was 2 vSeq, hd hSeq, true⟩ && hasF o ⟨.lt, manyV, .lit (.ofNat mostAtOnce), true⟩

/-- The slot that is written is the one that the clock gave. -/
def clockIs (o : Trail) : Bool := match lk o vSettled with
  | some (.new k) => o.at_.log.any fun c => c.name = sysClock && c.args = [.lit (.ofNat clockAt)] && c.given = k && c.notes[0]? = some (0, clockAt - heap)
  | _ => false

/-- The last entry taken is at the address of its number, which is one less than how many are taken. -/
def lastAt (c : Call) (o : Trail) : Bool :=
  let h (p : Nat) (u : V) : Bool := Sym.look .b8 0 (p - heap) c.cells = some u
  c.name = sysFindPda && c.args = [.lit (.ofNat slices), .lit (.ofNat 3), .ptr rProg 0, .lit (.ofNat pdaAt), .lit (.ofNat bumpAt)] && c.cells.all Cell.inHeap &&
  c.notes = (List.range 4).map (fun j => (0, pdaAt - heap + 8 * j)) && h (nameAt 0) (.lit (word "SSQDEPST")) && h slices (.lit (.ofNat (nameAt 0))) && h (slices + 8) (.lit 8) && h (slices + 16) (.ptr 2 aKey) &&
  h (slices + 24) (.lit 32) && h (slices + 32) (.lit (.ofNat zUntil)) && h (slices + 40) (.lit 8) && h zUntil lastV && (List.range 4).all fun j => hasF o ⟨.eq, .old .b8 4 (aKey + 8 * j), .new (c.given + j), true⟩
def takenIs (tot : V) (o : Trail) : Bool := match lk o vTaken with
  | some s => hasF o ⟨.le, .bin .add (was 2 vExited) tot, s, true⟩ && ((s = was 2 vTaken && hasF o ⟨.eq, hd hInbox, was 2 vInbox, true⟩) ||
      (s = was 4 dSum && hasF o ⟨.eq, hd hInbox, was 2 vInbox, false⟩ && (List.range 4).all (fun j => hasF o ⟨.eq, .old .b8 4 (aOwner + 8 * j), .old .b8 rProg (8 * j), true⟩) && o.at_.log.any fun c => lastAt c o))
  | none => false

/-- The word at `o` of the vault was added to `x`, in the event `e`. -/
def addsTo (e : Ev) (x : V) (o : Nat) : Bool := e.act = .piece (waited o) && e.notes = [(0, zUntil - heap)] && Sym.look .b8 0 (zUntil - heap) e.cells = some x && Sym.look .b8 0 (xVault - heap) e.cells = some (.ptr 2 0) &&
  Sym.look .b8 2 (aData + o) e.cells = some (was 2 o)
/-- Nothing waits; or the first that does, in place `f`, waits no longer than it may. -/
def waitIs (f : Nat) (o : Trail) : Bool := hasF o ⟨.ge, hd hInbox, was 2 vDeposits, true⟩ ||
  (named f (word "SSQDEPST") o && entryAt 2 f o && hasF o ⟨.eq, was f dIndex, hd hInbox, true⟩ && o.evs.any fun e => addsTo e (was f dSlot) vWindow && o.evs.any fun e' => addsTo e' (.new e.given) vKeys &&
    match lk o vSettled with | some t => hasF o ⟨.le, t, .new e'.given, true⟩ | none => false)

/-- The check, account 7, is of this program and of the vault's next batch, and `e` the computing of the root over the exits that it was told. -/
def rootIs (e : Ev) (o : Trail) : Bool := named 8 checkTag o && hasF o ⟨.eq, ck (bw bSeq), was 2 vSeq, true⟩ &&
  (List.range 4).all (fun j => hasF o ⟨.eq, ck (bw bVault + 8 * j), hd (hInstance + 8 * j), true⟩ && hasF o ⟨.eq, hd (hInstance + 8 * j), .old .b8 2 (aKey + 8 * j), true⟩) &&
  e.act = .piece exitsRoot && e.notes = rootNotes && e.cells.all Cell.inHeap && Sym.look .b8 0 (yCheck - heap) e.cells = some (.ptr 8 0)
/-- The vault names no step ledger, and does not say that its batches are of entries alone. -/
def ledgerV : V := .bin .or (.bin .or (was 2 vExecution) (was 2 (vExecution + 8))) (.bin .or (was 2 (vExecution + 16)) (was 2 (vExecution + 24)))
def noLedger (o : Trail) : Bool := hasF o ⟨.eq, ledgerV, .lit 0, true⟩

/-- What `createF` is called with, from the state of the event `e`. -/
def makes (U : List Nat) (e : Ev) : Bool := match through U statements [4] 400 20 ⟨⟨e.cells, [], e.given⟩, [], [createStm]⟩ with
  | some [o] => o.rest = [.call 4] && o.sym.cells.all Cell.inHeap && knows o batchWs && knows o [(idAt, .ptr rProg 0), (cPayer, .ptr 1 0), (cTarget, .ptr 3 0), (cSeeds, .lit 3), (cLen, .lit 176)]
  | _ => false
/-- The new record, in place 3, was made by the event `e`, for exits of `tot` lamports with the root `rt`. -/
def recordIs (U : List Nat) (tot : V) (rt : Nat → V) (o : Trail) : Bool := o.evs.any fun e =>
  let l (q : Nat) : Option V := Sym.look .b8 3 q o.at_.sym.cells
  e.act = .piece createStm && e.notes = batchNotes && makes U e && l (aData + 0) = some (.lit (word "SSQBATCH")) && l aLen = some (.new e.given) && l (sf bLeft) = some tot && l aLamports = some (.new (e.given + 9)) &&
    (List.range 4).all fun j => l (aOwner + 8 * j) = some (.new (e.given + 1 + j)) && l (sf bClaimed + 8 * j) = some (.new (e.given + 5 + j)) && l (sf bExits + 8 * j) = some (rt j)
/-- Who pays for an account that is made has no data. -/
def payerBare : Fact := ⟨.eq, .old .b8 1 aLen, .lit 0, true⟩
def withBare (o : Trail) : Trail := { o with at_ := { o.at_ with sym := { o.at_.sym with facts := [payerBare] :: o.at_.sym.facts } } }

def isRecord (r : Nat) (_ : Trail) : Bool := r == 3
def restIs (K : List Nat) (who : Nat → Nat) (tot : V) (rt : Nat → V) (o : Trail) : Bool :=
  (hasF o ⟨.eq, tot, .lit 0, true⟩ && tidy (who 1 + 1) K who (fun _ _ => false) o) || (hasF o ⟨.eq, tot, .lit 0, false⟩ && recordIs (regionsOf K who) tot rt o && tidy (who 1 + 1) K who isRecord (withBare o))

/-! The history: of the last thing that the run did, `e`, what it began with. -/

/-- The write is in a region of `U`, that of the vault or another but the instruction's data, and not in the vault's history. -/
def Cell.besideRing (U : List Nat) : Cell → Bool
  | .word w r o _ => U.contains r && r ≤ 32 && decide (o + size w ≤ room r) && (r != 2 || decide (o + size w ≤ ringAt ∨ ringAt + 8192 ≤ o))
  | .gone r o n => U.contains r && r ≤ 32 && decide (o + n ≤ room r) && (r != 2 || decide (o + n ≤ ringAt ∨ ringAt + 8192 ≤ o))
  | .tail r o => U.contains r && r ≤ 32 && decide (o ≤ room r) && r != 2
/-- The words of the heap that a piece finds. -/
def finds (e : List Cell) (l : List (Nat × V)) : Bool := l.all fun x => decide (heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768) && Sym.look .b8 0 (x.1 - heap) e = some x.2
def broughtWs : List (Nat × V) := [(dataAt, .ptr rData 0), (xVault, .ptr 2 0), (zMany, manyV), (zLong, longV)]
def given4 (p k : Nat) : List (Nat × V) := (List.range 4).map fun j => (p + 8 * j, .new (k + j))
/-- A hash of the slices `ws` to `out`, all before it in the heap. -/
def hashIs (c : Call) (out n : Nat) (ws : List (Nat × V)) : Bool :=
  c.name = sysKeccak && c.args = [.lit (.ofNat slices), .lit (.ofNat n), .lit (.ofNat out)] && c.cells.all Cell.inHeap && c.notes = digestNotes out && finds c.cells ws
/-- The header's digest; the trail over those that are brought, which is the header's; and that after the header's own. -/
def headIs (c : Call) : Bool := hashIs c zDigest 2 [(nameAt 0, .lit (word "SSQHEAD3")), (slices, .lit (.ofNat (nameAt 0))), (slices + 8, .lit 8), (slices + 16, .ptr rData 1), (slices + 24, .lit (.ofNat headerLen))]
def rolledIs (r : Ev) (o : Trail) : Bool := r.act = .piece rolled && r.notes = digestNotes zTrail && r.cells.all Cell.inHeap && finds r.cells broughtWs && (List.range 4).all fun j => hasF o ⟨.eq, .new (r.given + j), hd (hTrail + 8 * j), true⟩
def trailIs (c d : Call) (r : Ev) : Bool :=
  hashIs c zTrail 3 ([(nameAt 0, .lit (word "SSQTRAIL")), (slices, .lit (.ofNat (nameAt 0))), (slices + 8, .lit 8), (slices + 16, .lit (.ofNat zTrail)), (slices + 24, .lit 32), (slices + 32, .lit (.ofNat zDigest)), (slices + 40, .lit 32)] ++
    given4 zTrail r.given ++ given4 zDigest d.given)
/-- Where the header's digest goes. -/
def ownPlace : V := .bin .add (.ptr 2 (vEntries + 1)) (.bin .lsh (.bin .and (hd hSeq) (.lit 255)) (.lit 5))
def historyIs (U : List Nat) (o : Trail) : Bool := match o.evs with
  | [] => false
  | e :: evs => hasF o ⟨.lt, .bin .add (.lit (.ofNat headerLen)) (.bin .lsh manyV (.lit 5)), .old .b8 0 (lenAt - heap), true⟩ && e.act = .piece history && e.cells.all (Cell.besideRing U) && finds e.cells (broughtWs ++ [(zBatch, ownPlace)]) && evs.any fun r => rolledIs r o && o.at_.log.any fun d => headIs d && finds e.cells (given4 zDigest d.given) &&
      o.at_.log.any fun c => trailIs c d r && (List.range 4).all fun j => lk o (vLastBatch + 8 * j) = some (.new (c.given + j))

def K7 : List Nat := [0, 1, 2, 3, 4]
def K8 : List Nat := [0, 1, 2, 3, 4, 7]
def settledSays (K : List Nat) (who : Nat → Nat) (tot : V) (rt : Nat → V) (o : Trail) : Bool :=
  who 0 = 0 && who 1 = 1 && who 2 = 2 && who 3 = 3 && portSays tot o && clockIs o && takenIs tot o && waitIs (who 4 + 1) o && restIs K who tot rt o
/-- With no check it is the header that says what is paid, and its batch comes alone. -/
def headRoot (j : Nat) : V := hd (hExits + 8 * j)
def says7 (who : Nat → Nat) (o : Trail) : Bool := settledSays K7 who (hd hTotal) headRoot o && noLedger o && hasF o ⟨.eq, manyV, .lit 0, true⟩ && historyIs (regionsOf K7 who) o
def toldRoot (e : Ev) (j : Nat) : V := .new (e.given + j)
def says8 (who : Nat → Nat) (o : Trail) : Bool := who 7 = 7 && historyIs (regionsOf K8 who) o && o.evs.any fun e => rootIs e o && settledSays K8 who (ck (bw bTotal)) (toldRoot e) o
end Settle

/-! ## What a run says that has ended -/

/-- Eight bytes that are zero are the word zero. -/
theorem word_of_zeros {m : GuestMem} (F : Flat m) {p : Nat} {x : UInt64} (hx : wd m p = some x) (h : ∀ k, k < 8 → (memOf m).byte (.ofNat (p + k)) = 0) : x = 0 := by
  have a := wAt_load F hx
  refine leB_inj ?_
  rw [← a, ← bytes_word]
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.1 hk
  rw [← UInt64.ofNat_add, h k hk]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem zeros_of_word {m : GuestMem} (F : Flat m) {p : Nat} (hx : wd m p = some 0) {k : Nat} (hk : k < 8) : (memOf m).byte (.ofNat (p + k)) = 0 := by
  have a := wAt_load F hx
  have b := bytes_word m (.ofNat p)
  rw [a] at b
  have := congrArg (fun l : List UInt8 => l[k]?) b
  simp only [bytesAt, leB, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at this
  rw [ofNat_add] at this
  rw [this]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Two places with the same four words have the same digest. -/
theorem dg_same {m m' : GuestMem} (F : Flat m) (F' : Flat m') {a a' : Nat} (h : ∀ j, j < 4 → ∃ x, wd m (a + 8 * j) = some x ∧ wd m' (a' + 8 * j) = some x) : dgOf m (.ofNat a) = dgOf m' (.ofNat a') :=
  Life.dg4_congr fun j hj => by
    obtain ⟨x, h1, h2⟩ := h j hj
    rw [ofNat_add, ofNat_add, wAt_load F h1, wAt_load F' h2]

namespace Settle
/-- **The header, whose data begin at `D`, is of a batch with the exits `es`**: its total is theirs, and its root that of the tree over them, for the vault at `a` and the number of its next batch. -/
structure HeaderOf (K : List UInt8 → Nat → UInt64) (g : GuestMem) (a D : Nat) (es : List Exit) : Prop where
  few : es.length ≤ 256
  total : ∃ x, wd g (D + hTotal) = some x ∧ x.toNat = amt (Life.flows es)
  root : dgOf g (.ofNat (D + hExits)) = treeRoot (nodeH K) 8 (leaves K (dgOf g (.ofNat (a + aKey))) (wAt g (.ofNat (a + (aData + vSeq)))) es)

/-- **What a settlement pays**, `tot` lamports under the root `rt`, is the exits `es`, for the vault at `a` and the number of its next batch. -/
structure PaysThese (K : List UInt8 → Nat → UInt64) (g : GuestMem) (a : Nat) (tot : UInt64) (rt : Nat → UInt64) (es : List Exit) : Prop where
  few : es.length ≤ 256
  total : tot.toNat = amt (Life.flows es)
  root : dg4 rt = treeRoot (nodeH K) 8 (leaves K (dgOf g (.ofNat (a + aKey))) (wAt g (.ofNat (a + (aData + vSeq)))) es)

/-- A run that ended in the state `o`. -/
structure Ran (S : Runtime) (g0 g g' : GuestMem) (c D l : Nat) (A L : Nat → Nat) (ε : Env) (U : List Nat) (o : Trail) : Prop where
  began : Began g0 g c A L D l
  whole : Whole g D l
  base : ε.base = baseOf A D l
  start : ε.g0 = g
  heap0 : 0 ∈ U
  prog : rProg ∈ U
  long : headerLen < l
  wide : ε.Long U
  holds : Holds ε U o.at_.sym g'
  log : ∀ x ∈ o.at_.log, x.holds S ε U
  evs : ∀ e ∈ o.evs, e.holds S ε U

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g0 g g' m : GuestMem} {c D l : Nat} {A L : Nat → Nat} {ε : Env} {U : List Nat} {o : Trail} (R : Ran S g0 g g' c D l A L ε U o)
include R

theorem Ran.roomy : Roomy 32768 ε.g0 := by rw [R.start]; obtain ⟨y, hy⟩ := R.whole.heap; exact roomy_of R.began.flat (o := 32760) (by decide) hy
theorem Ran.heapw {s : Sym} (H : Holds ε U s m) {p : Nat} {v : V} (a : heap ≤ p) (b : p + 8 ≤ heap + 32768) (hl : Sym.look .b8 0 (p - heap) s.cells = some v) : wd m p = some (v.val ε) :=
  H.heap_word R.heap0 R.roomy (Nat.le_refl _) a b hl
theorem Ran.eq {a b : V} (h : hasF o ⟨.eq, a, b, true⟩ = true) : a.val ε = b.val ε := by
  have := R.holds.fact (of_decide_eq_true h); simpa [Fact.holds, evalJcc64] using this
theorem Ran.ne {a b : V} (h : hasF o ⟨.eq, a, b, false⟩ = true) : a.val ε ≠ b.val ε := by
  have := R.holds.fact (of_decide_eq_true h); simpa [Fact.holds, evalJcc64] using this
theorem Ran.le {a b : V} (h : hasF o ⟨.le, a, b, true⟩ = true) : (a.val ε).toNat ≤ (b.val ε).toNat := by
  have := R.holds.fact (of_decide_eq_true h); simpa [Fact.holds, evalJcc64, UInt64.le_iff_toNat_le] using this
theorem Ran.ge {a b : V} (h : hasF o ⟨.ge, a, b, true⟩ = true) : (b.val ε).toNat ≤ (a.val ε).toNat := by
  have := R.holds.fact (of_decide_eq_true h); simpa [Fact.holds, evalJcc64, UInt64.le_iff_toNat_le] using this
/-- A word of the header. -/
theorem Ran.head {q : Nat} (hq : q + 8 ≤ 443) : wd g (D + q) = some ((hd q).val ε) := by
  have := R.long; have hl : headerLen = 442 := rfl
  have := R.began.walked.low; have := R.began.walked.high
  have i0 : input = 17179869184 := rfl
  obtain ⟨y, hy⟩ := R.whole.input
  obtain ⟨x, hx⟩ := load_below R.began.flat (q := D + l + 24) hy (by omega) (w := .b8) (p := D + q) (by simp only [size]; omega) (.inl (by omega))
  have e : ε.at_ rData q = .ofNat (D + q) := congrArg (fun a => UInt64.ofNat (a + q)) (by rw [R.base]; rfl)
  show g.load .b8 _ = some ((ε.g0.load .b8 (ε.at_ rData q)).getD 0)
  rw [e, R.start, hx]; rfl
omit R in
/-- A word that was noted in the heap or an account. -/
theorem noted {gv : UInt64} {me : GuestMem} {r q p : Nat} {x : UInt64} (e : gv = (me.load .b8 (ε.at_ r q)).getD 0) (hp : ε.base r + q = p) (hx : wd me p = some x) : gv = x := by
  rw [e, show ε.at_ r q = .ofNat p from congrArg UInt64.ofNat hp, show me.load .b8 _ = _ from hx]; rfl

/-- The slot that is written is the one that the runtime told. -/
theorem Ran.clock (h : clockIs o = true) (T : Tidy' S) : ∃ t : V, lk o vSettled = some t ∧ Clock S (t.val ε).toNat := by
  unfold clockIs at h
  split at h
  · rename_i k e
    obtain ⟨cl, hc, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := h
    refine ⟨_, e, ?_⟩
    obtain ⟨u, w, H', call, gave⟩ := R.log cl hc
    rw [c1, c2] at call
    have call : S sysClock [.ofNat clockAt] u = some (0, w) := call
    have Kw := T.tidy sysClock _ [(0, 40)] u 0 w H'.flat rfl call
    have Ru : Roomy 32768 u := R.roomy.keeps H'.frame
    obtain ⟨x, hx⟩ := (Ru.keeps Kw).word Kw.flat (p := clockAt) (by decide) (by decide)
    have z := noted (p := clockAt) (gave 0 0 (clockAt - heap) c4) (by rw [H'.lay.heap]; rfl) hx
    refine ⟨u, w, x, call, hx, ?_⟩
    show _ = (ε.gave k).toNat
    rw [← z, c3]; rfl
  · cases h

/-- **What is paid is the exits that the check was told**: its total, and the root that is computed. -/
theorem Ran.root (T : Tidy' S) (hK : Hashes S K) (p1 : Place ε U g A D l c 1) (p7 : Place ε U g A D l c 7) {e : Ev} (he : e ∈ o.evs) (h : rootIs e o = true) {es : List Exit} (told : Told K g (A 7) es) :
    PaysThese K g (A 1) ((ck (bw bTotal)).val ε) (fun j => (toldRoot e j).val ε) es := by
  have B := R.began; have W := R.whole; have F := B.flat
  have s7 := B.small p7.lt; have s1 := B.small p1.lt
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have ad : aData = 88 := rfl
  have gr : growth = 10240 := rfl
  simp only [rootIs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range 4), List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨-, sq⟩, vs⟩, ea⟩, en⟩, ec⟩, ey⟩ := h
  obtain ⟨ge, me, He, does, gave⟩ := R.evs e he
  rw [ea] at does
  obtain ⟨n, d, ev⟩ := does
  have Kg : Keeps [(heap, 32768)] g ge := by have := He.only_heap ec; rwa [R.start] at this
  have wy : wd ge yCheck = some (.ofNat (A 7)) := (R.heapw He (by decide) (by decide) ey).trans (congrArg some (p7.at_ 0))
  have cb : bw bFrontier = 824 := rfl
  have cc : bw bCount = 808 := rfl
  obtain ⟨ke, rt⟩ := exitsRoot_ok (a := A 7) (c := es.length) (f := leaves K (dgOf g (.ofNat (A 7 + bw bVault))) (wAt g (.ofNat (A 7 + bw bSeq))) es) T.tidy hK Kg.flat (by omega) told.few
    (fun j hj => by unfold leaves; rw [List.getElem?_eq_none hj]) (fun i hi od => by
      rw [Kg.dg (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega)]; exact told.front i hi od) wy
    (by rw [Kg.wd F (by omega) (off_heap (by omega))]; exact told.count) ev
  have Rm : Roomy 32768 me := (R.roomy.keeps He.frame).keeps ke
  have e1 : dgOf g (.ofNat (A 7 + bw bVault)) = dgOf g (.ofNat (A 1 + aKey)) := dg_same F F fun j hj => by
    have a := p7.old W B (o := bw bVault + 8 * j) (by have : bw bVault = 664 := rfl; omega)
    have b := p1.old W B (o := aKey + 8 * j) (by have : aKey = 8 := rfl; omega)
    have f := (R.eq (vs j hj).1).trans (R.eq (vs j hj).2)
    exact ⟨_, by rw [Nat.add_assoc]; exact a, by rw [Nat.add_assoc, b]; exact congrArg some f.symm⟩
  have e2 : wAt g (.ofNat (A 7 + bw bSeq)) = wAt g (.ofNat (A 1 + (aData + vSeq))) := by
    rw [wAt_load F (p7.old W B (o := bw bSeq) (by decide)), wAt_load F (p1.old W B (o := aData + vSeq) (by decide))]
    exact R.eq sq
  refine ⟨told.few, ?_, ?_⟩
  · obtain ⟨x, h1, h2⟩ := told.total
    rw [← h2]
    exact congrArg UInt64.toNat (Option.some.inj ((p7.old W B (o := bw bTotal) (by decide)).symm.trans h1))
  · rw [← e1, ← e2, ← rt]
    refine (dgOf_load ke.flat fun j hj => ?_).symm
    have cz : zRoot = 12884906080 := rfl
    obtain ⟨x, hx⟩ := Rm.word ke.flat (p := zRoot + 8 * j) (by omega) (by omega)
    have z := noted (p := zRoot + 8 * j) (gave j 0 (zRoot - heap + 8 * j) (by rw [en, rootNotes, List.getElem?_map, List.getElem?_range hj]; rfl)) (by rw [He.lay.heap]; omega) hx
    rw [ofNat_add]
    exact hx.trans (congrArg some z.symm)

/-- Where the vault names no step ledger, it is the header's word. -/
theorem Ran.said {es : List Exit} (h : HeaderOf K g (A 1) D es) : PaysThese K g (A 1) ((hd hTotal).val ε) (fun j => (headRoot j).val ε) es := by
  obtain ⟨x, h1, h2⟩ := h.total
  refine ⟨h.few, by rw [← h2]; exact congrArg UInt64.toNat (Option.some.inj ((R.head (by decide)).symm.trans h1)), (dgOf_load R.began.flat fun j hj => ?_).symm.trans h.root⟩
  rw [ofNat_add, Nat.add_assoc]; exact R.head (by have : hExits = 333 := rfl; omega)

omit R in
/-- A slot and more of it, or the largest word: never more than the sum. -/
theorem waited_ok {n d a q : Nat} {m m' : GuestMem} {u w : UInt64} (F : Flat m) (ha : input ≤ a ∧ a < 2 ^ 41) (hq : q + 8 ≤ 10240) (hu : wd m zUntil = some u) (hv : wd m xVault = some (.ofNat a)) (hw : dw m a q = some w)
    (h : (waited q).eval S statements (n + 1) d m = .ok m') : ∃ r, wd m' zUntil = some r ∧ r.toNat ≤ u.toNat + w.toNat := by
  have i0 : input = 17179869184 := rfl
  have ad : aData = 88 := rfl
  have cz : zUntil = 12884906064 := rfl
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hu' := u.toNat_lt; have hw' := w.toNat_lt
  have sb : ∀ y : UInt64, ((0xffffffffffffffff : UInt64) - y).toNat = 2 ^ 64 - 1 - y.toNat := fun y => by
    have := y.toNat_lt; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big]
  have fv : ∀ {x : GuestMem}, Keeps [(zUntil, 8)] m x → (field vault q).val x = some w := fun {x} k => by
    rw [field, w8, show vault = at_ xVault from rfl, ld_at (x := .ofNat a) (by rw [k.wd F (by decide) (by decide)]; exact hv), off_nat (by omega), ofNat_add]
    exact (k.wd F (p := a + (aData + q)) (by omega) fun y hy => by cases List.mem_singleton.1 hy; dsimp only; omega).trans hw
  obtain ⟨m1, h1, h2⟩ := all_ok (show (Stm.all [.unless (Kit.le (field vault q) (.lit 0xffffffffffffffff - at_ zUntil)) (put zUntil (.lit 0xffffffffffffffff - field vault q)), put zUntil (at_ zUntil + field vault q)]).eval S statements (n + 1) d m = .ok m' from h)
  have t : ∀ {b}, (Kit.le (field vault q) (.lit 0xffffffffffffffff - at_ zUntil)).val m = some b → b = decide (w ≤ 0xffffffffffffffff - u) := fun {b} h => by
    change ((field vault q).val m).bind (fun x => ((some 0xffffffffffffffff).bind fun y => ((at_ zUntil).val m).map (y - ·)).map fun y => evalJcc64 .le x y) = some b at h
    rw [fv (.refl F), at_val, hu] at h
    exact (Option.some.inj h).symm
  have mid : ∃ u1, wd m1 zUntil = some u1 ∧ Keeps [(zUntil, 8)] m m1 ∧ (u1 + w).toNat ≤ u.toNat + w.toNat := by
    rcases unless_ok h1 with ⟨-, rfl⟩ | ⟨no, h1⟩
    · exact ⟨u, hu, .refl F, by rw [UInt64.toNat_add]; exact Nat.mod_le _ _⟩
    · obtain ⟨v, hv', w1, k1⟩ := put_word (by decide) F h1
      change ((some 0xffffffffffffffff).bind fun y => ((field vault q).val m).map (y - ·)) = some v at hv'
      rw [fv (.refl F)] at hv'
      have hv' : 0xffffffffffffffff - w = v := Option.some.inj hv'
      subst hv'
      refine ⟨_, w1, k1, ?_⟩
      have no := of_decide_eq_false (t no).symm
      rw [UInt64.le_iff_toNat_le, sb] at no
      rw [UInt64.toNat_add, sb]; omega
  obtain ⟨u1, w1, k1, le1⟩ := mid
  obtain ⟨v, hv', w2, -⟩ := put_word (by decide) k1.flat h2
  change ((at_ zUntil).val m1).bind (fun x => ((field vault q).val m1).map (x + ·)) = some v at hv'
  rw [fv k1, at_val, w1] at hv'
  have hv' : u1 + w = v := Option.some.inj hv'
  exact ⟨v, w2, by rw [← hv']; exact le1⟩

theorem Ran.adds (p1 : Place ε U g A D l c 1) {e : Ev} (he : e ∈ o.evs) {x : V} {q : Nat} (hq : q + 8 ≤ 10240) (h : addsTo e x q = true) : (ε.gave e.given).toNat ≤ (x.val ε).toNat + ((was 2 q).val ε).toNat := by
  have B := R.began; have W := R.whole
  have s1 := B.small p1.lt
  have ad : aData = 88 := rfl
  simp only [addsTo, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ea, en⟩, eu⟩, ev⟩, ew⟩ := h
  obtain ⟨ge, me, He, does, gave⟩ := R.evs e he
  rw [ea] at does
  obtain ⟨n, d, run⟩ := does
  obtain ⟨r, h1, h2⟩ := waited_ok (a := A 1) He.flat (by omega) hq (R.heapw He (by decide) (by decide) eu) ((R.heapw He (by decide) (by decide) ev).trans (congrArg some (p1.at_ 0)))
    (p1.word W B He (o := aData + q) (by omega) ew) run
  have z := noted (p := zUntil) (gave 0 0 (zUntil - heap) (by rw [en]; rfl)) (by rw [He.lay.heap]; rfl) h1
  rw [Nat.add_zero] at z
  rw [z]; exact h2
end
end Settle

namespace Settle
/-! ## The new record -/

/-- The record that a settlement made, in account 2, of exits of `tot` lamports under the root `rt`, and that who paid for it, account 0, has no data. -/
structure NewRec (S : Runtime) (g g' : GuestMem) (A : Nat → Nat) (D l : Nat) (tot : UInt64) (rt : Nat → UInt64) : Prop where
  place : Derived S (progOf g D l) [tagB "SSQBATCH", dgB (keyOf_ g A 1), leB 8 (wAt g (.ofNat (A 1 + (aData + vSeq))))] (keyOf_ g A 2)
  nobody : (Acc.mk g (A 2)).nobodys
  own : (Acc.mk g' (A 2)).own (progOf g D l)
  tag : (Acc.mk g' (A 2)).w 0 = some (word "SSQBATCH")
  len : (Acc.mk g' (A 2)).len = batchLen
  exits : dgOf g' (.ofNat (A 2 + sf bExits)) = dg4 rt
  left : wd g' (A 2 + sf bLeft) = some tot
  bits : ∀ j, j < 256 → Life.taken g' (A 2) j = false
  bare : wd g (A 0 + aLen) = some 0
  funds : Priced S → Funded ⟨g', A 2⟩

theorem create_ran : createRuns 1 3 3 (.lit (.ofNat 176)) = true := by decide +kernel

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g g' m : GuestMem} {c D l : Nat} {A L : Nat → Nat} {ε : Env} {U : List Nat} {o : Trail} (R : Ran S g0 g g' c D l A L ε U o)
include R

/-- An account's length is as it says, and the data that it has are in its region. -/
theorem Ran.span_ (ex : ε.ext = extOf L) {j : Nat} (p : Place ε U g A D l c j) (Kg : Keeps [(heap, 32768)] g m) : aData + ((wd m (ε.base (j + 1) + aLen)).getD 0).toNat ≤ ε.ext (j + 1) := by
  have B := R.began
  have s := B.small p.lt; have f := p.few
  have i0 : input = 17179869184 := rfl
  have ln := B.walked.walk.most j p.lt; simp only [maxLen] at ln
  have al : aLen = 80 := rfl
  rw [p.base, Kg.wd B.flat (by omega) (off_heap (by omega)), B.walked.walk.len j p.lt, Option.getD_some, lit_toNat (by omega), ex]
  unfold extOf rData rProg; rw [ite_eq_right (by omega)]
  show aData + L j ≤ aData + L j + growth; omega

theorem Ran.record (T : Tidy' S) (Y : SystemDoes S) (ex : ε.ext = extOf L) (p0 : Place ε U g A D l c 0) (p1 : Place ε U g A D l c 1) (p2 : Place ε U g A D l c 2) {tot : V} {rt : Nat → V} (h : recordIs U tot rt o = true) :
    NewRec S g g' A D l (tot.val ε) fun j => (rt j).val ε := by
  have B := R.began; have W := R.whole; have F := B.flat
  have s0 := B.small p0.lt; have s1 := B.small p1.lt; have s2 := B.small p2.lt
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have ad : aData = 88 := rfl
  have ao : aOwner = 40 := rfl
  have ak : aKey = 8 := rfl
  have al : aLen = 80 := rfl
  have gr : growth = 10240 := rfl
  have cb : sf bClaimed = 232 := rfl
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ea, en⟩, mk⟩, tg⟩, ln⟩, lf⟩, lm⟩, ws⟩ := h
  obtain ⟨ge, me, He, does, gave⟩ := R.evs e he
  rw [ea] at does
  obtain ⟨n, d, run⟩ := does
  -- Up to the call that makes the account.
  unfold makes at mk
  split at mk
  · rename_i o' ho'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at mk
    obtain ⟨⟨⟨rest, cells⟩, k1⟩, k2⟩ := mk
    obtain ⟨o'', hm, ε', u, b1, b2, b3, Hu, -, rr⟩ := through_sound T 20 ho' ⟨He.flat, He.flat0, He.lay, He.reads, He.frame, fun _ h => by cases h⟩ R.wide (fun _ h => by cases h) (Runs.one run)
    cases List.mem_singleton.1 hm
    rw [rest] at rr
    obtain ⟨n', d', e'⟩ := rr.called_claim (b := createF) rfl
    have Ku : Keeps [(heap, 32768)] g u := by have := Hu.only_heap cells; rwa [b3, R.start] at this
    have Ru : Roomy 32768 u := by have := R.roomy; rw [R.start] at this; exact this.keeps Ku
    have s1' := Life.knows_says Hu R.heap0 k1
    have s2' := Life.knows_says Hu R.heap0 k2
    have B1 : ε.base 1 = A 0 := p0.base
    have B2 : ε.base 2 = A 1 := p1.base
    have B3 : ε.base 3 = A 2 := p2.base
    have BP : ε.base rProg = D + l := p0.prog
    have ptr : ∀ {r p : Nat}, Says u .b8 p ((V.ptr r 0).val ε') → Says u .b8 p (.ofNat (ε.base r)) := fun h => by rwa [show (V.ptr _ 0).val ε' = .ofNat (ε.base _) by show UInt64.ofNat (ε'.base _ + 0) = _; rw [b1]; rfl] at h
    obtain ⟨made, Kc, -⟩ := create_ok (p := 1) (t := 3) (k := 3) (len := 176) T Y Hu.flat He.lay p0.there p2.there R.heap0 R.prog (by decide) (by decide) (by decide) (by rw [B1]; omega) (by rw [B3]; omega)
      (by decide) (ptr (s2' (idAt, .ptr rProg 0) (by decide)).2.2) (ptr (s2' (cPayer, .ptr 1 0) (by decide)).2.2) (ptr (s2' (cTarget, .ptr 3 0) (by decide)).2.2) (s2' (cSeeds, .lit 3) (by decide)).2.2
      (s2' (cLen, .lit 176) (by decide)).2.2 (R.span_ ex p0 Ku) (.inl rfl) create_ran e'
    rw [B1, B3, BP] at made
    have Fe := Kc.flat
    have there : ∀ {q : Nat}, q + 8 ≤ 10328 → ∃ x, wd me (A 2 + q) = some x := fun hq => Kc.there Ku.flat (w := .b8) (Ku.there F (w := .b8) (W.there B p2.lt hq))
    have nt : ∀ {k q : Nat} {x : UInt64}, batchNotes[k]? = some (3, q) → wd me (A 2 + q) = some x → ε.gave (e.given + k) = x := fun hk hx => noted (gave _ 3 _ (by rw [en]; exact hk)) (by rw [B3]) hx
    have own : ∀ j, j < 4 → wd g' (A 2 + (aOwner + 8 * j)) = some ((wd g (D + l + 8 * j)).getD 0) := fun j hj => by
      have a := p2.word W B R.holds (o := aOwner + 8 * j) (by omega) (ws j hj).1.1
      rw [a]
      show some (ε.gave (e.given + 1 + j)) = _
      rw [Nat.add_assoc]
      refine congrArg some ((nt (k := 1 + j) (by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl) (made.now.owner j hj)).trans ?_)
      rw [Ku.wd F (by omega) (off_heap (by omega))]
    have sz : (UInt64.ofNat 176).toNat = 176 := rfl
    refine ⟨?_, fun j hj => ?_, ⟨_, own, (dgOf_load F fun j hj => ?_).symm⟩, p2.word W B R.holds (o := aData + 0) (by decide) tg, ?_, ?_, ?_, fun j hj => ?_, ?_, fun P => ?_⟩
    · obtain ⟨w, call, addr⟩ := made.address
      have w' : ∀ x ∈ batchWs, wd u x.1 = some (x.2.val ε') := fun x hx => Life.Says.at_ (s1' x hx).2.2 Ru Ku.flat (s1' x hx).1 (s1' x hx).2.1
      have a := derived_at (S := S) (g := u) (m := w) Ku.flat (k1 := A 1 + aKey) (k2 := A 1 + (aData + vSeq)) (pr := D + l) (n2 := 8) (name := "SSQBATCH") (w' _ (List.mem_of_getElem? (i := 1) rfl)) (w' _ (List.mem_of_getElem? (i := 2) rfl))
        (by rw [w' _ (List.mem_of_getElem? (l := batchWs) (i := 3) rfl)]; show some (UInt64.ofNat (ε'.base 2 + _)) = _; rw [b1, B2]) (w' _ (List.mem_of_getElem? (i := 4) rfl))
        (by rw [w' _ (List.mem_of_getElem? (l := batchWs) (i := 5) rfl)]; show some (UInt64.ofNat (ε'.base 2 + _)) = _; rw [b1, B2]) (w' _ (List.mem_of_getElem? (i := 6) rfl)) (w' _ (List.mem_of_getElem? (i := 0) rfl)) call
      have cs : vSeq = 368 := rfl
      rw [show (8 : UInt64).toNat = 8 from rfl, Ku.dg (a := .ofNat (D + l)) (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega),
        Ku.dg (a := .ofNat (A 1 + aKey)) (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega),
        Ku.bytes (a := .ofNat (A 1 + (aData + vSeq))) (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega), bytes_word] at a
      have key : dgOf w (.ofNat pdaAt) = keyOf_ g A 2 := (dg_same F (T.tidy sysFindPda _ [(3, 32), (4, 1)] u 0 w Ku.flat rfl call).flat fun j hj => by
        obtain ⟨x, a1, a2⟩ := addr j hj
        rw [Ku.wd F (by omega) (off_heap (by omega))] at a1
        exact ⟨x, by rw [Nat.add_assoc]; exact a1, a2⟩).symm
      rwa [key] at a
    · exact (Ku.wd F (p := A 2 + (aOwner + 8 * j)) (by omega) (off_heap (by omega))).symm.trans (made.nobody j hj)
    · obtain ⟨x, hx⟩ := W.prog B hj
      rw [ofNat_add]; show wd g (D + l + 8 * j) = some ((wd g (D + l + 8 * j)).getD 0); rw [hx]; rfl
    · have a := p2.word W B R.holds (o := aLen) (by decide) ln
      have z := nt (k := 0) rfl made.now.len
      show ((wd g' (A 2 + aLen)).getD 0).toNat = _
      rw [a]; show (ε.gave e.given).toNat = _
      rw [Nat.add_zero] at z; rw [z]; rfl
    · refine dgOf_load R.holds.flat fun j hj => ?_
      rw [ofNat_add, Nat.add_assoc]; exact p2.word W B R.holds (o := sf bExits + 8 * j) (by have : sf bExits = 128 := rfl; omega) (ws j hj).2
    · exact p2.word W B R.holds (o := sf bLeft) (by decide) lf
    · have hi : j / 8 / 8 < 4 := by omega
      obtain ⟨x, hx⟩ := there (q := sf bClaimed + 8 * (j / 8 / 8)) (by omega)
      have x0 : x = 0 := word_of_zeros Fe hx fun k hk => by
        have := made.now.zero (144 + 8 * (j / 8 / 8) + k) (by rw [sz]; omega)
        rwa [show A 2 + aData + (144 + 8 * (j / 8 / 8) + k) = A 2 + (sf bClaimed + 8 * (j / 8 / 8)) + k by omega] at this
      subst x0
      have a := p2.word W B R.holds (o := sf bClaimed + 8 * (j / 8 / 8)) (by omega) (ws _ hi).1.2
      have z := nt (k := 5 + j / 8 / 8) (by rcases (by omega : j / 8 / 8 = 0 ∨ j / 8 / 8 = 1 ∨ j / 8 / 8 = 2 ∨ j / 8 / 8 = 3) with e | e | e | e <;> rw [e] <;> rfl) hx
      have a : wd g' (A 2 + (sf bClaimed + 8 * (j / 8 / 8))) = some 0 := by
        rw [a]; show some (ε.gave (e.given + 5 + j / 8 / 8)) = _; rw [Nat.add_assoc, z]
      have := zeros_of_word R.holds.flat a (k := j / 8 % 8) (by omega)
      unfold Life.taken
      rw [show A 2 + (sf bClaimed + j / 8) = A 2 + (sf bClaimed + 8 * (j / 8 / 8)) + j / 8 % 8 by omega, this]; exact Nat.zero_testBit _
    · exact (Ku.wd F (p := A 0 + aLen) (by omega) (off_heap (by omega))).symm.trans made.bare
    · obtain ⟨z, hz, nz⟩ := made.funds P
      exact ⟨z, (p2.word W B R.holds (o := aLamports) (by decide) lm).trans (congrArg some (nt (k := 9) rfl hz)), nz⟩
  · cases mk

/-! ## The entries that were taken, and the first that waits -/

/-- The last entry taken is at the address of its number. -/
theorem Ran.last (T : Tidy' S) (p1 : Place ε U g A D l c 1) (p3 : Place ε U g A D l c 3) {cl : Call} (hc : cl ∈ o.at_.log) (h : lastAt cl o = true) :
    At S Q (progOf g D l) (keyOf_ g A 1) .entry ((hd hInbox).val ε - 1).toNat (keyOf_ g A 3) := by
  have B := R.began; have W := R.whole; have F := B.flat
  have s1 := B.small p1.lt; have s3 := B.small p3.lt
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have cp : pdaAt = 12884902904 := rfl
  have ad : aData = 88 := rfl
  have ak : aKey = 8 := rfl
  have gr : growth = 10240 := rfl
  obtain ⟨u, w, H', call, gave⟩ := R.log cl hc
  simp only [lastAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range 4), List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, nm⟩, w0⟩, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, wz⟩, ks⟩ := h
  have Ku : Keeps [(heap, 32768)] g u := by have := H'.only_heap i3; rwa [R.start] at this
  rw [i1, i2] at call
  have call : S sysFindPda [.ofNat slices, .ofNat 3, .ofNat (D + l), .ofNat pdaAt, .ofNat bumpAt] u = some (0, w) := by
    rw [← call]; simp only [List.map_cons, List.map_nil, V.val]; rw [show ε.at_ rProg 0 = .ofNat (D + l) from p1.atp 0]
  have a := derived_at (S := S) Ku.flat (k1 := A 1 + aKey) (k2 := zUntil) (n2 := 8) (name := "SSQDEPST") (R.heapw H' (by decide) (by decide) w0) (R.heapw H' (by decide) (by decide) w1)
    ((R.heapw H' (by decide) (by decide) w2).trans (congrArg some (p1.at_ aKey))) (R.heapw H' (by decide) (by decide) w3) (R.heapw H' (by decide) (by decide) w4) (R.heapw H' (by decide) (by decide) w5)
    (R.heapw H' (by decide) (by decide) nm) call
  have Kw := T.tidy sysFindPda _ [(3, 32), (4, 1)] u 0 w Ku.flat rfl call
  have key : dgOf w (.ofNat pdaAt) = keyOf_ g A 3 := (dg_same F Kw.flat fun j hj => by
    obtain ⟨x, hx⟩ := ((R.roomy.keeps H'.frame).keeps Kw).word Kw.flat (p := pdaAt + 8 * j) (by omega) (by omega)
    have z := noted (p := pdaAt + 8 * j) (gave j 0 (pdaAt - heap + 8 * j) (by rw [i4, List.getElem?_map, List.getElem?_range hj]; rfl)) (by rw [H'.lay.heap]; omega) hx
    refine ⟨x, ?_, hx⟩
    rw [Nat.add_assoc, p3.old W B (o := aKey + 8 * j) (by omega)]
    exact congrArg some ((R.eq (ks j hj)).trans z)).symm
  rw [show (8 : UInt64).toNat = 8 from rfl, Ku.dg (a := .ofNat (D + l)) (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega),
    Ku.dg (a := .ofNat (A 1 + aKey)) (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega), bytes_word, wAt_load Ku.flat (R.heapw H' (by decide) (by decide) wz), key] at a
  have lt := ((hd hInbox).val ε - 1).toNat_lt
  refine ⟨by simpa [Kind.has] using lt, ?_⟩
  show Derived S _ [tagB "SSQDEPST", _, leB 8 (.ofNat ((hd hInbox).val ε - 1).toNat)] _
  rw [UInt64.ofNat_toNat]; exact a

/-- An account whose owner was compared with the program's address is the program's. -/
theorem Ran.own_ {i : Nat} (p : Place ε U g A D l c i) (h : ∀ j, j < 4 → hasF o ⟨.eq, .old .b8 (i + 1) (aOwner + 8 * j), .old .b8 rProg (8 * j), true⟩ = true) : (Acc.mk g (A i)).own (progOf g D l) :=
  (own_iff R.whole R.began p.lt).2 fun j hj x hx y hy => by
    have e1 : (V.old .b8 (i + 1) (aOwner + 8 * j)).val ε = x := Option.some.inj ((p.old R.whole R.began (by simp only [aOwner]; omega)).symm.trans hx)
    have e2 : (V.old .b8 rProg (8 * j)).val ε = y := by
      show (ε.g0.load .b8 (ε.at_ rProg _)).getD 0 = y
      rw [p.atp, R.start, show g.load .b8 _ = _ from hy]; rfl
    rw [← e1, ← e2]; exact R.eq (h j hj)

/-- What the batches took in, by the vault's own word or the record of the last entry taken. -/
theorem Ran.sum (T : Tidy' S) (p1 : Place ε U g A D l c 1) (p3 : Place ε U g A D l c 3) {tot : V} (h : takenIs tot o = true) : ∃ s : V, lk o vTaken = some s ∧ ((V.bin .add (was 2 vExited) tot).val ε).toNat ≤ (s.val ε).toNat ∧
    ((s.val ε = (was 2 vTaken).val ε ∧ (hd hInbox).val ε = (was 2 vInbox).val ε) ∨
      (dw g (A 3) dSum = some (s.val ε) ∧ (hd hInbox).val ε ≠ (was 2 vInbox).val ε ∧ (Acc.mk g (A 3)).own (progOf g D l) ∧ At S Q (progOf g D l) (keyOf_ g A 1) .entry ((hd hInbox).val ε - 1).toNat (keyOf_ g A 3))) := by
  unfold takenIs at h
  split at h
  · rename_i s e
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨h1, h⟩ := h
    refine ⟨s, e, R.le h1, ?_⟩
    rcases h with ⟨rfl, h⟩ | ⟨⟨⟨rfl, h⟩, ln⟩, cl, hc, la⟩
    · exact .inl ⟨rfl, R.eq h⟩
    · refine .inr ⟨p3.old R.whole R.began (o := aData + dSum) (by decide), R.ne h, ?_, R.last T p1 p3 hc la⟩
      exact R.own_ p3 fun j hj => List.all_eq_true.mp ln j (List.mem_range.2 hj)
  · cases h

/-- What waits. -/
theorem Ran.waits (T : Tidy' S) (p1 : Place ε U g A D l c 1) {f : Nat} (pf : Place ε U g A D l c f) (h : waitIs (f + 1) o = true) {t : V} (ht : lk o vSettled = some t) :
    ((was 2 vDeposits).val ε).toNat ≤ ((hd hInbox).val ε).toNat ∨ ((Acc.mk g (A f)).own (progOf g D l) ∧ At S Q (progOf g D l) (keyOf_ g A 1) .entry ((hd hInbox).val ε).toNat (keyOf_ g A f) ∧
      ∃ x, (Acc.mk g (A f)).w dSlot = some x ∧ (t.val ε).toNat ≤ x.toNat + ((was 2 vWindow).val ε).toNat + ((was 2 vKeys).val ε).toNat) := by
  simp only [waitIs, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨⟨⟨n, a⟩, ix⟩, e, he, ad, e', he', ad', l⟩
  · exact .inl (R.ge h)
  · have k1 := R.adds p1 he (by decide) ad
    have k2 := R.adds p1 he' (by decide) ad'
    rw [ht] at l
    have k3 := R.le l
    have x := pf.old R.whole R.began (o := aData + dIndex) (by decide)
    have x' : (Acc.mk g (A f)).w dIndex = some ((hd hInbox).val ε) := x.trans (congrArg some (R.eq ix))
    refine .inr ⟨(named_ok R.whole R.began R.holds R.start R.base pf.lt n).1, entryAt_ok T R.whole R.began R.holds R.start R.base R.heap0 R.log p1.lt pf.lt a x', _, pf.old R.whole R.began (o := aData + dSlot) (by decide), ?_⟩
    have k2 : (ε.gave e'.given).toNat ≤ (ε.gave e.given).toNat + _ := k2
    have k3 : (t.val ε).toNat ≤ (ε.gave e'.given).toNat := k3
    exact Nat.le_trans k3 (Nat.le_trans k2 (Nat.add_le_add_right k1 _))
end
end Settle

/-- While a vault lives nothing went out of its accounts. -/
theorem went_none {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} {v : Vault} (h : Reached H Q N vault v) : v.frozen = false → v.went = [] := by
  induction h with
  | opened => intro _; rfl
  | then_ now _ m ih =>
    cases m with
    | deposit => exact ih
    | settle => exact ih
    | claim => exact ih
    | windOut => intro h; cases h
    | reclaim _ _ _ frozen | escape _ _ _ _ _ frozen | leave _ _ _ _ _ _ _ _ _ _ _ _ _ frozen | home _ _ _ frozen | note _ _ _ _ _ _ _ _ _ _ frozen | below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frozen =>
      intro h; exact absurd (h.symm.trans frozen) (by decide)

namespace Settle
/-! ## The settlement -/

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {ε : Env} {U : List Nat} {o : Trail} {P : Port} {Bs : List (List Exit)}

theorem amt_flows_fit {x y : UInt64} (h : y.toNat ≤ ((0xffffffffffffffff : UInt64) - x).toNat) : (x + y).toNat = x.toNat + y.toNat := by
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have := x.toNat_lt
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at h
  rw [UInt64.toNat_add]; omega

/-- **The vault's account is the port after the batch.** -/
theorem Ran.port (R : Ran S g0 g g' c D l A L ε U o) (p1 : Place ε U g A D l c 1) {tot : V} (h : portSays tot o = true) {rent : Nat} (hV : Held P rent g (A 1)) (kp : Kept' P.v) {es : List Exit} (paid : (tot.val ε).toNat = amt (Life.flows es))
    {s t : V} (hs : lk o vTaken = some s) (sum : (s.val ε).toNat = amt (P.v.deposits.take ((hd hInbox).val ε).toNat)) (ht : lk o vSettled = some t) :
    P.v.frozen = false ∧ P.v.inbox ≤ ((hd hInbox).val ε).toNat ∧ ((hd hInbox).val ε).toNat ≤ ((was 2 vResolved).val ε).toNat ∧
      ((V.bin .add (was 2 vExited) tot).val ε).toNat = amt (P.v.exits ++ Life.flows es) ∧
      Held (settledPort P ((hd hInbox).val ε).toNat es (dgOf g (.ofNat (D + hPost))) (t.val ε).toNat) rent g' (A 1) ∧ TagSame g g' ∧
      dw g' (A 1) vSeq = some ((hd hSeq).val ε + 1) ∧ ((hd hSeq).val ε + 1).toNat = ((hd hSeq).val ε).toNat + 1 ∧ ((was 2 vSeq).val ε).toNat ≤ ((hd hSeq).val ε).toNat ∧ ∀ q ∈ stays, ∀ x, dw g (A 1) q = some x → dw g' (A 1) q = some x := by
  have B := R.began; have W := R.whole; have H := R.holds
  simp only [portSays, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range 4), List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, -⟩, w1⟩, w2⟩, w3⟩, w4⟩, ks⟩, wf⟩, wl⟩, tf⟩, f6⟩, -⟩ := h
  have ad : aData = 88 := rfl
  have old : ∀ {q : Nat} {x : UInt64}, aData + q + 8 ≤ 10328 → dw g (A 1) q = some x → (was 2 q).val ε = x := fun hq hx => Option.some.inj ((p1.old W B hq).symm.trans hx)
  have aft : ∀ {q : Nat} {u : V}, aData + q + 8 ≤ 10328 → lk o q = some u → dw g' (A 1) q = some (u.val ε) := fun hq hl => p1.word W B H hq hl
  have a1 : ∀ q, ε.at_ 2 q = .ofNat (A 1 + q) := p1.at_
  obtain ⟨xi, i1, i2⟩ := hV.inbox
  obtain ⟨xe, e1, e2⟩ := hV.exited
  have he : (was 2 vExited).val ε = xe := old (by decide) e1
  have fr : (V.old .b1 2 (aData + vFrozen)).val ε = if P.v.frozen then 1 else 0 := by
    show (ε.g0.load .b1 (ε.at_ 2 _)).getD 0 = _; rw [a1, R.start, hV.frozen]; rfl
  have live : P.v.frozen = false := by
    have z := R.eq f1
    rw [fr] at z
    cases y : P.v.frozen with
    | false => rfl
    | true => rw [y] at z; exact absurd (show (1 : UInt64) = 0 from z) (by decide)
  have ex : ((V.bin .add (was 2 vExited) tot).val ε).toNat = amt (P.v.exits ++ Life.flows es) := by
    show ((was 2 vExited).val ε + tot.val ε).toNat = _
    have f := R.le f4
    rw [show (V.bin .sub Life.most (was 2 vExited)).val ε = 0xffffffffffffffff - (was 2 vExited).val ε from rfl] at f
    rw [amt_flows_fit f, he, e2, paid, amt_append]
  have sq : ((hd hSeq).val ε + 1).toNat = ((hd hSeq).val ε).toNat + 1 := by
    have n := H.fact (of_decide_eq_true f5)
    simp only [Fact.holds, evalJcc64, bne_iff_ne] at n
    have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
    have : ((hd hSeq).val ε).toNat ≠ 2 ^ 64 - 1 := fun e => n (UInt64.toNat_inj.mp (e.trans big.symm))
    have := ((hd hSeq).val ε).toNat_lt
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; omega
  have kw : ∀ q ∈ stays, ∀ x, dw g (A 1) q = some x → dw g' (A 1) q = some x := fun q hq x hx => by
    have b : ε.base 2 = A 1 := p1.base
    have := kept_word H p1.there ks hq (x := x) (by rw [b, R.start]; exact hx)
    rwa [b] at this
  have go : ∀ {q : Nat}, q ∈ stays → ∀ {p : UInt64 → Prop}, (∃ x, dw g (A 1) q = some x ∧ p x) → ∃ x, dw g' (A 1) q = some x ∧ p x := fun hq _ ⟨x, a, b⟩ => ⟨x, kw _ hq x a, b⟩
  refine ⟨live, by rw [← i2, ← old (q := vInbox) (by decide) i1]; exact R.le f2, R.le f3, ex, ?_, tag_run H R.heap0 R.start tf, aft (by decide) w3, sq, R.le f6, kw⟩
  refine ⟨?_, go (by decide +kernel) hV.made, go (by decide +kernel) hV.sum, ⟨_, aft (by decide) w2, rfl⟩, ⟨_, aft (by decide) hs, sum⟩, ⟨_, aft (by decide) w1, ex⟩, go (by decide +kernel) ?_, go (by decide +kernel) hV.escaped, ⟨_, aft (by decide) ht, rfl⟩,
    go (by decide +kernel) hV.lease, go (by decide +kernel) hV.wind, go (by decide +kernel) hV.window, go (by decide +kernel) hV.gap, go (by decide +kernel) hV.next, ⟨fun j => (hd (hPost + 8 * j)).val ε, fun j hj => ?_, (dgOf_load B.flat fun j hj => ?_).symm⟩, ?_⟩
  · have := H.field (w := .b1) p1.there (by rw [p1.room]; decide) wf (by rw [R.start]; show g.load .b1 (ε.at_ 2 _) = _; rw [a1]; exact hV.frozen)
    rw [show ε.at_ (1 + 1) (aData + vFrozen) = _ from a1 _] at this
    exact this.trans (congrArg some fr)
  · obtain ⟨x, a, b⟩ := hV.reclaimed
    refine ⟨x, a, b.trans ?_⟩
    show gone P.v.untaken P.v.inbox P.v.reclaimed = gone (P.v.deposits.drop _) _ P.v.reclaimed
    rw [(kp.live live).1, gone_nil, gone_nil]
  · exact aft (by have : vState = 286 := rfl; omega) (w4 j hj)
  · rw [ofNat_add, Nat.add_assoc]; exact R.head (by have : hPost = 99 := rfl; omega)
  · obtain ⟨x, a, b⟩ := hV.lamports
    exact ⟨x, (p1.same W B H (by decide) wl).trans a, b⟩

/-- With what is so of who paid for the new record. -/
theorem Ran.withBare_ (R : Ran S g0 g g' c D l A L ε U o) (p0 : Place ε U g A D l c 0) {tot : UInt64} {rt : Nat → UInt64} (nr : NewRec S g g' A D l tot rt) : Holds ε U (withBare o).at_.sym g' :=
  R.holds.found (l := [[payerBare]]) fun x hx => by
    cases List.mem_singleton.1 hx
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    have := Option.some.inj ((p0.old R.whole R.began (o := aLen) (by decide)).symm.trans nr.bare)
    show ((V.old .b8 1 aLen).val ε == 0) = true
    rw [show (V.old .b8 1 aLen).val ε = 0 from this]; rfl

/-- The new record is at the address of the number that the vault had for its next batch. -/
theorem NewRec.at_ (F : Flat g) {tot : UInt64} {rt : Nat → UInt64} (nr : NewRec S g g' A D l tot rt) {x : UInt64} (hx : dw g (A 1) vSeq = some x) : At S Q (progOf g D l) (keyOf_ g A 1) .batch x.toNat (keyOf_ g A 2) := by
  have pl := nr.place
  rw [wAt_load F (show g.load .b8 (.ofNat (A 1 + (aData + vSeq))) = some x from hx)] at pl
  refine ⟨by have := x.toNat_lt; simpa [Kind.has] using this, ?_⟩
  show Derived S _ [tagB "SSQBATCH", _, leB 8 (.ofNat x.toNat)] _
  rw [UInt64.ofNat_toNat]; exact pl

/-- A batch of no exits changes nothing that is said: it has no record. -/
theorem _root_.SolanaLift.Vault.Rec.none_ {I V k : Dg} {x : Acc} (r : Rec S K Q I V P Bs k x) : Rec S K Q I V P (Bs ++ [[]]) k x := by
  refine r.map (fun {t m} a h => ?_) fun {t m} a h => ?_
  · cases t with
    | batch =>
      obtain ⟨l, fs, at_, b⟩ := h
      have lt := (List.getElem?_eq_some_iff.1 at_).1
      exact ⟨l, fs, (List.getElem?_append_left lt).trans at_, by rw [before_append (Nat.le_of_lt lt)]; exact b⟩
    | entry | places | went => exact h
  · cases t with
    | batch =>
      intro fs at_
      rcases Nat.lt_trichotomy m Bs.length with lt | e | lt
      · rw [before_append (Nat.le_of_lt lt)]; exact h fs ((List.getElem?_append_left lt).symm.trans at_)
      · subst e
        obtain rfl : [] = fs := by simpa using at_
        rfl
      · rw [List.getElem?_eq_none (by simp; omega)] at at_; cases at_
    | entry | places | went => exact h
/-- The batches `Bs`, and `n` of no exits. -/
def more_ (Bs : List (List Exit)) : Nat → List (List Exit)
  | 0 => Bs
  | n + 1 => more_ Bs n ++ [[]]
theorem _root_.SolanaLift.Vault.Rec.more_ {I V k : Dg} {x : Acc} (r : Rec S K Q I V P Bs k x) : ∀ n, Rec S K Q I V P (more_ Bs n) k x
  | 0 => r
  | n + 1 => (r.more_ n).none_
theorem more_length : ∀ n, (more_ Bs n).length = Bs.length + n
  | 0 => rfl
  | n + 1 => by show (more_ Bs n ++ [[]]).length = _; rw [List.length_append, more_length n]; rfl
theorem more_before : ∀ n, before (more_ Bs n) (more_ Bs n).length = before Bs Bs.length
  | 0 => rfl
  | n + 1 => by
    show before (more_ Bs n ++ [[]]) (more_ Bs n ++ [[]]).length = _
    rw [List.length_append, List.length_singleton, before_succ (es := []) (by simp), before_append (Nat.le_refl _), more_before n]; rfl

/-- The two header words select the inbox and the last batch number. All the
exits go on the first new batch. Any remaining batches have no exits. -/
def Leaves_ (H : Comp) (N : Native Unit) (vault : Dg) (S : Runtime) (Tx : Acc → Prop)
    (K : List UInt8 → Nat → UInt64) (Q : Asked) (g g' : GuestMem) (c : Nat) (A : Nat → Nat)
    (D l : Nat) (P : Port) (Bs : List (List Exit)) (rent more now : Nat) (es : List Exit) : Prop :=
  ∃ (ib seq : UInt64) (n : Nat), wd g (D + hInbox) = some ib ∧ wd g (D + hSeq) = some seq ∧
    seq.toNat = Bs.length + n ∧
    let P' := settledPort P ib.toNat es (dgOf g (.ofNat (D + hPost))) now
    let Bs' := more_ (Bs ++ [es]) n
    Acts H Q N vault now (patient P more) [] (patient P' more) ∧
    Mine P' ∧ Held P' rent g' (A 1) ∧ Seat more P' Bs' g' (A 1) ∧ TagSame g g' ∧
    Right S K Q g g' c A D l 1 P' Bs' ∧ Beside S K Q g c A D l 1 P P' Bs Bs' ∧ Foot S Q Tx g g' c A D l 1

/-- A stale header cannot justify the post-state of a later batch. -/
#tooth tooth_settlement_replayed :
    ∀ {H : Comp} {N : Native Unit} {vault : Dg} {Tx : Acc → Prop} {rent more now : Nat}
      {es : List Exit} {seq : UInt64}, wd g (D + hSeq) = some seq → seq.toNat < Bs.length →
      ¬ Leaves_ H N vault S Tx K Q g g' c A D l P Bs rent more now es := by
  rintro H N vault Tx rent more now es seq header stale ⟨_, q, n, _, read, hn, _⟩
  obtain rfl := Option.some.inj (read.symm.trans header)
  omega

/-- **What a settlement did to every account that it was given**, whatever the books of its vault say and whoever certified it. -/
theorem settled_foot (T : Tidy' S) (Y : SystemDoes S) {Tx : Acc → Prop} {Ks : List Nat} {who : Nat → Nat} (kt : ∀ i ∈ K7, i ∈ Ks) (lt : ∀ i ∈ Ks, i < c) (q : SameOf Ks A who) (ex : ε.ext = extOf L)
    (R : Ran S g0 g g' c D l A L ε (regionsOf Ks who) o) {tot : V} {rt : Nat → V} (says : settledSays Ks who tot rt o = true) : Foot S Q Tx g g' c A D l 1 := by
  have B := R.began; have W := R.whole
  simp only [settledSays, restIs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at says
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, rst⟩ := says
  have k0 := kt 0 (by decide); have k1 := kt 1 (by decide); have k2 := kt 2 (by decide)
  have p0 := placeIn (who := who) B R.start R.base (lt _ k0) k0 h0; have p1 := placeIn (who := who) B R.start R.base (lt _ k1) k1 h1; have p2 := placeIn (who := who) B R.start R.base (lt _ k2) k2 h2
  rcases rst with ⟨-, td⟩ | ⟨⟨-, rc⟩, td⟩
  · exact foot_after B W lt q R.holds R.start R.base ex R.evs k1 td fun _ _ _ s => by cases s
  · have nr := R.record T Y ex p0 p1 p2 rc
    refine foot_after B W lt q (R.withBare_ p0 nr) R.start R.base ex R.evs k1 td fun j hj wj s => ?_
    obtain rfl : j = 2 := by have := eq_of_beq (show (j + 1 == 3) = true from s); omega
    obtain ⟨x, hx⟩ := W.there B p1.lt (o := aData + vSeq) (by decide)
    exact .made _ nr.nobody nr.own nr.tag (.kind (nr.at_ B.flat hx)) (names_apart .batch _ (by simp [otherNames])) fun _ _ => nr.funds

theorem settled_kept (T : Tidy' S) (Y : SystemDoes S) {H : Comp} {N : Native Unit} {vault : Dg} {Tx : Acc → Prop} {Ks : List Nat} {who : Nat → Nat} (kt : ∀ i ∈ K7, i ∈ Ks) (lt : ∀ i ∈ Ks, i < c) (B : Began g0 g c A L D l)
    (st : Setting S Q g g' c A D l 1) (q : SameOf Ks A who) (H' : Holds ε (regionsOf Ks who) o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) (ex : ε.ext = extOf L)
    (R : Ran S g0 g g' c D l A L ε (regionsOf Ks who) o) {tot : V} {rt : Nat → V} (says : settledSays Ks who tot rt o = true) {es : List Exit}
    (paid : PaysThese K g (A 1) (tot.val ε) (fun j => (rt j).val ε) es) {rent more slot now : Nat} (clk : Tells S now) (since : Since H Q N vault slot (patient P more))
    (mine : Mine P) (hV : Held P rent g (A 1)) (seat : Seat more P Bs g (A 1)) (right : Right S K Q g g c A D l 1 P Bs) : Leaves_ H N vault S Tx K Q g g' c A D l P Bs rent more now es := by
  have W := st.whole
  have says_ := says
  simp only [settledSays, Bool.and_eq_true, decide_eq_true_eq] at says
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, port⟩, ck_⟩, tk⟩, wt⟩, rst⟩ := says
  have k0 := kt 0 (by decide); have k1 := kt 1 (by decide); have k2 := kt 2 (by decide); have k3 := kt 3 (by decide); have k4 := kt 4 (by decide)
  have p0 := placeIn (who := who) B e0 eb (lt _ k0) k0 h0; have p1 := placeIn (who := who) B e0 eb (lt _ k1) k1 h1
  have p2 := placeIn (who := who) B e0 eb (lt _ k2) k2 h2; have p3 := placeIn (who := who) B e0 eb (lt _ k3) k3 h3
  obtain ⟨f1, f2, f3⟩ := q.first 4 k4
  have pf := placeIn (who := who) B e0 eb (lt _ f1) f1 f2
  have kp : Kept' P.v := by have := reached_kept (port_reached since); exact this
  have ts : P.sent.length = P.v.deposits.length := by have := (since_timed since).all; exact this
  obtain ⟨t, ht, ct⟩ := R.clock ck_ T
  have tn : (t.val ε).toNat = now := clk _ ct
  obtain ⟨s, hs, cov, tk⟩ := R.sum T p1 p3 tk
  have old : ∀ {q : Nat} {x : UInt64}, aData + q + 8 ≤ 10328 → dw g (A 1) q = some x → (was 2 q).val ε = x := fun hq hx => Option.some.inj ((p1.old W B hq).symm.trans hx)
  obtain ⟨xi, i1, i2⟩ := hV.inbox
  have ei : (was 2 vInbox).val ε = xi := old (by decide) i1
  have on_ : ((was 2 vInbox).val ε).toNat ≤ ((hd hInbox).val ε).toNat := by
    have p := port
    simp only [portSays, Bool.and_eq_true] at p
    exact R.le p.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have sum : (s.val ε).toNat = amt (P.v.deposits.take ((hd hInbox).val ε).toNat) := by
    rcases tk with ⟨a, b⟩ | ⟨a, b, own, a'⟩
    · obtain ⟨xt, t1, t2⟩ := hV.taken
      rw [a, b, ei, i2, old (by decide) t1, t2]; rfl
    · have e : EntryRec P ⟨g, A 3⟩ _ := ((right 3 (lt _ k3)).says a' own).2
      obtain ⟨z, z1, z2⟩ := e.sum
      have z1 : dw g (A 3) dSum = some z := z1
      rw [a] at z1; cases z1
      have ne : ((was 2 vInbox).val ε).toNat ≠ ((hd hInbox).val ε).toNat := fun h => b (UInt64.toNat_inj.mp h.symm)
      rw [z2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show 1 ≤ _; omega)), show (1 : UInt64).toNat = 1 from rfl, Nat.sub_add_cancel (by omega)]
  obtain ⟨live, on, res, exs, held, tag, sq1, sq2, sq3, kw⟩ := R.port p1 port hV kp paid.total hs sum ht
  obtain ⟨n, hn⟩ : ∃ n, ((hd hSeq).val ε).toNat = ((was 2 vSeq).val ε).toNat + n := ⟨_, (Nat.add_sub_cancel' sq3).symm⟩
  have recorded : ((hd hInbox).val ε).toNat ≤ P.v.deposits.length := by
    obtain ⟨x, x1, x2⟩ := seat.resolved
    rw [old (by decide) x1] at res; exact Nat.le_trans res x2
  rw [tn] at held
  rw [exs, sum] at cov
  have timely : ∀ u, P.sent[((hd hInbox).val ε).toNat]? = some u → now ≤ u + (P.window + more) := fun u hu => by
    rcases R.waits T p1 pf wt ht with a | ⟨own, a, x, x1, x2⟩
    · obtain ⟨xm, m1, m2⟩ := hV.made
      rw [old (by decide) m1, m2] at a
      rw [List.getElem?_eq_none (by omega)] at hu; cases hu
    · have e : EntryRec P ⟨g, A (who 4)⟩ ((hd hInbox).val ε).toNat := ((right _ (lt _ f1)).says a own).2
      obtain ⟨z, z1, z2⟩ := e.slot
      cases (show some x = some z from x1.symm.trans z1)
      cases (show some x.toNat = some u from z2.symm.trans hu)
      obtain ⟨xw, w1, w2⟩ := hV.window
      obtain ⟨xk, y1, y2⟩ := seat.keys
      rw [tn, old (by decide) w1, old (by decide) y1, w2, y2] at x2
      omega
  have acts : Acts H Q N vault now (patient P more) [] (patient (settledPort P ((hd hInbox).val ε).toNat es (dgOf g (.ofNat (D + hPost))) now) more) := .settle (patient P more) _ (Life.flows es) _ live on recorded cov timely
  have went : P.v.went = [] := by have := went_none (port_reached since) live; exact this
  have F : ∀ {k x}, ¬ At S Q (progOf g D l) (keyOf_ g A 1) .batch Bs.length k ∨ amt (Life.flows es) = 0 → Rec S K Q (progOf g D l) (keyOf_ g A 1) P Bs k x → Rec S K Q (progOf g D l) (keyOf_ g A 1) (settledPort P ((hd hInbox).val ε).toNat es (dgOf g (.ofNat (D + hPost))) now) (Bs ++ [es]) k x := fun made r => r.settled live kp went seat.exits on made
  obtain ⟨sx, sx1, sx2⟩ := seat.seq
  have es_ : (was 2 vSeq).val ε = sx := old (by decide) sx1
  have here : (Bs ++ [es])[Bs.length]? = some es := by simp
  have seat' : Seat more (settledPort P ((hd hInbox).val ε).toNat es (dgOf g (.ofNat (D + hPost))) now) (more_ (Bs ++ [es]) n) g' (A 1) := by
    obtain ⟨y, y1, y2⟩ := seat.resolved
    obtain ⟨z, z1, z2⟩ := seat.claimed
    obtain ⟨w, w1, w2⟩ := seat.keys
    refine ⟨⟨_, sq1, by rw [sq2, hn, es_, sx2, more_length]; simp; omega⟩, ⟨y, kw _ (by decide +kernel) _ y1, y2⟩, ⟨z, kw _ (by decide +kernel) _ z1, z2.trans (gone_append (Life.flows es) P.v.exits 0 fun j hj => by have := kp.exits j hj; omega).symm⟩, ?_, ⟨w, kw _ (by decide +kernel) _ w1, w2⟩⟩
    show (P.v.exits ++ Life.flows es).length = _
    rw [more_before, List.length_append, List.length_append, List.length_singleton, before_succ here, before_append (Nat.le_refl _), seat.exits]
    simp [Life.flows]
  simp only [restIs, Bool.or_eq_true, Bool.and_eq_true] at rst
  -- A batch that pays nothing gets no record.
  have nothing : hasF o ⟨.eq, tot, .lit 0, true⟩ = true → amt (Life.flows es) = 0 := fun z => by
    have f := R.holds.fact (of_decide_eq_true z)
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
    rw [← paid.total]
    exact congrArg UInt64.toNat f
  refine ⟨(hd hInbox).val ε, (hd hSeq).val ε, n, R.head (by decide), R.head (by decide),
    by rw [hn, es_, sx2], acts, mine, held, seat', tag, ?_, ?_, settled_foot T Y kt lt q ex R says_⟩
  rotate_left
  · -- No other account is at the address of the new record, if one was made.
    intro k y ne r
    rcases rst with ⟨z, -⟩ | ⟨⟨-, rc⟩, -⟩
    · exact (F (.inr (nothing z)) r).more_ n
    · have nr := R.record T Y ex p0 p1 p2 rc
      have a : At S Q (progOf g D l) (keyOf_ g A 1) .batch Bs.length (keyOf_ g A 2) := sx2 ▸ nr.at_ B.flat sx1
      exact (F (.inl fun a' => ne 2 (lt _ k2) (st.addresses.one a' a)) r).more_ n
  rcases rst with ⟨z, td⟩ | ⟨⟨-, rc⟩, td⟩
  · exact right_after B st lt q H' e0 eb ex R.evs td right (fun _ _ _ s => by cases s) fun _ _ _ _ r => (F (.inr (nothing z)) r).more_ n
  · have nr := R.record T Y ex p0 p1 p2 rc
    have H2 := R.withBare_ p0 nr
    refine right_after B st lt q H2 e0 eb ex R.evs td right (fun j hj wj s => ?_) fun i hi ne y r => (F (.inl fun a' => ne 2 k2 h2 rfl (st.keys _ _ hi (lt _ k2) (st.addresses.one a' (sx2 ▸ nr.at_ B.flat sx1)))) r).more_ n
    obtain rfl : j = 2 := by have := eq_of_beq (show (j + 1 == 3) = true from s); omega
    have a : At S Q (progOf g D l) (keyOf_ g A 1) .batch Bs.length (keyOf_ g A 2) := sx2 ▸ nr.at_ B.flat sx1
    refine Rec.more_ (Bs := Bs ++ [es]) ⟨fun {t m} a' _ => ?_, fun _ no => absurd nr.own no⟩ n
    obtain ⟨rfl, rfl⟩ := st.addresses.two a a'
    refine ⟨nr.tag, nr.len, es, here, paid.few, fun j e he => ?_, ?_, fun j hj => ?_, ?_⟩
    · rw [before_append (Nat.le_refl _), ← seat.exits]
      show (P.v.exits ++ Life.flows es)[P.v.exits.length + j]? = _
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Life.flows, List.getElem?_map, he]; rfl
    · have rt := paid.root
      rw [wAt_load B.flat (show g.load .b8 (.ofNat (A 1 + (aData + vSeq))) = some sx from sx1)] at rt
      rw [← sx2, UInt64.ofNat_toNat]
      exact nr.exits.trans rt
    · rw [nr.bits j (by have := paid.few; omega), before_append (Nat.le_refl _), ← seat.exits]
      exact ⟨fun h => (by cases h), fun h => absurd (kp.exits _ h) (by omega)⟩
    · refine ⟨_, nr.left, ?_⟩
      rw [before_append (Nat.le_refl _), ← seat.exits]
      show (tot.val ε).toNat = still (Life.flows es) P.v.exits.length P.v.claimed
      have := gone_still (Life.flows es) P.v.exits.length P.v.claimed
      rw [gone_none kp.exits, Nat.zero_add] at this
      rw [this, paid.total]
end
end Settle

namespace Settle
/-! ## Every way to certify -/

/-- With a check, or with none: eight accounts or seven. -/
def counted_ (o : Trail) : Bool := hasF o ⟨.eq, .old .b8 0 (countAt - heap), .lit 7, true⟩ || hasF o ⟨.eq, .old .b8 0 (countAt - heap), .lit 8, true⟩
theorem count_runs : (match sweep (regionsOf [1] id) settleJ 4000 ⟨⟨begins [1] id, [], text.take 17⟩, []⟩ with
    | some outs => outs.all fun o => contra o.at_.sym || absurd_ o.at_.sym || counted_ o
    | none => false) = true := by decide +kernel

/-- A settlement runs through its text. -/
theorem runs_text {S : Runtime} : ∀ (n : Nat) {s : Stm} {g g' : GuestMem}, Runs S statements [s] g g' → Runs S statements (s.heads n) g g'
  | 0, s, _, _, h => by cases s <;> exact h
  | n + 1, .seq a b, _, _, h => by
    obtain ⟨i, d, m, e, r⟩ := h.seq
    exact ⟨i, d, m, e, runs_text n r⟩
  | _ + 1, .skip, _, _, h | _ + 1, .st .., _, _, h | _ + 1, .sys .., _, _, h | _ + 1, .refuse _, _, _, h | _ + 1, .unless .., _, _, h | _ + 1, .ite .., _, _, h | _ + 1, .loop .., _, _, h | _ + 1, .call _, _, _, h | _ + 1, .raw _, _, _, h | _ + 1, .ask .., _, _, h => h

theorem settle_count {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (r : settle.eval S statements (n + 1) d g = .ok g') : c = 7 ∨ c = 8 := by
  have few := B.walked.few
  have c7 : 7 ≤ c := by
    obtain ⟨_, _, _, e1, -⟩ := Runs.cons (b := must 630 (Kit.le 7 (at_ countAt))) (k := text.drop 1) (runs_text 37 (Runs.one r))
    obtain ⟨x, y, h1, h2, h3⟩ := le_held (must_ok e1).1
    cases h1
    rw [at_val, B.walked.count] at h2; cases h2
    rw [lit_toNat (n := c) (by omega)] at h3; exact h3
  obtain ⟨m, r1, -⟩ := Runs.cut (a := text.take 17) (b := text.drop 17) (by rw [List.take_append_drop]; exact runs_text 37 (Runs.one r))
  have e := count_runs
  split at e
  · rename_i outs ho
    obtain ⟨o, hm, ε, eb, -, e0, H, -⟩ := sweepOf_ran T Y B (K := [1]) (who := id) (fun i hi => by cases List.mem_singleton.1 hi; omega) ⟨fun i hi => ⟨hi, rfl, rfl⟩, fun i hi j hj _ _ ne => absurd ((List.mem_singleton.1 hi).trans (List.mem_singleton.1 hj).symm) ne⟩ ho r1
    have k := List.all_eq_true.mp e o hm
    rw [not_contra H, not_absurd H] at k
    have v : (V.old .b8 0 (countAt - heap)).val ε = .ofNat c := by
      show (ε.g0.load .b8 (.ofNat (ε.base 0 + _))).getD 0 = _
      rw [H.lay.heap, e0, show g.load .b8 (.ofNat (heap + (countAt - heap))) = _ from B.walked.count]; rfl
    have go : ∀ {x : UInt64}, hasF o ⟨.eq, .old .b8 0 (countAt - heap), .lit x, true⟩ = true → c = x.toNat := fun {x} h => by
      have f := H.fact (of_decide_eq_true h)
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
      rw [v] at f
      have := congrArg UInt64.toNat f
      rw [lit_toNat (by omega)] at this; exact this
    simp only [Bool.false_or, counted_, Bool.or_eq_true] at k
    exact k.imp go go
  · cases e

/-- All of the text, the history as a leg of its own. -/
def allLegs : List (List Stm) := settleLegs ++ [[history]]
theorem runs_7 : legsIn (shapes K7.length) K7 7 settleJ allLegs says7 = true := by decide +kernel
/-- Some shapes and then the others, as `sweepsIn_cut`. -/
theorem legsIn_cut {ls : List (List Nat)} {K : List Nat} {n : Nat} {J : List Join} {ps : List (List Stm)} {ok : (Nat → Nat) → Trail → Bool} (k : Nat) (a : legsIn (ls.take k) K n J ps ok = true) (b : legsIn (ls.drop k) K n J ps ok = true) :
    legsIn ls K n J ps ok = true := by
  unfold legsIn at *
  rw [← List.take_append_drop k ls, List.all_append, a, b]; rfl
theorem runs_8a : legsIn ((shapes 6).take 1) K8 8 settleJ allLegs says8 = true := by decide +kernel
theorem runs_8b1 : legsIn (((shapes 6).drop 1).take 10) K8 8 settleJ allLegs says8 = true := by decide +kernel
theorem runs_8b2 : legsIn ((((shapes 6).drop 1).drop 10).take 10) K8 8 settleJ allLegs says8 = true := by decide +kernel
theorem runs_8b3 : legsIn (((((shapes 6).drop 1).drop 10).drop 10).take 10) K8 8 settleJ allLegs says8 = true := by decide +kernel
theorem runs_8b4 : legsIn ((((((shapes 6).drop 1).drop 10).drop 10).drop 10).take 10) K8 8 settleJ allLegs says8 = true := by decide +kernel
theorem runs_8b : legsIn (((shapes 6).drop 1).take 40) K8 8 settleJ allLegs says8 = true := by
  have h1 : (((shapes 6).drop 1).take 40).take 10 = ((shapes 6).drop 1).take 10 := by rw [List.take_take]; rfl
  have h2 : ((((shapes 6).drop 1).take 40).drop 10).take 10 = (((shapes 6).drop 1).drop 10).take 10 := by rw [List.drop_take, List.take_take]; rfl
  have h3 : (((((shapes 6).drop 1).take 40).drop 10).drop 10).take 10 = ((((shapes 6).drop 1).drop 10).drop 10).take 10 := by simp [List.drop_take, List.drop_drop, List.take_take]
  have h4 : (((((shapes 6).drop 1).take 40).drop 10).drop 10).drop 10 = (((((shapes 6).drop 1).drop 10).drop 10).drop 10).take 10 := by simp [List.drop_take, List.drop_drop]
  exact legsIn_cut 10 (h1 ▸ runs_8b1) (legsIn_cut 10 (h2 ▸ runs_8b2) (legsIn_cut 10 (h3 ▸ runs_8b3) (h4 ▸ runs_8b4)))
theorem runs_8c1 : legsIn ((((shapes 6).drop 1).drop 40).take 20) K8 8 settleJ allLegs says8 = true := by decide +kernel
theorem runs_8c2 : legsIn (((((shapes 6).drop 1).drop 40).drop 20).take 20) K8 8 settleJ allLegs says8 = true := by decide +kernel
theorem runs_8d : legsIn (((((shapes 6).drop 1).drop 40).drop 40).take 40) K8 8 settleJ allLegs says8 = true := by decide +kernel
theorem runs_8e : legsIn ((((((shapes 6).drop 1).drop 40).drop 40).drop 40).take 40) K8 8 settleJ allLegs says8 = true := by decide +kernel
theorem runs_8f : legsIn ((((((shapes 6).drop 1).drop 40).drop 40).drop 40).drop 40) K8 8 settleJ allLegs says8 = true := by decide +kernel
theorem runs_8 : legsIn (shapes K8.length) K8 8 settleJ allLegs says8 = true :=
  legsIn_cut 1 runs_8a (legsIn_cut 40 runs_8b (legsIn_cut 20 runs_8c1 (legsIn_cut 20 runs_8c2 (legsIn_cut 40 runs_8d (legsIn_cut 40 runs_8e runs_8f)))))

/-- **What a vault that names no step ledger has for the exits of a batch**: the word of who certified it, that the header is of some exits. No check comes with such a settlement, so its accounts are
seven. L1 compares nothing else with the root and the total that the header has. -/
def HeaderSays (K : List UInt8 → Nat → UInt64) (g : GuestMem) (c : Nat) (A : Nat → Nat) (D : Nat) : Prop :=
  c = 7 → (∀ j, j < 4 → dw g (A 1) (vExecution + 8 * j) = some 0) → ∃ es, HeaderOf K g (A 1) D es

theorem or_none {a b c d : UInt64} (h : (a ||| b) ||| (c ||| d) = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h := congrArg UInt64.toNat h
  simp only [UInt64.toNat_or, UInt64.toNat_zero, Nat.or_eq_zero_iff] at h
  exact ⟨UInt64.toNat_inj.mp h.1.1, UInt64.toNat_inj.mp h.1.2, UInt64.toNat_inj.mp h.2.1, UInt64.toNat_inj.mp h.2.2⟩

deriving instance DecidableEq for Join

/-- **A run of either kind**, without a check or with one: the last state that it comes to, and the memory `m` that the writing of the history began with. -/
theorem settle_ran {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (r : settle.eval S statements (n + 1) 1 g = .ok g') :
    ∃ (Ks : List Nat) (who : Nat → Nat) (o : Trail) (ε : Env) (e : Ev) (es : List Ev) (m : GuestMem), ((c = 7 ∧ Ks = K7 ∧ says7 who o = true) ∨ (c = 8 ∧ Ks = K8 ∧ says8 who o = true)) ∧ (∀ i ∈ K7, i ∈ Ks) ∧ (∀ i ∈ Ks, i < c) ∧
      SameOf Ks A who ∧ ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧ Holds ε (regionsOf Ks who) o.at_.sym g' ∧ (∀ x ∈ o.at_.log, x.holds S ε (regionsOf Ks who)) ∧ (∀ e ∈ o.evs, e.holds S ε (regionsOf Ks who)) ∧
      o.evs = e :: es ∧ Holds ε (regionsOf Ks who) ⟨e.cells, [], e.given⟩ m ∧ Runs S statements [history] m g' := by
  have rs : Runs S statements (settleLegs.flatten ++ [history]) g g' := by rw [legs_text]; exact runs_text 37 (Runs.one r)
  have hj : (settleJ.find? fun j => j.stm = history) = some historyJ := by decide +kernel
  rcases settle_count T Y B r with rfl | rfl
  · obtain ⟨who, o, ε, e, es, m, q, says, eb, ex, e0, H', log, evs, ee, -, Hm, rm⟩ := legsOf_told T Y B (by decide) (by decide) hj rfl runs_7 rs
    exact ⟨K7, who, o, ε, e, es, m, .inl ⟨rfl, rfl, says⟩, fun _ h => h, by decide, q, eb, ex, e0, H', log, evs, ee, Hm, rm⟩
  · obtain ⟨who, o, ε, e, es, m, q, says, eb, ex, e0, H', log, evs, ee, -, Hm, rm⟩ := legsOf_told T Y B (by decide) (by decide) hj rfl runs_8 rs
    exact ⟨K8, who, o, ε, e, es, m, .inr ⟨rfl, rfl, says⟩, by decide, by decide, q, eb, ex, e0, H', log, evs, ee, Hm, rm⟩

/-- What is known of either kind of run. -/
theorem ran_of {S : Runtime} {Q : Asked} {g0 g g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (st : Setting S Q g g' c A D l 1) {Ks : List Nat} {who : Nat → Nat} {o : Trail} {ε : Env} (lt : ∀ i ∈ Ks, i < c)
    {tot : V} {rt : Nat → V} (says : settledSays Ks who tot rt o = true) (eb : ε.base = baseOf A D l) (ex : ε.ext = extOf L) (e0 : ε.g0 = g) (H' : Holds ε (regionsOf Ks who) o.at_.sym g') (log : ∀ x ∈ o.at_.log, x.holds S ε (regionsOf Ks who))
    (evs : ∀ e ∈ o.evs, e.holds S ε (regionsOf Ks who)) : Ran S g0 g g' c D l A L ε (regionsOf Ks who) o := by
  refine ⟨B, st.whole, eb, e0, mem_regionsOf.2 (.inl rfl), mem_regionsOf.2 (.inr (.inr (.inl rfl))), ?_, ?_, H', log, evs⟩
  · simp only [settledSays, portSays, Bool.and_eq_true, decide_eq_true_eq] at says
    have f := H'.fact (of_decide_eq_true says.1.1.1.1.2.1.1.1.1.1.1.1.1.1.1.2)
    have most := B.walked.most; simp only [maxLen] at most
    simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at f
    have v : (V.old .b8 0 (lenAt - heap)).val ε = .ofNat l := by
      show (ε.g0.load .b8 (.ofNat (ε.base 0 + _))).getD 0 = _
      rw [H'.lay.heap, e0, show g.load .b8 (.ofNat (heap + (lenAt - heap))) = _ from B.walked.long]; rfl
    rw [v, lit_toNat (n := l) (by omega)] at f; exact f
  · have := (ground (who := who) B lt).long
    unfold Env.Long Env.at_ at *; rw [eb, ex, e0]; exact this

/-- **What a settlement does to the accounts of its transaction**, of any vault: with no premise on its books nor on who certified it. So the books of every other vault stay right, even where a committee signs for a header
that is of nothing. -/
theorem settle_foot {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {Q : Asked} {Tx : Acc → Prop} {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (r : settle.eval S statements (n + 1) 1 g = .ok g')
    (st : Setting S Q g g' c A D l 1) : Foot S Q Tx g g' c A D l 1 := by
  obtain ⟨Ks, who, o, ε, -, -, -, says, kt, lt, q, eb, ex, e0, H', log, evs, -⟩ := settle_ran T Y B r
  rcases says with ⟨-, rfl, says⟩ | ⟨-, rfl, says⟩
  · simp only [says7, Bool.and_eq_true] at says
    exact settled_foot T Y kt lt q ex (ran_of B st lt says.1.1.1 eb ex e0 H' log evs) says.1.1.1
  · simp only [says8, Bool.and_eq_true, List.any_eq_true] at says
    obtain ⟨-, e, -, -, says⟩ := says
    exact settled_foot T Y kt lt q ex (ran_of B st lt says eb ex e0 H' log evs) says

/-- The exits read by either settlement mode, at the addresses of this run. -/
def BatchSource (K : List UInt8 → Nat → UInt64) (g : GuestMem) (c : Nat) (A : Nat → Nat)
    (D : Nat) (es : List Exit) : Prop :=
  (c = 7 ∧ HeaderOf K g (A 1) D es) ∨ (c = 8 ∧ Told K g (A 7) es)

/-- A successful settlement has a source for the exits. The exact step and
books hold for every matching opening, so a caller can use its own batch
without assuming uniqueness of the hash preimage. -/
theorem settle_run {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {K : List UInt8 → Nat → UInt64} (hK : Hashes S K) {H : Comp} {N : Native Unit} {vault : Dg} {Q : Asked} {Tx : Acc → Prop} (told : ∀ x, Tx x → ∃ es, Telling K x.g x.a es)
    {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (r : settle.eval S statements (n + 1) 1 g = .ok g') (st : Setting S Q g g' c A D l 1)
    (chk : ∀ i, i < c → (Acc.mk g (A i)).own (progOf g D l) → (Acc.mk g (A i)).w 0 = some checkTag → Tx ⟨g, A i⟩) (word : HeaderSays K g c A D)
    {P : Port} {Bs : List (List Exit)} {rent more slot now : Nat} (clk : Tells S now) (since : Since H Q N vault slot (patient P more)) (mine : Mine P) (hV : Held P rent g (A 1)) (seat : Seat more P Bs g (A 1))
    (right : Right S K Q g g c A D l 1 P Bs) :
    (∃ es, BatchSource K g c A D es) ∧
    ∀ es, BatchSource K g c A D es → Leaves_ H N vault S Tx K Q g g' c A D l P Bs rent more now es := by
  obtain ⟨Ks, who, o, ε, -, -, -, says, kt, lt, q, eb, ex, e0, H', log, evs, -⟩ := settle_ran T Y B r
  rcases says with ⟨rfl, rfl, says⟩ | ⟨rfl, rfl, says⟩
  · simp only [says7, Bool.and_eq_true] at says
    obtain ⟨⟨⟨says, nl⟩, -⟩, -⟩ := says
    have R := ran_of B st lt says eb ex e0 H' log evs
    have w1 : who 1 = 1 := by have := says; simp only [settledSays, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1.1.1.1.1.1.2
    have p1 := placeIn (Ks := K7) (who := who) B e0 eb (j := 1) (by decide) (by decide) w1
    obtain ⟨z0, z1, z2, z3⟩ := or_none (R.eq nl)
    obtain ⟨es, hd_⟩ := word rfl fun j hj => by
      have a := p1.old st.whole B (o := aData + (vExecution + 8 * j)) (by have : vExecution = 578 := rfl; have : aData = 88 := rfl; omega)
      refine a.trans (congrArg some ?_)
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · exact z0
      · exact z1
      · exact z2
      · exact z3
    refine ⟨⟨es, .inl ⟨rfl, hd_⟩⟩, ?_⟩
    rintro fs (⟨_, header⟩ | ⟨bad, _⟩)
    · exact settled_kept T Y kt lt B st q H' e0 eb ex R says (R.said header) clk since mine hV seat right
    · cases bad
  · simp only [says8, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at says
    obtain ⟨⟨w7, -⟩, e, he, rt, says⟩ := says
    have R := ran_of B st lt says eb ex e0 H' log evs
    have w1 : who 1 = 1 := by have := says; simp only [settledSays, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1.1.1.1.1.1.2
    have p1 := placeIn (Ks := K8) (who := who) B e0 eb (j := 1) (by decide) (by decide) w1
    have p7 := placeIn (Ks := K8) (who := who) B e0 eb (j := 7) (by decide) (by decide) w7
    have nm := rt
    simp only [rootIs, Bool.and_eq_true] at nm
    obtain ⟨own, tag⟩ := named_ok st.whole B H' e0 eb (by decide) nm.1.1.1.1.1.1
    obtain ⟨es, tl⟩ := told _ (chk 7 (by decide) own tag)
    refine ⟨⟨es, .inr ⟨rfl, tl.told⟩⟩, ?_⟩
    rintro fs (⟨bad, _⟩ | ⟨_, source⟩)
    · cases bad
    · exact settled_kept T Y kt lt B st q H' e0 eb ex R says (R.root T hK p1 p7 he rt source) clk since mine hV seat right

/-- The common handler invariant projected from `settle_run`. One thing is asked of the run beside what every handler has (`Kept`), and that only where the vault names no
step ledger: that the header that was certified is of some exits (`HeaderSays`). Nothing on L1 says so but the word of who certified it. -/
theorem settle_kept {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {K : List UInt8 → Nat → UInt64} (hK : Hashes S K) {H : Comp} {N : Native Unit} {vault : Dg} {Q : Asked} {Tx : Acc → Prop} (told : ∀ x, Tx x → ∃ es, Telling K x.g x.a es) :
    KeptWhen (fun g c A D _ => HeaderSays K g c A D) H N vault S Tx K Q 1 settle := by
  intro g0 g g' c D l n A L B r st _ chk w P Bs rent more slot now _ clk since mine _ hV seat right
  obtain ⟨⟨es, source⟩, result⟩ := settle_run T Y hK told B r st chk w clk since mine hV seat right
  obtain ⟨ib, seq, k, _, _, _, step, rest⟩ := result es source
  exact .inr ⟨settledPort P ib.toNat es (dgOf g (.ofNat (D + hPost))) now, more_ (Bs ++ [es]) k, [], .inr step, rest⟩
#assert_std_axioms runs_7 runs_8 tooth_settlement_replayed settle_ran settle_foot settle_run settle_kept
end Settle
end SolanaLift.Vault
