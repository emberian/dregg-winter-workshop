-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Resolves
import SolanaLift.Vault.Posted

/-!
# An account that lands is an exit that is claimed

`land_acts`: a landing that goes through is the model's `claim`, of an exit that has the account's address, or its shell's where a departure is given back. The path that it shows is hashed as `claim`'s is
(`claimRoot_ok`), its bit in the batch's record is written once (`bit_ok`), and the rest, whether the account is a token account or not and whether it grows, takes the exit's lamports from the vault and
nothing else of it.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Life Crossing

set_option autoImplicit false

/-- Who carries the landing may be who paid for the batch's record. -/
def landerToo (i : Nat) : Nat := if i = 3 then 0 else i

/-! ## The text, in parts -/

def landHead : List Stm := land.list.take 4 ++ [exitPlace]
def landTail : List Stm := exitTaken.list.drop 3 ++ land.list.drop 5
theorem land_text : land.list = land.list.take 4 ++ (takeExit :: land.list.drop 5) := by decide +kernel
theorem take_text : takeExit.list = [exitPlace] ++ (.call 9 :: sameRoot :: exitTaken.list) := by decide +kernel

def landPs (who : Nat → Nat) : List (Nat × Nat) := [(xVault, 2), (xBatch, 3), (xSponsor, who 3 + 1), (xLander, 1), (xKey, 5), (xShell, 6), (dataAt, rData), (idAt, rProg)]
def landJ : List Join := { stm := marked (w8 shell (sf sMark)) (at_ xOwner) (at_ xBytes) (at_ xLen), outs := [heapAt lanes 520] } :: rent.branches.map fun s => { stm := s, outs := [heapAt perByteAt 8] }

/-- Up to the path: only the heap is written, the batch's record is this program's at the address of the claim's number, the exit has a place in it, and it is for the account or its shell. -/
def landLooks (who : Nat → Nat) (o : Trail) : Bool :=
  o.at_.sym.cells.all Cell.inHeap && (landPs who).all (fun x => Sym.look .b8 0 (x.1 - heap) o.at_.sym.cells = some (.ptr x.2 0)) &&
  (Sym.look .b8 0 (xTo - heap) o.at_.sym.cells = some (.ptr 5 aKey) || Sym.look .b8 0 (xTo - heap) o.at_.sym.cells = some (.ptr 6 aKey)) &&
  [⟨.lt, .old .b4 rData cIndex, .lit 256, true⟩] ∈ o.at_.sym.facts && tagFree o.at_ && (List.range 4).all (fun j => [⟨.eq, .old .b8 3 (aOwner + 8 * j), .old .b8 rProg (8 * j), true⟩] ∈ o.at_.sym.facts) &&
  o.at_.log.any fun c => findsAt c "SSQBATCH" 2 rData cSeq 8 && (List.range 4).all fun j => [⟨.eq, .old .b8 3 (aKey + 8 * j), .new (c.given + j), true⟩] ∈ o.at_.sym.facts

/-- One of several was found to be so, and of each that it is not. -/
def noneOf (s : Sym) : Bool := s.facts.any fun l => l.all fun f => f.op = .eq && f.is = true && [⟨.ne, f.a, f.b, true⟩] ∈ s.facts

theorem not_noneOf {ε : Env} {U : List Nat} {s : Sym} {g : GuestMem} (H : Holds ε U s g) : noneOf s = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨l, hl, h⟩ := List.any_eq_true.1 h
  obtain ⟨f, hf, a⟩ := H.facts l hl
  have := List.all_eq_true.mp h f hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨e1, e2⟩, m⟩ := this
  have b := H.fact m
  unfold Fact.holds at a b
  rw [e1, e2] at a
  simp only [evalJcc64, beq_iff_eq, bne_iff_ne] at a b
  exact b a

def Ks : List Nat := [0, 1, 2, 3, 4, 5]
def landRuns (who : Nat → Nat) : Bool := match sweep (regionsOf Ks who) landJ 4000 ⟨⟨begins Ks who, [], landHead⟩, []⟩ with
  | some outs => outs.all fun o => noneOf o.at_.sym || landLooks who o | none => false
theorem land_runs_id : landRuns id = true := by decide +kernel
theorem land_runs_too : landRuns landerToo = true := by decide +kernel

/-- From the bit on: what the vault has. -/
def landPays (o : Trail) : Bool :=
  let l (p : Nat) (v : V) : Bool := Sym.look .b8 2 p o.at_.sym.cells = some v
  keeps o.at_.sym 2 fields && Sym.look .b1 2 (aData + vFrozen) o.at_.sym.cells = some (.old .b1 2 (aData + vFrozen)) && l (aData + vClaimed) (.bin .add (was 2 vClaimed) asked) && l aLamports (.bin .sub (lam 2) asked) &&
  tagFree o.at_ && [⟨.le, asked, .bin .sub most (was 2 vClaimed), true⟩, ⟨.le, asked, lam 2, true⟩].all fun f : Fact => [f] ∈ o.at_.sym.facts
def landWs (who : Nat → Nat) : List (Nat × V) := (landPs who).map fun x => (x.1, .ptr x.2 0)
def payRuns (who : Nat → Nat) : Bool := match sweep (regionsOf Ks who) landJ 4000 ⟨⟨{ words (landWs who) with facts := [] }, [], landTail⟩, []⟩ with
  | some outs => outs.all landPays | none => false
theorem pay_runs_id : payRuns id = true := by decide +kernel
theorem pay_runs_too : payRuns landerToo = true := by decide +kernel

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} {S : Runtime} {K : List UInt8 → Nat → UInt64} {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat}

/-- **An account that lands is the model's claim**, or two things that were hashed have one digest (`Collides`). The premises are those of `claim_acts`. -/
theorem land_acts (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K) (B : Began g0 g c A L D l) (Wh : Whole g D l) (h : Crossing.land.eval S statements (n + 1) d g = .ok g') (c6 : 6 ≤ c)
    {who : Nat → Nat} (hw : who = id ∨ who = landerToo) (q : SameOf Ks A who) {P : Port} {rent now : Nat} (hV : Held P rent g (A 1)) (hP : Paid P g (A 1)) (k : Kept' P.v) {first : Nat} {es : List Exit}
    (hrec : (∀ j, j < 4 → ∀ x, wd g (A 2 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) →
      Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQBATCH", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 (wAt g (.ofNat (D + cSeq)))] (dgOf g (.ofNat (A 2 + aKey))) →
      IsBatch K P g (A 2) (dgOf g (.ofNat (A 1 + aKey))) (wAt g (.ofNat (D + cSeq))) first es) :
    ∃ i to, (to = dgOf g (.ofNat (A 4 + aKey)) ∨ to = dgOf g (.ofNat (A 5 + aKey))) ∧ (Collides K (dgOf g (.ofNat (A 1 + aKey))) (wAt g (.ofNat (D + cSeq))) es (sibsOf g D) i (claimExit g D to) ∨
      ∃ m, P.v.exits[first + i]? = some (to, m) ∧ first + i ∉ P.v.claimed ∧ Acts H Q N vault now P [(to, m)] (claimedPort P (first + i) m) ∧ Held (claimedPort P (first + i) m) rent g' (A 1) ∧
        Paid (claimedPort P (first + i) m) g' (A 1) ∧ TagSame g g') := by
  have W := B.walked
  have F := B.flat
  have few := W.few; have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have ai : ∀ i, i < 6 → input ≤ A i ∧ A i + 10328 ≤ D := fun i hi => by
    have := W.walk.low i (by omega); have t := W.walk.top i (by omega); simp only [span, aData, growth] at t; omega
  have a1 := ai 1 (by decide); have a2 := ai 2 (by decide); have a4 := ai 4 (by decide); have a5 := ai 5 (by decide)
  have ltK : ∀ i ∈ Ks, i < c := fun i hi => by have : ∀ i ∈ Ks, i < 6 := by decide
                                               have := this i hi; omega
  have own : ∀ i, i = 1 ∨ i = 2 → who i = i := fun i hi => by rcases hw with rfl | rfl <;> rcases hi with rfl | rfl <;> rfl
  have mem : 0 ∈ regionsOf Ks who ∧ 2 ∈ regionsOf Ks who ∧ rData ∈ regionsOf Ks who := by rcases hw with rfl | rfl <;> decide
  have R : Roomy 32768 g := by
    obtain ⟨y, hy⟩ := Wh.heap
    exact roomy_of F (o := 32760) (by decide) hy
  have there : ∀ {w : MemWidth} {p : Nat}, input ≤ p → p + size w ≤ D + l + 32 → ∃ x, g.load w (.ofNat p) = some x := fun h1 h2 => by
    obtain ⟨y, hy⟩ := Wh.input
    exact load_below F hy (by omega) (by omega) (.inl h1)
  -- Up to the path.
  have r := (Runs.one h).list
  rw [land_text] at r
  obtain ⟨m0, r1, r⟩ := Runs.cut r
  obtain ⟨n1, d1, m9, e1, rz⟩ := r.cons
  have r2 := (Runs.one e1).list
  rw [take_text] at r2
  obtain ⟨m, r3, r2⟩ := Runs.cut r2
  obtain ⟨n2, d2, m1, e2, r2⟩ := (Runs.called (b := exitRootF) rfl r2).cons
  obtain ⟨n3, d3, m1', e3, r2⟩ := r2.cons
  obtain ⟨m3, rb, rc⟩ := Runs.cut (a := exitTaken.list.take 3) (b := exitTaken.list.drop 3) r2
  have hd : landRuns who = true := by rcases hw with rfl | rfl; exact land_runs_id; exact land_runs_too
  unfold landRuns at hd
  split at hd
  case h_2 => cases hd
  rename_i outs hs
  obtain ⟨o, ho, ε, eb, -, e0, Kh, log, -⟩ := sweepOf_ran T Y B ltK q hs (r1.join r3)
  have says := List.all_eq_true.mp hd o ho
  rw [not_noneOf Kh, Bool.false_or] at says
  simp only [landLooks, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true, List.mem_range] at says
  obtain ⟨⟨⟨⟨⟨⟨cells, ps⟩, tw⟩, fi⟩, ft⟩, fo⟩, cl, hc, fc, fk⟩ := says
  have b0 : ε.base 0 = heap := Kh.lay.heap
  have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  have b3 : ε.base 3 = A 2 := by rw [eb]; exact base_acct (i := 2) (by decide)
  have b5 : ε.base 5 = A 4 := by rw [eb]; exact base_acct (i := 4) (by decide)
  have b6 : ε.base 6 = A 5 := by rw [eb]; exact base_acct (i := 5) (by decide)
  have bd : ε.base rData = D := by rw [eb]; rfl
  have bp : ε.base rProg = D + l := by rw [eb]; rfl
  have old : ∀ {w : MemWidth} {r o a : Nat} {x : UInt64}, ε.base r = a → g.load w (.ofNat (a + o)) = some x → (V.old w r o).val ε = x := fun hb e => by
    show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [hb, e0, e]; rfl
  have Km : Keeps [(heap, 32768)] g m := by have := Kh.only_heap (List.all_eq_true.mpr cells); rwa [e0] at this
  have say : ∀ {p : Nat} {v : V}, heap ≤ p → p + 8 ≤ heap + 32768 → Sym.look .b8 0 (p - heap) o.at_.sym.cells = some v → wd m p = some (v.val ε) := fun h1 h2 hl =>
    Kh.heap_word mem.1 (N := 32768) (by rw [e0]; exact R) (Nat.le_refl _) h1 h2 hl
  have pw : ∀ x ∈ landPs who, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768 := by rcases hw with rfl | rfl <;> decide
  have note : ∀ x ∈ landPs who, wd m x.1 = some (.ofNat (baseOf A D l x.2)) := fun x hx => by
    have := say (pw x hx).1 (pw x hx).2 (ps x hx)
    rw [this]; show some (UInt64.ofNat (ε.base x.2 + 0)) = _; rw [eb]; rfl
  obtain ⟨ix, hix⟩ := there (w := .b4) (p := D + cIndex) (by omega) (by simp only [size, cIndex]; omega)
  have small : ix.toNat < 256 := by
    have := Kh.fact fi
    simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at this
    rwa [old bd hix] at this
  have place : Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQBATCH", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 (wAt g (.ofNat (D + cSeq)))] (dgOf g (.ofNat (A 2 + aKey))) := by
    have := derived_then T (log cl hc) mem.1 (by rw [e0]; exact R) (by decide) fc (by rw [b2]; omega) (by rw [bd]; omega) (by rw [bp]; omega) (by decide)
    simp only [Env.at_, b2, bd, bp, e0, Nat.add_zero, bytes_word] at this
    have key : dgOf g (.ofNat (A 2 + aKey)) = dg4 fun j => ε.gave (cl.given + j) := by
      refine dg4_congr fun j hj => ?_
      obtain ⟨x, hx⟩ := there (w := .b8) (p := A 2 + (aKey + 8 * j)) (by omega) (by simp only [size, aKey]; omega)
      have f := Kh.fact (fk j hj)
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
      rw [old b3 hx] at f
      show wAt g (_ + _) = _
      rw [ofNat_add, Nat.add_assoc, wAt_load F hx, f]; rfl
    rw [key]; exact this
  have E := hrec (fun j hj x hx y hy => by
    have := Kh.fact (fo j hj)
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at this
    rwa [old b3 hx, old bp hy] at this) place
  -- Whom it is for, and the path.
  obtain ⟨t, ht, hto⟩ : ∃ t, (t = A 4 ∨ t = A 5) ∧ wd m xTo = some (.ofNat (t + aKey)) := by
    rcases tw with e | e
    · exact ⟨A 4, .inl rfl, by rw [say (by decide) (by decide) e]; show some (UInt64.ofNat (ε.base 5 + aKey)) = _; rw [b5]⟩
    · exact ⟨A 5, .inr rfl, by rw [say (by decide) (by decide) e]; show some (UInt64.ofNat (ε.base 6 + aKey)) = _; rw [b6]⟩
  have tr : input ≤ t ∧ t + 10328 ≤ D := by rcases ht with rfl | rfl <;> assumption
  have ka : aKey = 8 := rfl
  have wV := note (xVault, 2) (by simp [landPs]); have wD := note (dataAt, rData) (by simp [landPs])
  have Z : Shows m (.ofNat (A 1)) (.ofNat D) (.ofNat (t + aKey)) := ⟨by rw [wV, show baseOf A D l 2 = A 1 from base_acct (i := 1) (by decide)], wD, hto, by rw [lit_toNat (by omega)]; omega, by rw [lit_toNat (by omega)]; omega, by
    rw [lit_toNat (by omega)]; intro x hx
    have cs : slices = 12884902192 := rfl
    have cn : nameAt 1 = 12884903648 := rfl
    have cx : xNode = 12884904416 := rfl
    simp only [rootW, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp only <;> omega, by rw [lit_toNat (by omega)]; omega⟩
  obtain ⟨Kr, root⟩ := claimRoot_ok T.tidy hK F Km Z (by omega) (by omega) hix e2
  have dt : dgOf m (.ofNat (t + aKey)) = dgOf g (.ofNat (t + aKey)) := Km.dg (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega)
  rw [dt] at root
  have Kr' : Keeps [(heap, 32768)] m m1 := Kr.widen fun x hx => ⟨_, List.mem_singleton_self _, by
    simp only [rootW, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> decide⟩
  have K1 := Km.trans Kr'
  have note1 : ∀ x ∈ landPs who, wd m1 x.1 = some (.ofNat (baseOf A D l x.2)) := fun x hx => by
    rw [Kr.wd Km.flat (by have := pw x hx; omega) ?_]; exact note x hx
    have : ∀ x ∈ landPs who, Off rootW x.1 8 := by rcases hw with rfl | rfl <;> decide
    exact this x hx
  have wB : wd m1 xBatch = some (.ofNat (A 2)) := by rw [note1 (xBatch, 3) (by simp [landPs]), show baseOf A D l 3 = A 2 from base_acct (i := 2) (by decide)]
  have wD1 := note1 (dataAt, rData) (by simp [landPs])
  obtain ⟨es_, same⟩ := same_words e3
  obtain rfl : m1 = m1' := es_.symm
  have be : sf bExits = 128 := rfl
  have xn : xNode = 12884904416 := rfl
  have eq_ : dgOf m1 (.ofNat xNode) = dgOf g (.ofNat (A 2 + sf bExits)) := by
    rw [← K1.dg (a := .ofNat (A 2 + sf bExits)) (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega)]
    refine dg4_congr fun j hj => ?_
    obtain ⟨x, h1, h2⟩ := same j hj
    have h1 : m1.load .b8 (UInt64.ofNat xNode + off (.ofNat (0 + 8 * j))) = some x := h1
    rw [show w8 (at_ xBatch) (sf bExits + 8 * j) = _root_.SolanaLift.Vault.E.ld .b8 (at_ xBatch) (sf bExits + 8 * j) from rfl, ld_at wB] at h2
    rw [ofNat_off _ (by omega), Nat.zero_add] at h1; rw [ofNat_off _ (by omega)] at h2
    show wAt m1 (_ + _) = wAt m1 (_ + _)
    rw [ofNat_add, ofNat_add, wAt_load K1.flat h1, Nat.add_assoc, wAt_load K1.flat h2]
  refine ⟨ix.toNat, dgOf g (.ofNat (t + aKey)), by rcases ht with rfl | rfl <;> simp, ?_⟩
  have shown := exit_shown (K := K) (vault := dgOf g (.ofNat (A 1 + aKey))) (seq := wAt g (.ofNat (D + cSeq))) (es := es) (sibs := sibsOf g D) (i := ix.toNat) (e := claimExit g D (dgOf g (.ofNat (t + aKey)))) (by simp [sibsOf]) small
    ((root.symm.trans eq_).trans E.root)
  refine shown.imp id fun is => ?_
  -- The bit.
  obtain ⟨kb, bit0, -⟩ := bit_ok (D := D) (a := A 2) K1.flat wB wD1 (by omega) (by rw [K1.load F (by rw [lit_toNat (by simp only [cIndex]; omega)]; exact off_heap (by omega))]; exact hix) small rb
  have lt : ix.toNat < es.length := (List.getElem?_eq_some_iff.1 is).1
  have fw := E.few
  have cb : sf bClaimed = 232 := rfl
  have fresh : first + ix.toNat ∉ P.v.claimed := fun x => by
    have := (E.bits _ lt).2 x
    have e : Life.taken m1 (A 2) ix.toNat = Life.taken g (A 2) ix.toNat := by
      unfold Life.taken
      rw [K1.byte _ fun ⟨w, hw', p1, p2⟩ => by cases List.mem_singleton.1 hw'; rw [lit_toNat (by omega)] at p1 p2; dsimp only at p1 p2; omega]
    rw [← e, bit0] at this; cases this
  obtain ⟨ya, ha⟩ := there (w := .b8) (p := D + cAmount) (by omega) (by simp only [cAmount, size]; omega)
  have am : wAt g (.ofNat (D + cAmount)) = ya := wAt_load F ha
  have run := E.run ix.toNat _ is
  rw [show (claimExit g D (dgOf g (.ofNat (t + aKey)))).n.toNat = ya.toNat from congrArg UInt64.toNat am] at run
  have run : P.v.exits[first + ix.toNat]? = some (dgOf g (.ofNat (t + aKey)), ya.toNat) := run
  have rich := rich_exit k run fresh
  have grow : gone P.v.exits 0 ((first + ix.toNat) :: P.v.claimed) = gone P.v.exits 0 P.v.claimed + ya.toNat := gone_cons fresh _ _ (Nat.zero_le _) run
  -- The payment.
  have K3 : Keeps [(heap, 32768), (A 2 + (sf bClaimed + ix.toNat / 8), 1)] g m3 := (K1.mono (by simp)).trans (kb.mono (by simp))
  have ap := q.apart 1 (by decide) 2 (by decide) (own 1 (.inl rfl)) (own 2 (.inr rfl)) (by decide)
  have apr := W.walk.apart 1 2 (by omega) (by omega)
  simp only [span, aData, growth] at apr
  have off_ : ∀ x ∈ [(heap, 32768), (A 2 + (sf bClaimed + ix.toNat / 8), 1)], A 1 + 10328 ≤ x.1 ∨ x.1 + x.2 ≤ A 1 := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp only; omega
    · simp only; rcases apr with ⟨e, -⟩ | e | e
      · exact absurd e ap
      · omega
      · omega
  have hV3 := hV.kept K3 F (by omega) off_
  have c1 : m3.load .b8 (.ofNat (A 1 + (aData + vClaimed))) = g.load .b8 (.ofNat (A 1 + (aData + vClaimed))) := K3.load F fun x hx => by
    rw [lit_toNat (by have : aData + vClaimed < 10000 := by decide
                      omega)]; have := off_ x hx; have : aData + vClaimed + 8 ≤ 10328 := by decide
    simp only [size]; omega
  have pr : payRuns who = true := by rcases hw with rfl | rfl; exact pay_runs_id; exact pay_runs_too
  unfold payRuns at pr
  split at pr
  case h_2 => cases pr
  rename_i outs' hs'
  have lens : ∀ i, i ∈ Ks → aData + ((wd m3 (A i + aLen)).getD 0).toNat ≤ extOf L (i + 1) := fun i hi => by
    have hc := ltK i hi
    have ii := ai i (by have : ∀ i ∈ Ks, i < 6 := by decide
                        exact this i hi)
    have h3 : L i ≤ 2 ^ 24 := W.walk.most i hc
    have al : aLen = 80 := rfl
    have t2 := W.walk.apart i 2 hc (by omega); simp only [span, aData, growth] at t2
    rw [K3.wd F (by omega) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp only; omega
      · simp only; rcases t2 with ⟨e, -⟩ | e | e <;> omega), W.walk.len i hc, Option.getD_some, lit_toNat (by omega)]
    unfold extOf rData rProg; rw [ite_eq_right (by omega)]; show _ ≤ aData + L i + growth; omega
  have six : ∀ i ∈ Ks, i < 6 := by decide
  obtain ⟨o', ho', ε', eb', -, e0', K'⟩ := sweep_words T Y kb.flat (begins_holds F W ltK q).lay ⟨fun r hr h1 h2 => by
      rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
      · omega
      · simp [rData] at h2
      · simp [rProg] at h2
      · show aData + ((wd m3 (baseOf A D l (i + 1) + aLen)).getD 0).toNat ≤ _
        rw [base_acct (by have := ltK i hi; omega)]; exact lens i hi, fun r hr h1 h2 => by
      rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
      · omega
      · simp [rData] at h2
      · simp [rProg] at h2
      · show input ≤ baseOf A D l (i + 1)
        rw [base_acct (by have := ltK i hi; omega)]; exact (ai i (six i hi)).1⟩ (ws := landWs who) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      refine ⟨(pw y hy).1, rfl, fun z hz => ?_⟩
      have hz : wd m3 y.1 = some z := hz
      rw [kb.wd K1.flat (by have := pw y hy; omega) (fun w hw' => by cases List.mem_singleton.1 hw'; have := pw y hy; simp only; omega)] at hz
      rw [note1 y hy] at hz
      cases hz; rfl) (fs := []) (fun _ h => by cases h) (fun _ h => by cases h) hs' (rc.join rz)
  have says := List.all_eq_true.mp pr o' ho'
  simp only [landPays, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true] at says
  obtain ⟨⟨⟨⟨⟨kf, lf⟩, lc⟩, ll⟩, lt'⟩, f1, f2⟩ := says
  have b2' : ε'.base 2 = A 1 := by rw [eb']; exact base_acct (D := D) (l := l) (i := 1) (by decide)
  have bd' : ε'.base rData = D := by rw [eb']; rfl
  have old' : ∀ {w : MemWidth} {r o a : Nat} {x : UInt64}, ε'.base r = a → m3.load w (.ofNat (a + o)) = some x → (V.old w r o).val ε' = x := fun hb e => by
    show (ε'.g0.load _ (.ofNat (ε'.base _ + _))).getD 0 = _; rw [hb, e0', e]; rfl
  have after : ∀ {w : MemWidth} {o'' : Nat} {v : V} {y : UInt64}, o'' + size w ≤ 10328 → Sym.look w 2 o'' o'.at_.sym.cells = some v → m3.load w (.ofNat (A 1 + o'')) = some y → g'.load w (.ofNat (A 1 + o'')) = some (v.val ε') := fun ho hl e => by
    have := K'.field mem.2.1 ho hl (y := _) (by rw [e0']; show m3.load _ (.ofNat (ε'.base _ + _)) = _; rw [b2']; exact e)
    rwa [show ε'.at_ _ _ = .ofNat (_ + _) from congrArg (fun a => UInt64.ofNat (a + _)) b2'] at this
  obtain ⟨xc, h1, h2⟩ := hP.claimed
  obtain ⟨lv, v1, v2⟩ := hV3.lamports
  have h1' := c1.trans h1
  have ha' : m3.load .b8 (.ofNat (D + cAmount)) = some ya := by
    rw [K3.load F fun x hx => ?_]; exact ha
    rw [lit_toNat (by simp only [cAmount]; omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only [size, cAmount] <;> omega
  have va : asked.val ε' = ya := old' bd' ha'
  have vc : (was 2 vClaimed).val ε' = xc := old' b2' h1'
  have vl : (lam 2).val ε' = lv := old' b2' v1
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have := xc.toNat_lt; have := ya.toNat_lt
  have g1 := K'.fact f1; have g2 := K'.fact f2
  simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at g1 g2
  rw [va, show (V.bin .sub most (was 2 vClaimed)).val ε' = 0xffffffffffffffff - xc by show _ - V.val ε' _ = _; rw [vc]; rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at g1
  rw [va, vl] at g2
  have kw : ∀ o ∈ fields, ∀ x, dw m3 (A 1) o = some x → dw g' (A 1) o = some x := fun o ho x e => by
    have := kept_word K' mem.2.1 kf ho (x := x) (by rw [b2', e0']; exact e)
    rwa [b2'] at this
  have go : ∀ {o : Nat}, o ∈ fields → ∀ {p : UInt64 → Prop}, (∃ x, dw m3 (A 1) o = some x ∧ p x) → ∃ x, dw g' (A 1) o = some x ∧ p x := fun ho _ ⟨x, e, q⟩ => ⟨x, kw _ ho x e, q⟩
  refine ⟨ya.toNat, run, fresh, .rest P _ _ (.claim P.v _ _ _ run fresh rich) rfl rfl rfl, ⟨?_, go (by decide) hV3.made, go (by decide) hV3.sum, go (by decide) hV3.inbox, go (by decide) hV3.taken, go (by decide) hV3.exited,
    go (by decide) hV3.reclaimed, go (by decide) hV3.escaped, go (by decide) hV3.settled, go (by decide) hV3.lease, go (by decide) hV3.wind, go (by decide) hV3.window, go (by decide) hV3.gap, go (by decide) hV3.next, ?_,
    ⟨_, after (by decide) ll v1, ?_⟩⟩, ⟨⟨_, after (by decide) lc h1', ?_⟩⟩, fun t ht => ?_⟩
  · exact (after (by decide) lf hV3.frozen).trans (congrArg some (old' b2' hV3.frozen))
  · obtain ⟨x, hx, e⟩ := hV3.root
    have : ∀ i, i < 4 → vState + 8 * i ∈ fields := by decide
    exact ⟨x, fun i hi => kw _ (this i hi) _ (hx i hi), e⟩
  · show ((lam 2).val ε' - asked.val ε').toNat = rent + (P.v.lamports - ya.toNat)
    rw [vl, va, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr g2)]; omega
  · show ((was 2 vClaimed).val ε' + asked.val ε').toNat = gone P.v.exits 0 ((first + ix.toNat) :: P.v.claimed)
    rw [vc, va, UInt64.toNat_add, grow]; omega
  · have t1 := tag_run Kh mem.1 e0 ft t ht
    have t2 : wd m1 tagAt = some t := by rw [Kr.wd Km.flat (by decide) (by decide)]; exact t1
    have t3 := tag_off kb K1.flat (tag_input fun w hw' => by cases List.mem_singleton.1 hw'; simp only; omega) t t2
    exact tag_run K' mem.1 e0' lt' t t3

#assert_std_axioms land_acts
end SolanaLift.Vault
