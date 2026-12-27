-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.ProgramLife

/-!
# What `OPEN` leaves in the new vault

`open_port`: the account that `OPEN` made is a port with nothing in it, whose first slot is no sooner than the one that the runtime told, and whose gap is at most `maxWind`.

The text is run in two stages. Up to the call that makes the account its tests say what the instruction asked for (`openHead`). The account is then all zero (`create_ok`), and the rest is run from the memory
after the call (`openTail`): a word that the rest does not write is zero still.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

/-- A port on its first day. -/
def fresh_ (root : Dg) (start lease wind window gap : Nat) : Port := ⟨⟨[], 0, [], root, start, lease, wind, false, [], [], [], [], 0, []⟩, [], window, gap⟩

/-- The statement that makes the account. -/
def openMakes : Stm := Life.open_.list.getD 2 .skip
def openHead : List Stm := Life.open_.list.take 2 ++ openMakes.list.dropLast
def openTail : List Stm := Life.open_.list.drop 3
theorem open_text : Life.open_.list = Life.open_.list.take 2 ++ (openMakes :: openTail) := by decide +kernel
theorem makes_text : openMakes.list = openMakes.list.dropLast ++ [.call fCreate] := by decide +kernel

/-- What the account is made with: who pays, where, the number of its seeds and its size. -/
def makesWs : List (Nat × V) := [(idAt, .ptr rProg 0), (cPayer, .ptr 1 0), (cTarget, .ptr 2 0), (cSeeds, .lit 3), (cLen, .lit (.ofNat vaultLen)), (dataAt, .ptr rData 0), (table, .ptr 1 0), (table + 8, .ptr 2 0)]
def headSays (o : Trail) : Bool :=
  makesWs.all (fun x => Sym.look .b8 0 (x.1 - heap) o.at_.sym.cells = some x.2) && Sym.look .b8 1 aLen o.at_.sym.cells = some (.old .b8 1 aLen) &&
  ([⟨.le, .old .b8 rData iGap, .old .b8 rData iWindow, true⟩] : List Fact) ∈ o.at_.sym.facts && ([⟨.le, .old .b8 rData iWindow, .lit (.ofNat maxWind), true⟩] : List Fact) ∈ o.at_.sym.facts &&
  Sym.look .b8 rData iGap o.at_.sym.cells = some (.old .b8 rData iGap) &&
  ((List.range 4).map fun j => ⟨.ne, .old .b8 rData (iExecution + 8 * j), .lit 0, true⟩) ∈ o.at_.sym.facts &&
  (List.range 4).all (fun j => Sym.look .b8 rData (iExecution + 8 * j) o.at_.sym.cells = some (.old .b8 rData (iExecution + 8 * j))) &&
  ([⟨.ne, .old .b8 rData iWind, .lit 0, true⟩] : List Fact) ∈ o.at_.sym.facts &&
  Sym.look .b8 rData iWind o.at_.sym.cells = some (.old .b8 rData iWind) &&
  match Sym.look .b8 0 (oGenesis - heap) o.at_.sym.cells with
  | some v => o.at_.log.any fun x => x.name = sysClock && x.args = [.lit (.ofNat clockAt)] && x.notes[0]? = some (0, clockAt - heap) && (([⟨.le, .new x.given, v, true⟩] : List Fact) ∈ o.at_.sym.facts || v = .new x.given)
  | none => false

def tailWs : List (Nat × V) := [(dataAt, .ptr rData 0), (idAt, .ptr rProg 0), (table, .ptr 1 0), (table + 8, .ptr 2 0)]
/-- The words of the vault that `OPEN` does not write. -/
def unwritten : List Nat := [vDeposits, vDeposited, vInbox, vTaken, vExited, vReclaimed, vEscaped, vNext, vSeq, vResolved, vClaimed]
def tailSays (o : Trail) : Bool :=
  unwritten.all (fun q => Sym.look .b8 2 (aData + q) o.at_.sym.cells = some (was 2 q)) && Sym.look .b1 2 (aData + vFrozen) o.at_.sym.cells = some (.old .b1 2 (aData + vFrozen)) &&
  Sym.look .b8 2 (aData + vSettled) o.at_.sym.cells = some (.old .b8 0 (oGenesis - heap)) && Sym.look .b8 2 (aData + vGap) o.at_.sym.cells = some (.old .b8 rData iGap) &&
  (List.range 4).all (fun j => Sym.look .b8 2 (aData + (vExecution + 8 * j)) o.at_.sym.cells = some (.old .b8 rData (iExecution + 8 * j))) &&
  Sym.look .b8 2 (aData + vWindSlots) o.at_.sym.cells = some (.old .b8 rData iWind)

theorem head_runs : (match sweep (regionsOf [0, 1] id) [] 4000 ⟨⟨begins [0, 1] id, [], openHead⟩, []⟩ with | some outs => outs.all fun o => absurd_ o.at_.sym || headSays o | none => false) = true := by decide +kernel
theorem tail_runs : (match sweep (regionsOf [0, 1] id) [] 4000 ⟨⟨{ words tailWs with facts := [] }, [], openTail⟩, []⟩ with | some outs => outs.all tailSays | none => false) = true := by decide +kernel
theorem vault_create : createRuns 1 2 3 (.lit (.ofNat vaultLen)) = true := by decide +kernel
/-- The payer and the new account are two. -/
theorem open_apart_runs : sweepsOf [0, 1] (fun _ => []) Life.open_ 4000 (fun who _ => who 0 == 0 && who 1 == 1) = true := by decide +kernel

section
variable {S : Runtime} {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}

theorem open_port_full (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) (r : Life.open_.eval S statements (n + 1) 1 g = .ok g') :
    ∃ root now start lease wind window gap rent more, Clock S now ∧ now ≤ start ∧ gap ≤ maxWind ∧
      (∃ j, j < 4 ∧ ∃ x, dw g' (A 1) (vExecution + 8 * j) = some x ∧ x ≠ 0) ∧
      (∃ w, dw g' (A 1) vWindSlots = some w ∧ w ≠ 0) ∧
      Held (fresh_ root start lease wind window gap) rent g' (A 1) ∧ Seat more (fresh_ root start lease wind window gap) [] g' (A 1) := by
  have c4 : c = 4 := by obtain ⟨m, h1, -⟩ := Res.bind_ok r; exact count_is (by decide +kernel) B h1
  have lt : ∀ i ∈ [0, 1], i < c := by rw [c4]; decide
  have q : SameOf [0, 1] A id := by
    obtain ⟨who, -, -, q, says, -⟩ := sweepsOf_ok T Y B (by decide) lt open_apart_runs r
    rw [Bool.and_eq_true] at says
    have w0 : who 0 = 0 := eq_of_beq says.1
    have w1 : who 1 = 1 := eq_of_beq says.2
    have ne := q.apart 0 (by decide) 1 (by decide) w0 w1 (by decide)
    refine ⟨fun i hi => ⟨hi, rfl, rfl⟩, fun i hi j hj _ _ d => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl d
    · exact ne
    · exact ne.symm
    · exact absurd rfl d
  have cu : regionsOf [0, 1] id = [0, rData, rProg, 1, 2] := rfl
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have ad : aData = 88 := rfl
  have gr : growth = 10240 := rfl
  have al : aLen = 80 := rfl
  have vl : vaultLen ≤ 10240 := by decide
  have s0 := B.small (lt 0 (by decide)); have s1 := B.small (lt 1 (by decide))
  have ap := B.walked.walk.apart 0 1 (lt 0 (by decide)) (lt 1 (by decide))
  have ne01 : A 0 ≠ A 1 := q.apart 0 (by decide) 1 (by decide) rfl rfl (by decide)
  simp only [span] at ap
  -- The parts.
  have rs := Runs.list (Runs.one r)
  rw [open_text] at rs
  obtain ⟨u0, r0, rs⟩ := Runs.cut rs
  obtain ⟨n1, d1, m1, e1, r2⟩ := Runs.cons rs
  have rm := Runs.list (Runs.one e1)
  rw [makes_text] at rm
  obtain ⟨m, r1, rc⟩ := Runs.cut rm
  obtain ⟨n2, d2, made⟩ := Runs.called_claim (b := createF) rfl rc
  -- Up to the call.
  have hr := head_runs
  split at hr
  case h_2 => cases hr
  rename_i outs ho
  obtain ⟨o, hm, ε, eb, ex, e0, H, log, -⟩ := sweepOf_ran T Y B lt q ho (Runs.glue r0 r1)
  have hs := List.all_eq_true.mp hr o hm
  rw [not_absurd H, Bool.false_or] at hs
  simp only [headSays, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ws, ln⟩, f1⟩, f2⟩, gl⟩, fex⟩, exl⟩, fwn⟩, wnl⟩, ck⟩ := hs
  have R0 : Roomy 32768 ε.g0 := by rw [e0]; obtain ⟨y, hy⟩ := W.heap; exact roomy_of B.flat (o := 32760) (by decide) hy
  have m0 : 0 ∈ regionsOf [0, 1] id := by rw [cu]; decide
  have b1 : ε.base 1 = A 0 := by rw [eb]; exact base_acct (by decide)
  have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (by decide)
  have bd : ε.base rData = D := by rw [eb]; rfl
  have b0 : ε.base 0 = heap := H.lay.heap
  have e_1 : ε.ext 1 = aData + L 0 + growth := by rw [ex]; rfl
  have e_2 : ε.ext 2 = aData + L 1 + growth := by rw [ex]; rfl
  have word : ∀ x ∈ makesWs, wd m x.1 = some (x.2.val ε) := fun x hx =>
    H.heap_word m0 R0 (Nat.le_refl _) ((by decide : ∀ x ∈ makesWs, heap ≤ x.1) x hx) ((by decide : ∀ x ∈ makesWs, x.1 + 8 ≤ heap + 32768) x hx) (ws x hx)
  have says : ∀ x ∈ makesWs, Says m .b8 x.1 (x.2.val ε) := fun x hx y hy => Option.some.inj (hy.symm.trans (word x hx))
  have p0 : Place ε (regionsOf [0, 1] id) g A D l c 0 := placeIn B e0 eb (lt 0 (by decide)) (by decide) rfl
  have len0 : wd m (A 0 + aLen) = some (.ofNat (L 0)) := (p0.same W B H (by decide) ln).trans (B.walked.walk.len 0 (lt 0 (by decide)))
  have most0 := B.walked.walk.most 0 (lt 0 (by decide))
  simp only [maxLen] at most0
  obtain ⟨C, K, id_⟩ := create_ok T Y H.flat H.lay (p := 1) (t := 2) (k := 3) (len := vaultLen) (by rw [cu]; decide) (by rw [cu]; decide) m0 (by rw [cu]; decide) (by decide) (by decide) (by decide)
    (by rw [b1]; exact s0.1) (by rw [b2]; exact s1.1) vl (says (idAt, .ptr rProg 0) (by simp [makesWs])) (says (cPayer, .ptr 1 0) (by simp [makesWs])) (says (cTarget, .ptr 2 0) (by simp [makesWs]))
    (says (cSeeds, .lit 3) (by simp [makesWs])) (says (cLen, .lit (.ofNat vaultLen)) (by simp [makesWs])) (by rw [b1, len0, Option.getD_some, lit_toNat (by omega), e_1]; omega) (.inl rfl) vault_create made
  have F1 := K.flat
  have Z := C.now
  rw [b2] at Z
  -- What the call leaves of the heap, of the data and of who pays.
  have ranges : (createOuts 1 2 vaultLen).map (·.range ε.base ε.ext) = [(heap + (idAt - heap), 8), (heap + 304, 848), (heap + 1784, 48), (A 0 + aLamports, 8), (A 1 + aOwner, 48 + vaultLen)] := by
    simp only [createOuts, List.map_cons, List.map_nil, Span.range, Span.cell, Cell.range, b0, b1, b2]
  rw [ranges] at K
  have am : aLamports = 72 := rfl
  have ao : aOwner = 40 := rfl
  have keep : ∀ {p : Nat}, p < 2 ^ 63 → Off [(heap + (idAt - heap), 8), (heap + 304, 848), (heap + 1784, 48), (A 0 + aLamports, 8), (A 1 + aOwner, 48 + vaultLen)] p 8 → wd m1 p = wd m p := fun hp o => K.wd H.flat (by omega) o
  have low : ∀ p, p = dataAt ∨ p = table ∨ p = table + 8 ∨ p = oGenesis → wd m1 p = wd m p := fun p hp => keep (by
      have : dataAt < 2 ^ 40 ∧ table + 8 < 2 ^ 40 ∧ oGenesis < 2 ^ 40 := by decide
      omega) fun w hw => by
    have nums : dataAt = 12884901896 ∧ table = 12884901920 ∧ oGenesis = 12884904200 ∧ idAt - heap = 24 := by decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  have len1 : wd m1 (A 0 + aLen) = some (.ofNat (L 0)) := (keep (by omega) fun w hw => by
    have nums : idAt - heap = 24 := by decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega).trans len0
  -- From there to the end.
  have hr := tail_runs
  split at hr
  case h_2 => cases hr
  rename_i outs' ho'
  have tw : ∀ x ∈ tailWs, heap ≤ x.1 ∧ x.2.before 0 = true ∧ Says m1 .b8 x.1 (x.2.val ⟨ε.base, ε.ext, fun _ => 0, m1⟩) := fun x hx => by
    refine ⟨(by decide : ∀ x ∈ tailWs, heap ≤ x.1) x hx, (by decide : ∀ x ∈ tailWs, x.2.before 0 = true) x hx, ?_⟩
    simp only [tailWs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · intro y hy; exact says (dataAt, .ptr rData 0) (by simp [makesWs]) y ((low _ (.inl rfl)).symm.trans hy)
    · exact id_
    · intro y hy; exact says (table, .ptr 1 0) (by simp [makesWs]) y ((low _ (.inr (.inl rfl))).symm.trans hy)
    · intro y hy; exact says (table + 8, .ptr 2 0) (by simp [makesWs]) y ((low _ (.inr (.inr (.inl rfl)))).symm.trans hy)
  have grd : Ground ⟨ε.base, ε.ext, fun _ => 0, m1⟩ (regionsOf [0, 1] id) := by
    refine ⟨fun r hr a b => ?_, fun r hr a b => ?_⟩
    · show aData + ((wd m1 (ε.base r + aLen)).getD 0).toNat ≤ ε.ext r
      rw [cu] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · omega
      · exact absurd b (by decide)
      · exact absurd b (by decide)
      · rw [b1, len1, Option.getD_some, lit_toNat (by omega), e_1]; omega
      · rw [b2, Z.len, Option.getD_some, lit_toNat (by omega), e_2]; omega
    · show input ≤ ε.base r
      rw [cu] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · omega
      · exact absurd b (by decide)
      · exact absurd b (by decide)
      · rw [b1]; exact s0.1
      · rw [b2]; exact s1.1
  obtain ⟨o', hm', ε', eb', -, e0', H'⟩ := sweep_words T Y F1 H.lay grd tw (fs := []) (fun _ h => by cases h) (fun _ h => by cases h) ho' r2
  have ts := List.all_eq_true.mp hr o' hm'
  simp only [tailSays, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ts
  obtain ⟨⟨⟨⟨⟨un, fz⟩, st⟩, gp⟩, exs⟩, wns⟩ := ts
  have b2' : ε'.base 2 = A 1 := by rw [eb', b2]
  have bd' : ε'.base rData = D := by rw [eb', bd]
  have b0' : ε'.base 0 = heap := by rw [eb', b0]
  have m2 : 2 ∈ regionsOf [0, 1] id := by rw [cu]; decide
  -- Every word of the account can be read, then and at the end.
  have there1 : ∀ {p : Nat}, p + 8 ≤ 10328 → ∃ x, wd m1 (A 1 + p) = some x := fun hp => by
    obtain ⟨x, hx⟩ := W.there B (lt 1 (by decide)) (o := _) hp
    obtain ⟨y, hy⟩ := H.frame.there H.flat0 (w := .b8) ⟨x, by rw [e0]; exact hx⟩
    exact K.there H.flat (w := .b8) ⟨y, hy⟩
  have last : ∀ {p : Nat} {v : V}, p + 8 ≤ 10328 → Sym.look .b8 2 p o'.at_.sym.cells = some v → wd g' (A 1 + p) = some (v.val ε') := fun {p v} hp hl => by
    obtain ⟨x, hx⟩ := there1 hp
    have e : ε'.at_ 2 p = .ofNat (A 1 + p) := congrArg (fun a => UInt64.ofNat (a + p)) b2'
    have := H'.field (w := .b8) m2 (by show p + 8 ≤ room 2; exact hp) hl (y := x) (by rw [e0', e]; exact hx)
    rwa [e] at this
  have there : ∀ {p : Nat}, p + 8 ≤ vaultLen → ∃ x, dw g' (A 1) p = some x := fun {p} hp => by
    obtain ⟨x, hx⟩ := there1 (p := aData + p) (by omega)
    exact H'.frame.there H'.flat0 (w := .b8) ⟨x, by rw [e0']; exact hx⟩
  -- What was not written is zero.
  have zero : ∀ {q : Nat}, q ∈ unwritten → dw g' (A 1) q = some 0 := fun {q} hq => by
    have hv : q + 8 ≤ vaultLen := (by decide : ∀ q ∈ unwritten, q + 8 ≤ vaultLen) q hq
    have z : wd m1 (A 1 + (aData + q)) = some 0 := Crossing.word_zero F1 (there1 (by omega)) fun i hi => by
      have := Z.zero (q + i) (by rw [lit_toNat (by omega)]; omega)
      rwa [show A 1 + aData + (q + i) = A 1 + (aData + q) + i by omega] at this
    refine (last (by omega) (un q hq)).trans (congrArg some ?_)
    show (ε'.g0.load .b8 (.ofNat (ε'.base 2 + (aData + q)))).getD 0 = 0
    rw [b2', e0', show m1.load .b8 _ = _ from z]; rfl
  have frozen : g'.load .b1 (.ofNat (A 1 + (aData + vFrozen))) = some 0 := by
    have vf : vFrozen + 8 ≤ vaultLen := by decide
    obtain ⟨x, hx⟩ := there1 (p := aData + vFrozen) (by omega)
    obtain ⟨y, hy⟩ : ∃ y, m1.load .b1 (.ofNat (A 1 + (aData + vFrozen))) = some y := load_below F1 hx (by omega) (w := .b1) (by simp only [size]; omega) (.inl (by omega))
    have z : y = 0 := by
      have b := Z.zero vFrozen (by rw [lit_toNat (by omega)]; omega)
      rw [(load_some F1 hy).2]
      show ((memOf m1).byte (.ofNat (A 1 + (aData + vFrozen)))).toUInt64 = 0
      rw [← Nat.add_assoc, b]; rfl
    subst z
    have e : ε'.at_ 2 (aData + vFrozen) = .ofNat (A 1 + (aData + vFrozen)) := congrArg (fun a => UInt64.ofNat (a + _)) b2'
    have := H'.field (w := .b1) m2 (by decide) fz (y := 0) (by rw [e0', e]; exact hy)
    rw [e] at this
    refine this.trans (congrArg some ?_)
    show (ε'.g0.load .b1 (ε'.at_ 2 _)).getD 0 = 0
    rw [e, e0', hy]; rfl
  -- The first slot, and the one that the runtime told.
  obtain ⟨now, start, clk, le, hst⟩ : ∃ (now : Nat) (start : UInt64), Clock S now ∧ now ≤ start.toNat ∧ dw g' (A 1) vSettled = some start := by
    split at ck
    · rename_i v hv
      obtain ⟨x, hx, k⟩ := List.any_eq_true.1 ck
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k
      obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := k
      obtain ⟨u, w, Hu, call, gave⟩ := log x hx
      rw [k1, k2] at call
      have call : S sysClock [.ofNat clockAt] u = some (0, w) := call
      have Kw := T.tidy sysClock _ [(0, 40)] u 0 w Hu.flat rfl call
      have Ru : Roomy 32768 u := R0.keeps Hu.frame
      obtain ⟨t, ht⟩ := (Ru.keeps Kw).word Kw.flat (p := clockAt) (by decide) (by decide)
      have gv : ε.gave x.given = t := by
        have := gave 0 0 (clockAt - heap) k3
        rw [Nat.add_zero, show ε.at_ 0 (clockAt - heap) = .ofNat clockAt from congrArg UInt64.ofNat (by rw [b0]; decide), show w.load .b8 _ = _ from ht] at this
        exact this
      have gen : wd m1 oGenesis = some (v.val ε) := (low _ (.inr (.inr (.inr rfl)))).trans (H.heap_word m0 R0 (Nat.le_refl _) (by decide) (by decide) hv)
      refine ⟨t.toNat, v.val ε, ⟨u, w, t, call, ht, rfl⟩, ?_, (last (by decide) st).trans (congrArg some ?_)⟩
      · rcases k4 with k4 | k4
        · have := H.fact k4
          simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at this
          rw [← gv]; exact this
        · rw [k4, ← gv]; exact Nat.le_refl _
      · show (ε'.g0.load .b8 (.ofNat (ε'.base 0 + (oGenesis - heap)))).getD 0 = _
        rw [b0', e0', show heap + (oGenesis - heap) = oGenesis by decide, show m1.load .b8 _ = _ from gen]; rfl
    · cases ck
  -- Any data word preserved by `openHead` and copied to the vault keeps its original value.
  have data_same : ∀ {q : Nat}, q < 1000 → Sym.look .b8 rData q o.at_.sym.cells = some (.old .b8 rData q) →
      (V.old .b8 rData q).val ε' = (V.old .b8 rData q).val ε := fun {q} hq hl => by
    have c0 := B.walked.high; have c1 := B.walked.low
    show (ε'.g0.load .b8 (.ofNat (ε'.base rData + q))).getD 0 = (ε.g0.load .b8 (.ofNat (ε.base rData + q))).getD 0
    rw [bd', e0', bd, e0]
    have a : wd m1 (D + q) = wd m (D + q) := keep (by omega) fun w hw => by
      have nums : idAt - heap = 24 := by decide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    rw [show m1.load .b8 (.ofNat (D + q)) = m.load .b8 (.ofNat (D + q)) from a]
    have e : ε.at_ rData q = .ofNat (D + q) := congrArg (fun a => UInt64.ofNat (a + q)) bd
    have mr : rData ∈ regionsOf [0, 1] id := by rw [cu]; decide
    cases z : g.load .b8 (.ofNat (D + q)) with
    | some x =>
      have := H.field (w := .b8) mr (by show q + 8 ≤ room rData; have : room rData = 65536 := rfl; omega) hl (y := x) (by rw [e0, e]; exact z)
      rw [e] at this; rw [this]
      show (ε.g0.load .b8 (ε.at_ rData q)).getD 0 = _
      rw [e0, e, z]
    | none =>
      cases z' : m.load .b8 (.ofNat (D + q)) with
      | none => rfl
      | some x =>
        have := H.reads .b8 rData q _ mr (by show q + 8 ≤ room rData; have : room rData = 65536 := rfl; omega) hl x (by rw [e]; exact z')
        rw [this]
        show (ε.g0.load .b8 (ε.at_ rData q)).getD 0 = _
        rw [e0, e, z]
  -- The slots between two entries.
  obtain ⟨gap, hg, small⟩ : ∃ gap : UInt64, dw g' (A 1) vGap = some gap ∧ gap.toNat ≤ maxWind := by
    have g1 := H.fact f1; have g2 := H.fact f2
    simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at g1 g2
    have mw : ((V.lit (.ofNat maxWind)).val ε).toNat = maxWind := lit_toNat (by decide)
    rw [mw] at g2
    exact ⟨_, last (by decide) gp, Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat (data_same (by decide) gl))) (Nat.le_trans g1 g2)⟩
  -- The execution identity written by `OPEN` has at least one nonzero word.
  have exec_nz : ∃ j, j < 4 ∧ ∃ x, dw g' (A 1) (vExecution + 8 * j) = some x ∧ x ≠ 0 := by
    obtain ⟨f, hf, hholds⟩ := H.facts _ fex
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    have hj : j < 4 := List.mem_range.1 hj
    simp only [Fact.holds, evalJcc64, bne_iff_ne] at hholds
    have hv : aData + (vExecution + 8 * j) + 8 ≤ 10328 := by have : aData = 88 := rfl; have : vExecution = 578 := rfl; omega
    have hi : iExecution + 8 * j < 1000 := by have : iExecution = 263 := rfl; omega
    refine ⟨j, hj, _, last hv (exs j hj), ?_⟩
    rw [data_same hi (exl j hj)]
    exact hholds
  -- The wind window written by `OPEN` is nonzero.
  have wind_nz : ∃ w, dw g' (A 1) vWindSlots = some w ∧ w ≠ 0 := by
    have hholds := H.fact fwn
    simp only [Fact.holds, evalJcc64, bne_iff_ne] at hholds
    refine ⟨_, last (by decide) wns, ?_⟩
    rw [data_same (by decide) wnl]
    exact hholds
  obtain ⟨lease, h1⟩ := there (p := Life.vLease) (by decide)
  obtain ⟨wind, h2⟩ := there (p := vWindSlots) (by decide)
  obtain ⟨window, h3⟩ := there (p := vWindow) (by decide)
  obtain ⟨more, h4⟩ := there (p := vKeys) (by decide)
  obtain ⟨root, h5⟩ : ∃ y : Nat → UInt64, ∀ j, j < 4 → dw g' (A 1) (vState + 8 * j) = some (y j) := by
    have : ∀ j, ∃ x, j < 4 → dw g' (A 1) (vState + 8 * j) = some x := fun j => by
      by_cases h : j < 4
      · have big : vState + 32 ≤ vaultLen := by decide
        obtain ⟨x, hx⟩ := there (p := vState + 8 * j) (by omega)
        exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun a => absurd a h⟩
    exact Classical.axiomOfChoice this
  obtain ⟨lam, h6⟩ : ∃ x, wd g' (A 1 + aLamports) = some x := by
    obtain ⟨x, hx⟩ := there1 (p := aLamports) (by decide)
    exact H'.frame.there H'.flat0 (w := .b8) ⟨x, by rw [e0']; exact hx⟩
  have z0 : (0 : UInt64).toNat = 0 := rfl
  refine ⟨dg4 root, now, start.toNat, lease.toNat, wind.toNat, window.toNat, gap.toNat, lam.toNat, more.toNat, clk, le, small, exec_nz, wind_nz,
    { frozen := frozen
      made := ⟨0, zero (by simp [unwritten]), rfl⟩
      sum := ⟨0, zero (by simp [unwritten]), rfl⟩
      inbox := ⟨0, zero (by simp [unwritten]), rfl⟩
      taken := ⟨0, zero (by simp [unwritten]), rfl⟩
      exited := ⟨0, zero (by simp [unwritten]), rfl⟩
      reclaimed := ⟨0, zero (by simp [unwritten]), rfl⟩
      escaped := ⟨0, zero (by simp [unwritten]), rfl⟩
      settled := ⟨start, hst, rfl⟩
      lease := ⟨lease, h1, rfl⟩
      wind := ⟨wind, h2, rfl⟩
      window := ⟨window, h3, rfl⟩
      gap := ⟨gap, hg, rfl⟩
      next := ⟨0, zero (by simp [unwritten]), fun now => (Nat.max_eq_left (Nat.zero_le now)).symm⟩
      root := ⟨root, h5, rfl⟩
      lamports := ⟨lam, h6, rfl⟩ },
    { seq := ⟨0, zero (by simp [unwritten]), rfl⟩
      resolved := ⟨0, zero (by simp [unwritten]), Nat.le_refl _⟩
      claimed := ⟨⟨0, zero (by simp [unwritten]), rfl⟩⟩
      exits := rfl
      keys := ⟨more, h4, rfl⟩ }⟩

theorem open_port (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) (r : Life.open_.eval S statements (n + 1) 1 g = .ok g') :
    ∃ root now start lease wind window gap rent more, Clock S now ∧ now ≤ start ∧ gap ≤ maxWind ∧ Held (fresh_ root start lease wind window gap) rent g' (A 1) ∧ Seat more (fresh_ root start lease wind window gap) [] g' (A 1) := by
  obtain ⟨root, now, start, lease, wind, window, gap, rent, more, clk, le, small, -, -, held, seat⟩ := open_port_full T Y B W r
  exact ⟨root, now, start, lease, wind, window, gap, rent, more, clk, le, small, held, seat⟩

/-- Every vault opened by `OPEN` names a nonzero step-ledger execution identity and a nonzero wind window:
no stranger can open a committee-only (`vExecution = 0`) or endless (`vWindSlots = 0`) vault on the emitted program. -/
theorem open_has_execution (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) (r : Life.open_.eval S statements (n + 1) 1 g = .ok g') :
    (∃ j, j < 4 ∧ ∃ x, dw g' (A 1) (vExecution + 8 * j) = some x ∧ x ≠ 0) ∧
    (∃ w, dw g' (A 1) vWindSlots = some w ∧ w ≠ 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ex, wn, _, _⟩ := open_port_full T Y B W r
  exact ⟨ex, wn⟩
end
#assert_std_axioms open_port_full open_port open_has_execution
end SolanaLift.Vault
