-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Leaves
import SolanaLift.Vault.Bystanders

/-!
# The turns of the queue write their records, and of the vault what the port does not have

`RESOLVE` takes as many records as it is given, and rewrites each: it is no longer sealed, and has its link. Its loop is gone through round by round (`entry_turned`), each a run on symbols in which the record is
a region of its own; it has the tag of an entry, which the vault has not. So the vault's account is the port that it was (`resolve_leaves`).
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Life SealedQueue

set_option autoImplicit false

section
variable {S : Runtime} {g0 g g' m m' : GuestMem} {c D l : Nat} {A L : Nat → Nat}

/-- A run from any memory of which some words are known, and some facts, with regions wherever they are. -/
theorem sweep_words (T : Tidy' S) (Y : SystemDoes S) (F : Flat m) {base ext : Nat → Nat} {U : List Nat} (Ly : Lay base ext U) (gd : Ground ⟨base, ext, fun _ => 0, m⟩ U) {ws : List (Nat × V)}
    (hp : ∀ x ∈ ws, heap ≤ x.1 ∧ x.2.before 0 = true ∧ Says m .b8 x.1 (x.2.val ⟨base, ext, fun _ => 0, m⟩)) {fs : List (List Fact)} (hf : ∀ c ∈ fs, ∃ f ∈ c, f.holds ⟨base, ext, fun _ => 0, m⟩)
    (sf : ∀ c ∈ fs, ∀ f ∈ c, f.a.before 0 = true ∧ f.b.before 0 = true) {J : List Join} {n : Nat} {ss : List Stm} {outs : List Trail} (e : sweep U J n ⟨⟨{ words ws with facts := fs }, [], ss⟩, []⟩ = some outs)
    (r : Runs S statements ss m m') : ∃ o ∈ outs, ∃ ε, ε.base = base ∧ ε.ext = ext ∧ ε.g0 = m ∧ Holds ε U o.at_.sym m' := by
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
  obtain ⟨o, ho, ε, G, K, -, -⟩ := sweep_sound T Y n e (by simp only [Trail.tight, List.all_nil, Bool.and_true]; exact s2) H2 gd (fun _ h => by cases h) (fun _ h => by cases h) r
  exact ⟨o, ho, ε, G.base, G.ext, G.g0, K⟩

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
/-- Or a record's data. -/
def Cell.ofRecord : Cell → Bool
  | .word w r o _ => r == 2 && decide (aData ≤ o ∧ o + size w ≤ aData + depositLen)
  | .gone r o n => r == 2 && decide (aData ≤ o ∧ o + n ≤ aData + depositLen)
  | .tail .. => false

def vaultTag : List (List Fact) := [[⟨.eq, .old .b8 1 (aData + 0), .lit (Kit.word "SSQVAULT"), true⟩]]
def vaultWord (o : Trail) : Bool := Sym.look .b8 0 (wVault - heap) o.at_.sym.cells = some (.ptr 1 0)

/-- The signatures' loops, and the one digest of all outcomes. -/
def resolveJ : List Join := vouched.loops.map (fun s => { stm := s, outs := [heapAt wI 48] })

/-- What a hash of a message, or a sealed entry that is opened, leaves is not followed: nor is which outcome an entry had. -/
def turnJ : List Join := (Stm.all turnRest).branches.map fun s =>
  { stm := s, outs := [heapAt slices 192, heapAt lanes 520, heapAt names 32, heapAt rAt 16, heapAt rOut 176, ⟨2, aData, some depositLen⟩] }

def progWord (o : Trail) : Bool := Sym.look .b8 0 (idAt - heap) o.at_.sym.cells = some (.ptr rProg 0)
def preSays (o : Trail) : Bool := progWord o && Sym.look .b8 0 (table - heap) o.at_.sym.cells = some (.ptr 1 0) && o.at_.sym.cells.all (·.free [8, 24, 32]) && vaultWord o && Sym.look .b8 0 (rI - heap) o.at_.sym.cells = some (.lit 2) && vaultTag.all (· ∈ o.at_.sym.facts)
theorem pre_runs : (match sweep [0, rData, rProg, 1] resolveJ 4000 ⟨⟨begins [0] id, [], resolvePre⟩, []⟩ with | some outs => outs.all preSays | none => false) = true := by decide +kernel

/-- One round, the record at region 2. -/
def turnWs (r : Nat) : List (Nat × V) := [(idAt, .ptr rProg 0), (wVault, .ptr 1 0), (rRecord, .ptr r 0)]
theorem turn_runs : (match sweep [0, rProg, 1, 2] turnJ 4000 ⟨⟨{ words (turnWs 2) with facts := vaultTag }, [], turnRest⟩, []⟩ with
    | some outs => outs.all fun o => (o.at_.sym.cells.all fun c => c.free [24] || c.ofRecord) && vaultWord o && progWord o | none => false) = true := by decide +kernel
/-- It is not the vault. -/
theorem turn_not : (match sweep [0, rProg, 1] turnJ 4000 ⟨⟨{ words (turnWs 1) with facts := vaultTag }, [], turnRest⟩, []⟩ with | some [] => true | _ => false) = true := by decide +kernel
theorem post_leaves : (match sweep [0, 1] [] 4000 ⟨⟨{ words [(wVault, .ptr 1 0)] with facts := [] }, [], resolvePost⟩, []⟩ with | some outs => outs.all fun o => untouches o.at_ 1 | none => false) = true := by decide +kernel

/-! ## The loop -/

/-- Where a record may be: at an account that is not the vault. -/
def recordsW (A : Nat → Nat) (c : Nat) : List (Nat × Nat) := (List.range c).filterMap fun j => if A j = A 0 then none else some (A j + aData, depositLen)

/-- What was written while the queue took its turns: the heap but for the accounts' table, and records. -/
def turnsW (A : Nat → Nat) (c : Nat) : List (Nat × Nat) := [(heap + 24, 8)] ++ heapW ++ recordsW A c

/-- The handler is between two rounds. -/
structure Turning (g m : GuestMem) (c : Nat) (A : Nat → Nat) (D l : Nat) : Prop where
  keeps : Keeps ([(heap + 8, 8), (heap + 32, 8)] ++ turnsW A c) g m
  prog : Says m .b8 idAt (.ofNat (D + l))
  first : Says m .b8 table (.ofNat (A 0))
  vault : Says m .b8 wVault (.ofNat (A 0))
  tag : (m.load .b8 (.ofNat (A 0 + (aData + 0)))).getD 0 = Kit.word "SSQVAULT"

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

theorem turns_off (w : Walked g c A L D l) (c0 : 0 < c) {p n : Nat} (h : heap ≤ p ∧ p + n ≤ heap + 24 ∨ heap + 32 ≤ p ∧ p + n ≤ heap + 288 ∨ heap + 1176 ≤ p ∧ p + n ≤ heap + 1184 ∨ (∃ i, i < c ∧ A i ≤ p ∧ p + n ≤ A i + aData) ∨
    A 0 ≤ p ∧ p + n ≤ A 0 + 10328) : Off (turnsW A c) p n := fun x hx => by
  have few := w.few; have lo := w.walk.low
  have i0 : input = 17179869184 := rfl
  have ch : heap = 12884901888 := rfl
  have ad : aData = 88 := rfl
  have dl : depositLen = 226 := rfl
  have low0 := lo 0 c0
  have inp : (∃ i, i < c ∧ A i ≤ p ∧ p + n ≤ A i + aData) ∨ A 0 ≤ p ∧ p + n ≤ A 0 + 10328 → input ≤ p := fun h => by
    rcases h with ⟨i, hi, h, -⟩ | h
    · have := lo i hi; omega
    · omega
  simp only [turnsW, heapW, recordsW, List.cons_append, List.nil_append, List.mem_cons, List.mem_filterMap, List.mem_range] at hx
  rcases hx with rfl | rfl | rfl | ⟨j, hj, hx⟩
  · rcases h with h | h | h | h
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · have := inp h; simp only; omega
  · rcases h with h | h | h | h
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · have := inp h; simp only; omega
  · rcases h with h | h | h | h
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · have := inp h; simp only; omega
  · split at hx
    · cases hx
    · rename_i ne
      cases hx
      have lj := lo j hj
      simp only
      rcases h with h | h | h | ⟨i, hi, h1, h2⟩ | h
      · omega
      · omega
      · omega
      · by_cases e : A i = A j
        · rw [e] at h1 h2; omega
        · rcases w.walk.apart i j hi hj with ⟨q, -⟩ | q
          · exact absurd q e
          · simp only [span, growth] at q; omega
      · rcases w.walk.apart 0 j c0 hj with ⟨q, -⟩ | q
        · exact absurd q.symm ne
        · simp only [span, growth] at q; omega

set_option maxRecDepth 8000 in
theorem entry_turned (T : Tidy' S) (Y : SystemDoes S) (w : Walked g c A L D l) (F : Flat g) (I : Turning g m c A D l) {k : Nat} (hk : k < c) (hi : Says m .b8 rI (.ofNat k)) {n d : Nat}
    (r : turn.eval S statements (n + 1) d m = .ok m') : Turning g m' c A D l := by
  have few := w.few; have high := w.high; have low := w.low
  have c0 : 0 < c := by omega
  have ci : input = 17179869184 := rfl
  have ch : heap = 12884901888 := rfl
  have ct : table = 12884901920 := rfl
  have cr : rRecord = 12884904408 := rfl
  have cv : wVault = 12884904192 := rfl
  have cp : idAt = 12884901912 := rfl
  have ad : aData = 88 := rfl
  have al : aLen = 80 := rfl
  have rp : rProg = 34 := rfl
  have acc : ∀ i, i < c → input ≤ A i ∧ A i + 10328 + L i ≤ D ∧ L i ≤ 2 ^ 24 := fun i hi => by
    have h1 := w.walk.low i hi; have h2 := w.walk.top i hi; have h3 : L i ≤ 2 ^ 24 := w.walk.most i hi; simp only [span, growth] at h2; omega
  have a0 := acc 0 c0; have ak := acc k hk
  have r := (Runs.one r).list
  rw [turn_text] at r
  obtain ⟨n1, d1, m1, e1, r⟩ := r.cons
  obtain ⟨v, hv, hr, K1⟩ := put_word (by omega) I.keeps.flat e1
  -- Which account.
  have hv : v = .ofNat (A k) := by
    simp only [w8, E.val, at_val, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨y, h, hv⟩ := hv
    obtain ⟨x, hx, h⟩ := h
    cases hx
    obtain ⟨x, ⟨z, hz, z', e3, rfl⟩, rfl⟩ := h
    cases e3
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
        · exact turns_off w c0 (.inr (.inl ⟨by omega, by omega⟩)) x hx)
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
  have K01 : Keeps ([(heap + 8, 8), (heap + 32, 8)] ++ turnsW A c) g m1 := I.keeps.trans (K1.widen fun z hz => by
    cases List.mem_singleton.1 hz; exact ⟨(heap + 1184, 31584), List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))), r1, r2⟩)
  have lens : ∀ i, i < c → aData + ((wd m1 (A i + aLen)).getD 0).toNat ≤ extOf L (i + 1) := fun i hi => by
    have ai := acc i hi
    rw [K01.wd F (by omega) (fun x hx => by
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · simp only; omega
      · simp only; omega
      · exact turns_off w c0 (.inr (.inr (.inr (.inl ⟨i, hi, by omega, by omega⟩)))) x hx), w.walk.len i hi, Option.getD_some, lit_toNat (by omega)]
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
      obtain ⟨o, ho, ε, eb, ex, e0, K⟩ := sweep_words T Y F1 (pick_lay w hk same) ⟨fun r hr h1 h2 => by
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
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, vaultWord, progWord, decide_eq_true_eq] at ok
      obtain ⟨⟨cells, vw⟩, pw⟩ := ok
      have b0 : ε.base 0 = heap := K.lay.heap
      have b2 : ε.base 2 = A k := by rw [eb]; rfl
      have K2 : Keeps (turnsW A c) m1 m' := by
        have fr := K.frame
        rw [e0] at fr
        refine fr.widen fun x hx => ?_
        obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hx
        rcases cells cl hc with h | h
        · rcases free_range b0 (ε := ε) h with ⟨y, hy, q⟩ | ⟨o', ho', q⟩
          · exact ⟨y, by simp only [turnsW]; exact List.mem_append_left _ (List.mem_append_right _ hy), q⟩
          · cases List.mem_singleton.1 ho'; rw [q]; exact ⟨(heap + 24, 8), by simp [turnsW], Nat.le_refl _, Nat.le_refl _⟩
        · refine ⟨(A k + aData, depositLen), List.mem_append_right _ (List.mem_filterMap.2 ⟨k, List.mem_range.2 hk, by simp [same]⟩), ?_⟩
          cases cl with
          | word => simp only [Cell.ofRecord, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; obtain ⟨rfl, h⟩ := h; simp only [Cell.range, b2]; omega
          | gone => simp only [Cell.ofRecord, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; obtain ⟨rfl, h⟩ := h; simp only [Cell.range, b2]; omega
          | tail => cases h
      have m0 : 0 ∈ [0, rProg, 1, 2] := List.mem_cons_self
      refine ⟨K01.trans (K2.mono fun x hx => List.mem_append_right _ hx), fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
      · have := K.says (a := idAt) m0 (by decide) pw (by rw [b0]; rfl) y hy
        rw [this]; show UInt64.ofNat (ε.base rProg + 0) = _; rw [eb]; rfl
      · refine one (q := table) (.inl (by omega)) (by omega) I.first y ?_
        rw [← hy]; exact (K2.wd F1 (by omega) (turns_off w c0 (.inr (.inl ⟨by omega, by omega⟩)))).symm
      · have := K.says (a := wVault) m0 (by decide) vw (by rw [b0]; rfl) y hy
        rw [this]; show UInt64.ofNat (ε.base 1 + 0) = _; rw [eb]; rfl
      · rw [show m'.load .b8 (.ofNat (A 0 + (aData + 0))) = m1.load .b8 (.ofNat (A 0 + (aData + 0))) from K2.wd F1 (by omega) (turns_off w c0 (.inr (.inr (.inr (.inr ⟨by omega, by omega⟩)))))]
        exact tag1
    · cases tn

set_option maxRecDepth 8000 in
/-- **The queue's turns leave the vault's port**, however many entries take theirs. -/
theorem resolve_leaves (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) {n d : Nat} (r : resolve.eval S statements (n + 1) d g = .ok g') {P : Port} {rent : Nat} (hV : Held P rent g (A 0)) :
    Held P rent g' (A 0) ∧ TagSame g g' := by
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
  -- Up to the loop.
  have before : Turning g m1 c A D l ∧ Says m1 .b8 rI (.ofNat 2) := by
    have pr := pre_runs
    split at pr
    · rename_i outs hs
      obtain ⟨o, ho, ε, eb, -, e0, K, -, -⟩ := sweepOf_ran T Y B (K := [0]) (who := id) (fun i hi => by cases List.mem_singleton.1 hi; exact c0)
        ⟨fun i hi => ⟨hi, rfl, rfl⟩, fun i hi j hj _ _ ne => absurd ((List.mem_singleton.1 hi).trans (List.mem_singleton.1 hj).symm) ne⟩ hs r1
      have ok := List.all_eq_true.mp pr o ho
      simp only [preSays, Bool.and_eq_true, List.all_eq_true, vaultWord, progWord, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨pw, tw⟩, cells⟩, vw⟩, iw⟩, tg⟩ := ok
      have b0 : ε.base 0 = heap := K.lay.heap
      have b1 : ε.base 1 = A 0 := by rw [eb]; exact base_acct (i := 0) (by decide)
      have m0 : 0 ∈ regionsOf [0] id := List.mem_cons_self
      have say : ∀ {p : Nat} {v : V}, heap ≤ p → p + 8 ≤ heap + 32768 → Sym.look .b8 0 (p - heap) o.at_.sym.cells = some v → Says m1 .b8 p (v.val ε) := fun h h' hl => K.says m0 (by simp only [room, ite_true, size]; omega) hl (by rw [b0]; omega)
      have K1 : Keeps ([(heap + 8, 8), (heap + 32, 8)] ++ turnsW A c) g m1 := by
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
      refine ⟨⟨K1, ?_, ?_, ?_, ?_⟩, say (by decide) (by decide) iw⟩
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
          · exact turns_off w c0 (.inr (.inr (.inr (.inr ⟨by omega, by omega⟩)))) x hx]
        exact f
    · cases pr
  -- Its rounds.
  obtain ⟨I, -⟩ := loop_ran (I := fun m => Turning g m c A D l ∧ ∃ k, k < c ∧ Says m .b8 rI (.ofNat k)) (E := fun m => Turning g m c A D l) (fun n d m m' ⟨I, k, hk, hi⟩ e => entry_turned T Y w F I hk hi e)
    (fun m I t => by
      obtain ⟨x, y, h1, h2, lt⟩ := lt_held t
      rw [at_val] at h1 h2
      have : wd m countAt = wd g countAt := I.keeps.wd F (by omega) fun x hx => by
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · simp only; omega
        · simp only; omega
        · exact turns_off w c0 (.inl ⟨by omega, by omega⟩) x hx
      rw [this, w.count] at h2; cases h2
      rw [lit_toNat (n := c) (by omega)] at lt
      exact ⟨I, x.toNat, lt, fun y hy => by have : wd m rI = some y := hy; rw [h1] at this; cases this; exact UInt64.ofNat_toNat.symm⟩) _ _ ⟨before.1, 2, by omega, before.2⟩ r2
  have off0 : ∀ x ∈ [(heap + 8, 8), (heap + 32, 8)] ++ turnsW A c, A 0 + 10328 ≤ x.1 ∨ x.1 + x.2 ≤ A 0 := fun x hx => by
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · simp only; omega
    · simp only; omega
    · exact turns_off w c0 (.inr (.inr (.inr (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)))) x hx
  have hV2 := hV.kept I.keeps F (by omega) off0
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
    obtain ⟨held, kept⟩ := untouched K eb e0 (i := 0) (by decide) List.mem_cons_self (by decide) (List.all_eq_true.mp pl o ho) hV2
    refine ⟨held, fun t ht => kept t ?_⟩
    have same : wd m2 tagAt = wd g tagAt := I.keeps.wd F (by omega) fun x hx => by
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · simp only; omega
      · simp only; omega
      · have e1 : tagAt = heap + 1176 := rfl
        have e2 : heap + 1176 ≤ tagAt ∧ tagAt + 8 ≤ heap + 1184 := by omega
        have e3 : Off (turnsW A c) tagAt 8 := turns_off w c0 (.inr (.inr (.inl e2)))
        exact e3 x hx
    exact same.trans ht
  · cases pl
end

#assert_std_axioms resolve_leaves
end SolanaLift.Vault
