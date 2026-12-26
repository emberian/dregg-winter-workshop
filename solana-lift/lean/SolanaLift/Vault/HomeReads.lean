-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.HomeRuns

/-!
# What the runs of an account's way home say of the memory

Each part of `HomeRuns`, from a memory in which the words that it begins with are there, to the words that it leaves: `head_ok`, `prep_ok`, `down_ok`, `owner_ok`, and in `Home` those that write records.
-/

namespace SolanaLift.Vault.Crossing
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit PanZk.Zkvm.SolanaSquared.Book Life
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

section
variable {S : Runtime} {g m m' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat} {ε : Env} {U : List Nat}

/-! ## Words -/

theorem says_ok {s : Sym} (H : Holds ε U s m) (h0 : 0 ∈ U) (R : Roomy 32768 ε.g0) {ws : List (Nat × V)} (h : says ws s.cells = true) : ∀ x ∈ ws, wd m x.1 = some (x.2.val ε) := fun x hx => by
  have := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, inRoom] at this
  exact H.heap_word h0 R (Nat.le_refl _) this.1.1 this.1.2 this.2

theorem heapV_val (h : ε.base 0 = heap) {p : Nat} (hp : heap ≤ p) : (heapV p).val ε = (wd ε.g0 p).getD 0 := by
  show (ε.g0.load .b8 (.ofNat (ε.base 0 + (p - heap)))).getD 0 = _
  rw [h, show heap + (p - heap) = p by omega]; rfl

theorem still_ok {s : Sym} (H : Holds ε U s m) (h0 : 0 ∈ U) (R : Roomy 32768 ε.g0) {ps : List Nat} (h : still_ ps s.cells = true) : ∀ p ∈ ps, wd m p = wd ε.g0 p := fun p hp => by
  have k := says_ok H h0 R h (p, heapV p) (List.mem_map.2 ⟨p, hp, rfl⟩)
  have r := List.all_eq_true.mp h (p, heapV p) (List.mem_map.2 ⟨p, hp, rfl⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq, inRoom] at r
  obtain ⟨y, hy⟩ := R.word H.flat0 r.1.1 r.1.2
  rw [k, heapV_val H.lay.heap r.1.1, hy]; rfl

/-- The value of a name that was noted after a piece. -/
theorem gave_is {e : Ev} {mc : GuestMem} (hb : ε.base 0 = heap) (gave : ∀ j r o, e.notes[j]? = some (r, o) → ε.gave (e.given + j) = (mc.load .b8 (ε.at_ r o)).getD 0) {j p : Nat} (hp : heap ≤ p) (hj : e.notes[j]? = some (0, p - heap))
    {y : UInt64} (hy : wd mc p = some y) : ε.gave (e.given + j) = y := by
  rw [gave j 0 _ hj]
  show (mc.load .b8 (.ofNat (ε.base 0 + (p - heap)))).getD 0 = _
  rw [hb, show heap + (p - heap) = p by omega, show mc.load .b8 (.ofNat p) = some y from hy]; rfl

theorem dgAt4_state {p : Nat} {x : Nat → UInt64} (h : ∀ j, j < 4 → wd m (p + 8 * j) = some (x j)) : dgAt4 m (.ofNat p) = dg4 x := by
  rw [dgAt4_of (p := p) (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))]; rfl

/-! ## Parts -/

/-- A part's last state is as it was decided, in the memory that the part ends with. -/
theorem part_ok (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (W : Walked g c A L D l) (Fm : Flat m) {K : List Nat} (lt : ∀ i ∈ K, i < c) (q : SameOf K A who)
    (len : ∀ i ∈ K, aData + ((wd m (A i + aLen)).getD 0).toNat ≤ extOf L (i + 1)) {ws : List (Nat × V)}
    (hp : ∀ x ∈ ws, heap ≤ x.1 ∧ x.2.before 0 = true ∧ wd m x.1 = some (x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩)) {J : List Join} {ss : List Stm} {ok : Trail → Bool}
    (e : partRuns (regionsOf K who) J ws ss ok = true) (r : Runs S statements ss m m') : ∃ o ε, ok o = true ∧ ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = m ∧ Holds ε (regionsOf K who) o.at_.sym m' ∧
      (∀ x ∈ o.at_.log, x.holds S ε (regionsOf K who)) ∧ ∀ e ∈ o.evs, e.holds S ε (regionsOf K who) := by
  have few := W.few
  unfold partRuns at e
  split at e
  case h_2 => cases e
  rename_i outs hs
  have gd : Ground ⟨baseOf A D l, extOf L, fun _ => 0, m⟩ (regionsOf K who) := ⟨fun r hr h1 h2 => by
      rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
      · omega
      · simp [rData] at h2
      · simp [rProg] at h2
      · show aData + ((wd m (baseOf A D l (i + 1) + aLen)).getD 0).toNat ≤ _
        rw [base_acct (by have := lt i hi; omega)]; exact len i hi, fun r hr h1 h2 => by
      rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
      · omega
      · simp [rData] at h2
      · simp [rProg] at h2
      · show input ≤ baseOf A D l (i + 1)
        have := lt i hi; rw [base_acct (by omega)]; have := W.walk.low i this; omega⟩
  have H := fresh (ε := ⟨baseOf A D l, extOf L, fun _ => 0, m⟩) Fm (begins_holds F W lt q).lay (ws := ws.map fun x => (x.1 - heap, x.2)) (fun x hx y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, -, h2⟩ := hp z hz
    have hy : wd m (heap + (z.1 - heap)) = some y := hy
    rw [show heap + (z.1 - heap) = z.1 by omega, h2] at hy; cases hy; rfl)
  have e' : (⟨(ws.map fun x => (x.1 - heap, x.2)).map fun x => .word .b8 0 x.1 x.2, [], 0⟩ : Sym) = words ws := by simp only [words, List.map_map]; rfl
  rw [e'] at H
  have sw : (words ws).scoped = true := by
    simp only [Sym.scoped, words, List.all_map, List.all_nil, Bool.and_true, List.all_eq_true]
    exact fun x hx => (hp x hx).2.1
  obtain ⟨o, ho, ε, G, K, l1, v1⟩ := sweep_sound T Y _ hs (by simp only [Trail.tight, List.all_nil, Bool.and_true]; exact sw) H gd (fun _ h => by cases h) (fun _ h => by cases h) r
  have k := List.all_eq_true.mp e o ho
  rw [not_absurd K, Bool.false_or] at k
  exact ⟨o, ε, k, G.base, G.ext, G.g0, K, l1, v1⟩

/-- Where the accounts are is noted, and nothing but the heap was written. -/
structure Here (who : Nat → Nat) (g m : GuestMem) (A : Nat → Nat) (D l : Nat) : Prop where
  keeps : Keeps [(heap, 32768)] g m
  notes : ∀ x ∈ noteWs who, wd m x.1 = some (x.2.val ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩)
  table : ∀ p ∈ tableAt, wd m p = wd g p
  tag : TagSame g m

theorem note_val {ε' : Env} (h : ε.base = ε'.base) : ∀ x ∈ noteWs who, x.2.val ε = x.2.val ε' := fun x hx => by
  simp only [noteWs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (show UInt64.ofNat (ε.base _ + 0) = .ofNat (ε'.base _ + 0); rw [h])

theorem note_low : ∀ x ∈ noteWs who, heap ≤ x.1 ∧ x.2.before 0 = true := fun x hx => by
  have ps : ∀ p ∈ [xLander, xVault, xRecord, xKey, xShell, dataAt, idAt], heap ≤ p := by decide
  refine ⟨ps _ (List.mem_map_of_mem (f := (·.1)) hx), ?_⟩
  simp only [noteWs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- What a part that writes in the heap alone leaves of that. -/
theorem Here.on {s : Sym} (N : Here who g m A D l) (H : Holds ε U s m') (h0 : 0 ∈ U) (R : Roomy 32768 m) (e0 : ε.g0 = m) (eb : ε.base = baseOf A D l) (h1 : s.cells.all Cell.inHeap = true) (h2 : says (noteWs who) s.cells = true)
    (h3 : still_ tableAt s.cells = true) (t : TagSame m m') : Here who g m' A D l := by
  have R' : Roomy 32768 ε.g0 := by rw [e0]; exact R
  have k := H.only_heap h1
  rw [e0] at k
  exact ⟨N.keeps.trans k, fun x hx => by rw [says_ok H h0 R' h2 x hx, note_val (ε' := ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩) eb x hx], fun p hp => by rw [still_ok H h0 R' h3 p hp, e0]; exact N.table p hp, N.tag.trans t⟩

theorem still_part {a b : List Nat} {cs : List Cell} (h : still_ (a ++ b) cs = true) : still_ a cs = true ∧ still_ b cs = true := by
  unfold still_ says at *; rwa [List.map_append, List.all_append, Bool.and_eq_true] at h

/-- The accounts' headers are as they were, so a part may begin. -/
theorem lens_of (F : Flat g) (W : Walked g c A L D l) (K : Keeps [(heap, 32768)] g m) {Ks : List Nat} (lt : ∀ i ∈ Ks, i < c) : ∀ i ∈ Ks, aData + ((wd m (A i + aLen)).getD 0).toNat ≤ extOf L (i + 1) := fun i hi => by
  have := lt i hi; have lo := W.walk.low i this; have ms := W.walk.most i this; have tp := W.walk.top i this; have := W.high; have := W.few
  simp only [maxLen, span, aData, growth] at *
  have al : aLen = 80 := rfl
  rw [K.wd F (by omega) (heap_far (by omega)), W.walk.len i (by omega), Option.getD_some, lit_toNat (by omega)]
  unfold extOf rData rProg; rw [ite_eq_right (by omega)]; show _ ≤ aData + L i + growth; simp only [aData, growth]; omega

/-- The accounts in the input. -/
theorem acct_in (W : Walked g c A L D l) {i : Nat} (h : i < c) : input ≤ A i ∧ A i + 10328 ≤ D ∧ D + l < 2 ^ 40 := by
  have := W.walk.low i h; have t := W.walk.top i h; have := W.high; have := W.low
  simp only [span, aData, growth] at t; omega

theorem Rooted.back {r : Dg} {o ib : Nat} (F : Flat g) (K : Keeps [(heap, 32768)] g m) (ho : input ≤ o ∧ o < 2 ^ 41) (h : Rooted m r o ib) : Rooted g r o ib := by
  unfold Rooted at *
  obtain ⟨s1, -, s3, -⟩ := open_same (ib := ib) F K (fun h => heap_far h) ho
  rwa [s1, s3] at h
theorem block_back {o i : Nat} (F : Flat g) (K : Keeps [(heap, 32768)] g m) (ho : input ≤ o ∧ o < 2 ^ 41) (hi : i < 6) : blockAt m o i = blockAt g o i := K.dg4At F (by omega) (heap_far (by omega))

/-- **The account at `a` in the state `root`**, by the opening at `o`, with `x` lamports. -/
structure Seen (g : GuestMem) (root : Dg) (o ib a : Nat) (x : UInt64) : Prop where
  low : input ≤ o ∧ o + 1312 < 2 ^ 41
  root : Rooted g root o ib
  key : blockAt g o 0 = dgOf g (.ofNat (a + aKey))
  sol : (blockAt g o 2).a = 1#64
  lams : (blockAt g o 2).b = x.toBitVec

/-- Where the reading is: the state that is open, the entries it took in, where the data goes on, and the lamports so far. -/
structure Mid (m : GuestMem) (root : Dg) (o ib : Nat) (x : UInt64) : Prop where
  root : dgAt4 m (.ofNat zState) = root
  inbox : ∃ y, wd m zInbox = some y ∧ y.toNat = ib
  at_ : wd m xAt = some (.ofNat o)
  lams : wd m zLamports = some x

theorem who_ok (hw : who = id ∨ who = keyToo) : 0 ∈ regionsOf Ks5 who ∧ (who 3 = 3 ∨ who 3 = 0) ∧ who 3 < 5 := by rcases hw with rfl | rfl <;> decide

/-- **The head**: the vault is frozen; the bytes that were told are in the input; the account is `d` instances down, and as many records were given. -/
theorem head_ok (T : Tidy' S) (Y : SystemDoes S) {g0 : GuestMem} (B : Began g0 g c A L D l) (c7 : 7 ≤ c) (R : Roomy 32768 g) (hw : who = id ∨ who = keyToo) (q : SameOf Ks5 A who) (r : Runs S statements headS g m) :
    Here who g m A D l ∧ (∀ x, g.load .b1 (.ofNat (A 1 + (aData + vFrozen))) = some x → x = 1) ∧ ∃ o d, input ≤ o ∧ o < 2 ^ 40 + 2 ^ 34 ∧ wd m xAt = some (.ofNat o) ∧ d ≤ 2 ∧ d + 7 ≤ c ∧ wd m zDepth = some (.ofNat d) := by
  have F := B.flat; have W := B.walked; have few := W.few
  have lt : ∀ i ∈ Ks5, i < c := fun i hi => by have : ∀ i ∈ Ks5, i < 5 := by decide
                                               have := this i hi; omega
  have hd : headRuns who = true := by rcases hw with rfl | rfl; exact head_runs.1; exact head_runs.2
  unfold headRuns at hd
  split at hd
  case h_2 => cases hd
  rename_i outs hs
  obtain ⟨o, ho, ε, eb, -, e0, H, -, ev⟩ := sweepOf_ran T Y B lt q hs r
  have k := List.all_eq_true.mp hd o ho
  rw [not_absurd H, Bool.false_or] at k
  have m0 := (who_ok hw).1
  have hb : ε.base 0 = heap := H.lay.heap
  have R' : Roomy 32768 ε.g0 := by rw [e0]; exact R
  unfold headSays at k
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := k
  split at k6
  case h_2 => cases k6
  rename_i e he
  simp only [Bool.and_eq_true, decide_eq_true_eq, inRoom] at k6
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := k6
  split at a8
  case h_2 => cases a8
  rename_i v hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at a8
  have Km := H.only_heap k1
  rw [e0] at Km
  refine ⟨⟨Km, fun x hx => ?_, fun p hp => by rw [still_ok H m0 R' k3 p hp, e0], tag_run H m0 e0 k4⟩, fun x hx => ?_, ?_⟩
  · rw [says_ok H m0 R' k2 x hx, note_val (ε' := ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩) eb x hx]
  · have f := H.fact k5
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
    have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
    have : (V.old .b1 2 (aData + vFrozen)).val ε = x := by show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [b2, e0, hx]; rfl
    rw [this] at f; exact f
  -- The bytes that were told of.
  obtain ⟨gc, mc, Hc, did, gave⟩ := ev e (by rw [he]; exact List.mem_cons_self)
  rw [a1] at did
  obtain ⟨n1, d1, did⟩ := did
  have x1 := Hc.heap_word m0 R' (Nat.le_refl _) (p := xAt) (by decide) (by decide) a3
  have x2 := Hc.heap_word m0 R' (Nat.le_refl _) (p := xFrom) (by decide) (by decide) a4
  have dd : (V.ptr rData 1).val ε = .ofNat (D + 1) := by show UInt64.ofNat (ε.base _ + 1) = _; rw [eb]; rfl
  rw [dd] at x1
  rw [heapV_val hb (by decide), e0, show table + 48 = table + 8 * 6 from rfl, W.walk.table 6 (by omega)] at x2
  have a6' := acct_in W (i := 6) (by omega)
  have i0 : input = 17179869184 := rfl
  obtain ⟨b, hb', b1, b2⟩ := brought_ok Hc.flat x1 x2 (by omega) (by omega) did
  have gb := gave_is hb gave (j := 0) (p := xBytes) (by decide) (by rw [a2]; rfl) hb'
  have xa := H.heap_word m0 R' (Nat.le_refl _) (p := xAt) (by decide) (by decide) a7
  have va : (V.bin .add (.new e.given) (.lit 1)).val ε = .ofNat (b + 1) := by show ε.gave e.given + 1 = _; rw [show ε.gave e.given = _ from gb]; exact ofNat_add b 1
  rw [va] at xa
  have xd := H.heap_word m0 R' (Nat.le_refl _) (p := zDepth) (by decide) (by decide) hv
  have f1 := H.fact a8.1; have f2 := H.fact a8.2
  simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at f1 f2
  have f1 : (v.val ε).toNat ≤ 2 := f1
  rw [heapV_val hb (by decide), e0, W.count, Option.getD_some, lit_toNat (by omega)] at f2
  have f2 : (v.val ε + 7).toNat ≤ c := f2
  rw [UInt64.toNat_add, show (7 : UInt64).toNat = 7 from rfl] at f2
  exact ⟨b + 1, (v.val ε).toNat, by omega, by omega, xa, f1, by omega, by rw [UInt64.ofNat_toNat]; exact xd⟩

theorem opens_seen {g : GuestMem} {root : Dg} {o ib a : Nat} {x : UInt64} (s : Seen g root o ib a x) {Q : Asked} (hQ : ∀ b ∈ openBlocks g o ib, Q b.1 b.2) :
    Opens turbo Q root (slotOf (dgOf g (.ofNat (a + aKey)))) [dgOf g (.ofNat (a + aKey)), blockAt g o 1, blockAt g o 2, blockAt g o 3, blockAt g o 4, blockAt g o 5] := by
  have := opens_ok (Q := Q) (o := o) (ib := ib) hQ s.root.1 s.root.2
  rw [← s.key]; exact this

/-- What `sees` did, from its memory to ours. -/
theorem seen_ok (F : Flat g) {gc mc : GuestMem} (K : Keeps [(heap, 32768)] g gc) {n d o ib a : Nat} {root : Dg} {x0 : UInt64} (ho : input ≤ o ∧ o + 1312 < 2 ^ 41) (hA : input ≤ a ∧ a + 10328 < 2 ^ 41) (M : Mid gc root o ib x0)
    (hk : wd gc xKey = some (.ofNat a)) (h : sees.eval S statements (n + 1) d gc = .ok mc) : ∃ x, Seen g root o ib a x ∧ wd mc zLamports = some (x0 + x) ∧ x0.toNat + x.toNat < 2 ^ 64 ∧ wd mc xAt = some (.ofNat (openPast g o)) := by
  obtain ⟨x, l, h1, h2, h3, h4, h5, h6, h7, h8⟩ := sees_ok K.flat ho M.at_ M.inbox hk ⟨hA.1, by omega⟩ h
  rw [M.lams] at h1; cases h1
  have oo : input ≤ o ∧ o < 2 ^ 41 := ⟨ho.1, by omega⟩
  rw [M.root] at h2
  rw [block_back F K oo (by decide)] at h3 h4 h5
  have past : openPast gc o = openPast g o := by unfold openPast; rw [(open_same (ib := ib) F K (fun h => heap_far h) oo).2.2.1]
  refine ⟨x, ⟨ho, h2.back F K oo, h3.trans ?_, h4, h5⟩, h6, h7, by rw [← past]; exact h8⟩
  have ck : aKey = 8 := rfl
  exact K.dg (by rw [lit_toNat (by omega)]; exact heap_far (by omega)) (by rw [lit_toNat (by omega)]; omega)

/-- What a part that begins with the notes is run from. -/
theorem Here.begin (N : Here who g m A D l) : ∀ x ∈ noteWs who, heap ≤ x.1 ∧ x.2.before 0 = true ∧ wd m x.1 = some (x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩) := fun x hx =>
  ⟨(note_low x hx).1, (note_low x hx).2, (N.notes x hx).trans (congrArg some (note_val (ε := ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩) (ε' := ⟨baseOf A D l, extOf L, fun _ => 0, m⟩) rfl x hx))⟩

theorem key_note (hw : who = id ∨ who = keyToo) (q : SameOf Ks5 A who) (eb : ε.base = baseOf A D l) : (V.ptr (who 3 + 1) 0).val ε = .ofNat (A 3) := by
  show UInt64.ofNat (ε.base _ + 0) = _
  rw [eb, base_acct (by rcases hw with rfl | rfl <;> decide)]; exact congrArg _ (q.first 3 (by decide)).2.2.symm

/-- **The vault's own state is open, and the account is in it.** -/
theorem prep_ok (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (W : Walked g c A L D l) (c7 : 7 ≤ c) (R : Roomy 32768 g) (hw : who = id ∨ who = keyToo) (q : SameOf Ks5 A who) (N : Here who g m A D l) {o : Nat} (ho : input ≤ o ∧ o + 1312 < 2 ^ 41)
    (ha : wd m xAt = some (.ofNat o)) {xi : UInt64} (hi : dw g (A 1) vInbox = some xi) {xr : Nat → UInt64} (hr : ∀ i, i < 4 → dw g (A 1) (vState + 8 * i) = some (xr i))
    (r : Runs S statements prepS m m') : ∃ x, Seen g (dg4 xr) o xi.toNat (A 3) x ∧ Here who g m' A D l ∧ Mid m' (dg4 xr) (openPast g o) xi.toNat x ∧ wd m' zDepth = wd m zDepth ∧ wd m' (zBelow + 40) = some 0 ∧ wd m' (zBelow + 88) = some 0 := by
  have lt : ∀ i ∈ Ks5, i < c := fun i hi => by have : ∀ i ∈ Ks5, i < 5 := by decide
                                               have := this i hi; omega
  obtain ⟨o', ε, k, eb, -, e0, H, -, ev⟩ := part_ok T Y F W N.keeps.flat lt q (lens_of F W N.keeps lt) N.begin
    (show partRuns (regionsOf Ks5 who) homeJ (noteWs who) prepS (prepSays who) = true by rcases hw with rfl | rfl; exact prep_runs.1; exact prep_runs.2) r
  have m0 := (who_ok hw).1
  have hb : ε.base 0 = heap := H.lay.heap
  have Rm := R.keeps N.keeps
  have R' : Roomy 32768 ε.g0 := by rw [e0]; exact Rm
  unfold prepSays at k
  simp only [Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k6⟩ := k
  split at k6
  case h_2 => cases k6
  rename_i e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k6
  obtain ⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩ := k6
  obtain ⟨gc, mc, Hc, did, gave⟩ := ev e (by rw [he]; exact List.mem_cons_self)
  rw [a1] at did
  obtain ⟨n1, d1, did⟩ := did
  obtain ⟨k3a, k3b⟩ := still_part (a := [zDepth]) k3
  -- The words of the vault.
  have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  have i1 := acct_in W (i := 1) (by omega); have i3 := acct_in W (i := 3) (by omega)
  have i0 : input = 17179869184 := rfl
  have vw : ∀ {o : Nat} {x : UInt64}, o < 10000 → dw g (A 1) o = some x → (was 2 o).val ε = x := fun {o x} h h' => by
    have cd : aData = 88 := rfl
    show (ε.g0.load .b8 (.ofNat (ε.base 2 + (aData + o)))).getD 0 = x
    rw [b2, e0, show m.load .b8 (.ofNat (A 1 + (aData + o))) = _ from N.keeps.wd F (by omega) (heap_far (by omega)), show wd g (A 1 + (aData + o)) = _ from h']; rfl
  have cw := says_ok (s := ⟨e.cells, [], e.given⟩) Hc m0 R' a4
  have cs := still_ok (s := ⟨e.cells, [], e.given⟩) Hc m0 R' a3
  have fw := says_ok H m0 R' a5
  have st : ∀ j, j < 4 → wd gc (zState + 8 * j) = some (xr j) := fun j hj => by
    rw [cw (zState + 8 * j, was 2 (vState + 8 * j)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))]
    exact congrArg some (vw (Nat.lt_of_le_of_lt (Nat.add_le_add_left (show 8 * j ≤ 24 by omega) _) (by decide)) (hr j hj))
  have Kc := Hc.only_heap a0
  rw [e0] at Kc
  have Kg := N.keeps.trans Kc
  -- What it saw.
  have M : Mid gc (dg4 xr) o xi.toNat 0 := ⟨dgAt4_state st, ⟨xi, by
      rw [cw (zInbox, was 2 vInbox) List.mem_cons_self]; exact congrArg some (vw (by decide) hi), rfl⟩, by
      rw [cs xAt List.mem_cons_self, e0]; exact ha, cw (zLamports, .lit 0) (by simp)⟩
  obtain ⟨x, s, w1, -, w2⟩ := seen_ok (a := A 3) F Kg ho (by omega) M (by
    rw [cw (xKey, .ptr (who 3 + 1) 0) (by simp)]; exact congrArg some (key_note hw q eb)) did
  have g0_ := gave_is hb gave (j := 0) (p := xAt) (by decide) (by rw [a2]; rfl) w2
  have g2_ := gave_is hb gave (j := 2) (p := zLamports) (by decide) (by rw [a2]; rfl) w1
  have fin : ∀ x ∈ ([(xAt, .new e.given), (zLamports, .new (e.given + 2)), (zBelow + 40, .lit 0), (zBelow + 88, .lit 0)] : List (Nat × V)), wd m' x.1 = some (x.2.val ε) := fun x hx =>
    fw x (List.mem_append_left _ (List.mem_append_left _ hx))
  have N' : Here who g m' A D l := N.on H m0 Rm e0 eb k1 k2 k3b (tag_run H m0 e0 k4)
  refine ⟨x, s, N', ⟨dgAt4_state fun j hj => ?_, ⟨xi, ?_, rfl⟩, ?_, ?_⟩, ?_, fin (zBelow + 40, .lit 0) (by simp), fin (zBelow + 88, .lit 0) (by simp)⟩
  · have := fw (zState + 8 * j, was 2 (vState + 8 * j)) (List.mem_append_left _ (List.mem_append_right _ (by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide)))
    rw [this]; exact congrArg some (vw (Nat.lt_of_le_of_lt (Nat.add_le_add_left (show 8 * j ≤ 24 by omega) _) (by decide)) (hr j hj))
  · rw [fw (zInbox, was 2 vInbox) (List.mem_append_right _ List.mem_cons_self)]; exact congrArg some (vw (by decide) hi)
  · rw [fin (xAt, .new e.given) (by simp)]; exact congrArg some g0_
  · rw [fin (zLamports, .new (e.given + 2)) (by simp)]; exact congrArg some (g2_.trans (UInt64.zero_add x))
  · rw [still_ok H m0 R' k3a zDepth List.mem_cons_self, e0]

/-- **An instance was gone into**: its record is in the state `root` by the opening at `o`, with `held` lamports held for it, and its own state, where it stands, is `next`. -/
structure Down (g : GuestMem) (root : Dg) (o ib : Nat) (held : UInt64) : Prop where
  low : input ≤ o ∧ o + 1312 < 2 ^ 41
  root : Rooted g root o ib
  tag : (blockAt g o 2).a = 5#64 ∨ (blockAt g o 2).a = 6#64
  held : held.toNat = lamportsOf (openRec g o)

/-- The words of what each instance has on the way, by part. -/
theorem down_ok (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (W : Walked g c A L D l) {i : Nat} (hi : i = 0 ∨ i = 1) (c8 : 8 + i ≤ c) (R : Roomy 32768 g) (hw : who = id ∨ who = keyToo) (q : SameOf Ks5 A who) (N : Here who g m A D l)
    {o ib : Nat} {root : Dg} {x0 : UInt64} (ho : input ≤ o ∧ o + 20000 < 2 ^ 41) (M : Mid m root o ib x0) (r : Runs S statements [down i] m m') :
    ∃ (held : UInt64) (next : Dg) (x y : UInt64) (p : Nat), p = openPast g (o + 96) ∧ Down g root (o + 96) ib held ∧ wd g p = some y ∧ Seen g next (p + 8) y.toNat (A 3) x ∧ x0.toNat + x.toNat < 2 ^ 64 ∧ Here who g m' A D l ∧
      Mid m' next (openPast g (p + 8)) y.toNat (x0 + x) ∧ (i = 0 → (∀ j, j < 4 → ∃ x, wd m' (zBelow + 8 * j) = some x ∧ wd g (o + 96 + 96 + 8 * j) = some x) ∧ Stood g (A 7) (D + l) (blockAt g (o + 96) 4) next) ∧ (i = 1 → next = blockAt g (o + 96) 4) ∧
      wd m' (zBelow + 48 * i + 32) = some held ∧ (∀ j, j ≤ i → ∀ v, wd m (zBelow + 48 * j + 40) = some v → wd m' (zBelow + 48 * j + 40) = some (v + (x0 + x - x0))) ∧
      (∀ p ∈ [zDepth] ++ (if i = 0 then [zBelow + 88] else belowAt_), wd m' p = wd m p) := by
  have lt : ∀ i ∈ Ks5, i < c := fun i hi => by have : ∀ i ∈ Ks5, i < 5 := by decide
                                               have := this i hi; omega
  obtain ⟨o', ε, k, eb, -, e0, H, -, ev⟩ := part_ok T Y F W N.keeps.flat lt q (lens_of F W N.keeps lt) N.begin
    (show partRuns (regionsOf Ks5 who) homeJ (noteWs who) [down i] (downSays who i) = true by
      rcases hw with rfl | rfl <;> rcases hi with rfl | rfl
      · exact down_runs_0.1
      · exact down_runs_1.1
      · exact down_runs_0.2
      · exact down_runs_1.2) r
  have m0 := (who_ok hw).1
  have hb : ε.base 0 = heap := H.lay.heap
  have Rm := R.keeps N.keeps
  have R' : Roomy 32768 ε.g0 := by rw [e0]; exact Rm
  unfold downSays at k
  simp only [Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k6⟩ := k
  split at k6
  case h_2 => cases k6
  rename_i e t f _ _ he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k6
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a0, b0⟩, c0⟩, a1⟩, a2⟩, a3⟩, a4⟩, b1⟩, b2⟩, b3⟩, c1⟩, c2⟩, c3⟩, d1⟩, d2⟩ := k6
  obtain ⟨gf, mf, Hf, didf, gavef⟩ := ev f (by rw [he]; simp)
  obtain ⟨gt, mt, Ht, didt, gavet⟩ := ev t (by rw [he]; simp)
  obtain ⟨gs, ms, Hs, dids, gaves⟩ := ev e (by rw [he]; exact List.mem_cons_self)
  rw [a1] at didf; rw [b1] at didt; rw [c1] at dids
  obtain ⟨n1, u1, didf⟩ := didf; obtain ⟨n2, u2, didt⟩ := didt; obtain ⟨n3, u3, dids⟩ := dids
  have Kf := Hf.only_heap a0; have Kt := Ht.only_heap b0; have Ks := Hs.only_heap c0
  rw [e0] at Kf Kt Ks
  have Kf := N.keeps.trans Kf; have Kt := N.keeps.trans Kt; have Ks := N.keeps.trans Ks
  have wf := says_ok (s := ⟨f.cells, [], f.given⟩) Hf m0 R' a3
  have sf := still_ok (s := ⟨f.cells, [], f.given⟩) Hf m0 R' a4
  have wt := says_ok (s := ⟨t.cells, [], t.given⟩) Ht m0 R' b3
  have ws := says_ok (s := ⟨e.cells, [], e.given⟩) Hs m0 R' c3
  have fin := says_ok H m0 R' d1
  have i0 : input = 17179869184 := rfl
  have i3 := acct_in W (i := 3) (by omega); have i7 := acct_in W (i := 7) (by omega)
  have av : ∀ {p v : Nat}, wd m p = some (.ofNat v) → heap ≤ p → ∀ k, (V.bin .add (heapV p) (.lit (.ofNat k))).val ε = .ofNat (v + k) := fun h hp k => by
    show (heapV _).val ε + _ = _; rw [heapV_val hb hp, e0, h]; exact ofNat_add _ _
  -- The instance.
  have fz : dgAt4 gf (.ofNat zState) = root := by
    rw [← M.root]
    have each : ∀ j, j < 4 → wd gf (zState + 8 * j) = wd m (zState + 8 * j) := fun j hj => by
      rw [← e0]; refine sf _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide
    refine dgAt4_same fun j hj => ?_
    have z0 : zState = 12884904592 := rfl
    have h0 : heap = 12884901888 := rfl
    obtain ⟨y, hy⟩ := Rm.word N.keeps.flat (p := zState + 8 * j) (by omega) (by omega)
    exact ⟨y, (each j hj).trans hy, hy⟩
  obtain ⟨yi, yi1, yi2⟩ := M.inbox
  obtain ⟨rt, tg, xa, ⟨held, h1, h2⟩, pl0, st0, st1, Kfm⟩ := inst_ok T.tidy hi (o := o + 96) (ib := ib) (a := A 7) (pr := D + l) Hf.flat (by omega)
    (by rw [wf (xAt, .bin .add (heapV xAt) (.lit 96)) (by simp)]; exact congrArg some (av M.at_ (by decide) 96)) ⟨yi, by rw [sf zInbox (by simp), e0]; exact yi1, yi2⟩
    (fun _ => by rw [sf (table + 56) (by simp), e0, N.table (table + 56) (by simp [tableAt])]; exact W.walk.table 7 (by omega))
    (by rw [wf (idAt, .ptr rProg 0) (by simp)]; show some (UInt64.ofNat (ε.base rProg + 0)) = _; rw [eb]; rfl) (by omega) (by omega) didf
  rw [fz] at rt
  have oo : input ≤ o + 96 ∧ o + 96 < 2 ^ 41 := by omega
  obtain ⟨p, ep⟩ : ∃ p, p = openPast g (o + 96) := ⟨_, rfl⟩
  have pe : openPast gf (o + 96) = p := by rw [ep]; unfold openPast; rw [(open_same (ib := ib) F Kf (fun h => heap_far h) oo).2.2.1]
  have pb : input ≤ p ∧ p + 10000 < 2 ^ 41 := by have := openCount_le g (o + 96); unfold openPast at ep; omega
  rw [pe] at xa
  have ne : heap ≤ zBelow + 48 * i ∧ zBelow + 48 * i + 40 ≤ heap + 32768 := by rcases hi with rfl | rfl <;> decide
  have f0 := gave_is hb gavef (j := 0) (p := xAt) (by decide) (by rw [a2]; rfl) xa
  have f3 := gave_is hb gavef (j := 3) (p := zBelow + 48 * i + 32) (by omega) (by rw [a2]; rfl) h1
  have Rmf : Roomy 32768 mf := (Rm.keeps (e0 ▸ Hf.only_heap a0)).keeps Kfm
  have fzj : ∀ j, j < 4 → wd mf (zState + 8 * j) = some (ε.gave (f.given + (4 + j))) := fun j hj => by
    have z0 : zState = 12884904592 := rfl
    have h0 : heap = 12884901888 := rfl
    obtain ⟨y, hy⟩ := Rmf.word Kfm.flat (p := zState + 8 * j) (by omega) (by omega)
    rw [hy, gave_is hb gavef (j := 4 + j) (p := zState + 8 * j) (by omega) (by
      rw [a2]; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl) hy]
  have nx := dgAt4_state (p := zState) fzj
  -- How many entries it took in.
  obtain ⟨y, y1, y2, y3⟩ := took_ok (o := p) Ht.flat (by omega) (by rw [wt (xAt, .new f.given) (by simp)]; exact congrArg some f0) didt
  rw [Kt.wd F (by omega) (heap_far (by omega))] at y1
  have t0 := gave_is hb gavet (j := 0) (p := xAt) (by decide) (by rw [b2]; rfl) y3
  have t2 := gave_is hb gavet (j := 2) (p := zInbox) (by decide) (by rw [b2]; rfl) y2
  -- The account there.
  have wsl : ∀ x ∈ ([(xAt, .new t.given), (zInbox, .new (t.given + 2)), (xKey, .ptr (who 3 + 1) 0), (zLamports, heapV zLamports)] : List (Nat × V)), wd gs x.1 = some (x.2.val ε) := fun x hx => ws x (List.mem_append_left _ hx)
  obtain ⟨x, s, w1, w3, w2⟩ := seen_ok (a := A 3) (o := p + 8) (ib := y.toNat) (root := dgAt4 mf (.ofNat zState)) (x0 := x0) F Ks (by omega) (by omega)
    ⟨by rw [nx]; exact dgAt4_state fun j hj => ws (zState + 8 * j, .new (f.given + (4 + j))) (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)),
      ⟨y, (wsl (zInbox, .new (t.given + 2)) (by simp)).trans (congrArg some t2), rfl⟩, (wsl (xAt, .new t.given) (by simp)).trans (congrArg some t0), by
        rw [wsl (zLamports, heapV zLamports) (by simp), heapV_val hb (by decide), e0, M.lams]; rfl⟩
    (by rw [wsl (xKey, .ptr (who 3 + 1) 0) (by simp)]; exact congrArg some (key_note hw q eb)) dids
  have g0_ := gave_is hb gaves (j := 0) (p := xAt) (by decide) (by rw [c2]; rfl) w2
  have g2_ := gave_is hb gaves (j := 2) (p := zLamports) (by decide) (by rw [c2]; rfl) w1
  have fl : ∀ x ∈ ([(xAt, .new e.given), (zLamports, .new (e.given + 2)), (zInbox, .new (t.given + 2)), (zBelow + 48 * i, .new (f.given + 2)), (zBelow + 48 * i + 32, .new (f.given + 3)), (zBelow + 48 * i + 8, .new (f.given + 8)), (zBelow + 48 * i + 16, .new (f.given + 9)),
      (zBelow + 48 * i + 24, .new (f.given + 10))] : List (Nat × V)), wd m' x.1 = some (x.2.val ε) :=
    fun x hx => fin x (List.mem_append_left _ (List.mem_append_left _ hx))
  obtain ⟨k3a, k3b⟩ := still_part (a := [zDepth]) (b := tableAt) k3
  refine ⟨held, dgAt4 mf (.ofNat zState), x, y, p, ep, ⟨by omega, rt.back F Kf oo, by rw [← block_back F Kf oo (by decide)]; exact tg, by rw [h2, (open_same (ib := ib) F Kf (fun h => heap_far h) oo).2.1]⟩, y1, s, w3,
    N.on H m0 Rm e0 eb k1 k2 k3b (tag_run H m0 e0 k4), ⟨?_, ⟨y, (fl (zInbox, .new (t.given + 2)) (by simp)).trans (congrArg some t2), rfl⟩, (fl (xAt, .new e.given) (by simp)).trans (congrArg some g0_),
      (fl (zLamports, .new (e.given + 2)) (by simp)).trans (congrArg some g2_)⟩, fun e_ => ?_, fun e_ => ?_, (fl (zBelow + 48 * i + 32, .new (f.given + 3)) (by simp)).trans (congrArg some f3), fun j hj v hv => ?_, fun p hp => ?_⟩
  · rw [nx]; exact dgAt4_state fun j hj => fin (zState + 8 * j, .new (f.given + (4 + j))) (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
  · subst e_
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain ⟨x, p1, p2⟩ := pl0 rfl j hj
      refine ⟨x, ?_, by rw [← Kf.wd F (by omega) (heap_far (by omega))]; exact p2⟩
      have h0 : heap ≤ zBelow := by decide
      have rest : ∀ k, k < 3 → f.notes[8 + k]? = some (0, zBelow + 48 * 0 + 8 * (k + 1) - heap) := fun k hk => by
        rw [a2]; rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> rfl
      have nd : ∀ y ∈ ([(zBelow + 48 * 0 + 8, .new (f.given + 8)), (zBelow + 48 * 0 + 16, .new (f.given + 9)), (zBelow + 48 * 0 + 24, .new (f.given + 10))] : List (Nat × V)), wd m' y.1 = some (y.2.val ε) := fun y hy =>
        fin y (List.mem_append_left _ (List.mem_append_left _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; rcases hy with rfl | rfl | rfl <;> simp)))
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · exact (fl (zBelow + 48 * 0, .new (f.given + 2)) (by simp)).trans (congrArg some (gave_is hb gavef (j := 2) (p := zBelow) (by decide) (by rw [a2]; rfl) p1))
      · exact (nd (zBelow + 48 * 0 + 8, .new (f.given + 8)) (by simp)).trans (congrArg some (gave_is hb gavef (j := 8) (p := zBelow + 8 * 1) (by omega) (rest 0 (by decide)) p1))
      · exact (nd (zBelow + 48 * 0 + 16, .new (f.given + 9)) (by simp)).trans (congrArg some (gave_is hb gavef (j := 9) (p := zBelow + 8 * 2) (by omega) (rest 1 (by decide)) p1))
      · exact (nd (zBelow + 48 * 0 + 24, .new (f.given + 10)) (by simp)).trans (congrArg some (gave_is hb gavef (j := 10) (p := zBelow + 8 * 3) (by omega) (rest 2 (by decide)) p1))
    have := (st0 rfl).back F Kf (by omega) (by omega)
    rwa [block_back F Kf oo (by decide)] at this
  · rw [st1 e_, block_back F Kf oo (by decide)]
  · have := fin (zBelow + 48 * j + 40, .bin .add (heapV (zBelow + 48 * j + 40)) (.bin .sub (.new (e.given + 2)) (heapV zLamports))) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩)))
    rw [this]
    show some ((heapV _).val ε + (ε.gave (e.given + 2) - (heapV zLamports).val ε)) = _
    have hz : heap ≤ zBelow + 48 * j + 40 := Nat.le_trans (show heap ≤ zBelow by decide) (by omega)
    rw [heapV_val hb hz, heapV_val hb (by decide), e0, hv, M.lams, g2_]; rfl
  · rw [← e0]
    rcases List.mem_append.1 hp with hp | hp
    · exact still_ok H m0 R' k3a p hp
    · refine still_ok H m0 R' (ps := if i = 0 then [zBelow + 88] else belowAt_) ?_ p hp
      split at d2 <;> rename_i h <;> simp only [h, ite_true, ite_false] <;> exact d2

/-- Whose the account is and its bytes: nothing of it is needed here. -/
theorem owner_ok (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (W : Walked g c A L D l) (c7 : 7 ≤ c) (R : Roomy 32768 g) (hw : who = id ∨ who = keyToo) (q : SameOf Ks5 A who) (N : Here who g m A D l)
    (r : Runs S statements ownerS m m') : Here who g m' A D l ∧ ∀ p ∈ counted_, wd m' p = wd m p := by
  have lt : ∀ i ∈ Ks5, i < c := fun i hi => by have : ∀ i ∈ Ks5, i < 5 := by decide
                                               have := this i hi; omega
  obtain ⟨o', ε, k, eb, -, e0, H, -, -⟩ := part_ok T Y F W N.keeps.flat lt q (lens_of F W N.keeps lt) N.begin
    (show partRuns (regionsOf Ks5 who) homeJ (noteWs who) ownerS (ownerSays who) = true by rcases hw with rfl | rfl; exact owner_runs.1; exact owner_runs.2) r
  have m0 := (who_ok hw).1
  have Rm := R.keeps N.keeps
  unfold ownerSays at k
  simp only [Bool.and_eq_true] at k
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := k
  obtain ⟨k3a, k3b⟩ := still_part k3
  exact ⟨N.on H m0 Rm e0 eb k1 k2 k3b (tag_run H m0 e0 k4), fun p hp => by rw [← e0]; exact still_ok H m0 (by rw [e0]; exact Rm) k3a p hp⟩
end
end SolanaLift.Vault.Crossing
