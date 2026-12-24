-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.HomeRecords

/-!
# An account comes home as the model says

`home_acts`: an escape of an account that crossed, when it goes through, is the model's `Moves.home`: the account lies where the openings say (`Lies`), in the vault's ledger and up to two instances further
down, it was not paid before, and all it has there leaves the vault, out of the first instance no more than is held for it after all that left it.

What it takes for granted is `HomeFit`: that the accounts which are written are different ones, but for the account and who carries it; that a record of this program at the address of a place says what the
port paid there; and that the ledger's hash was asked of the blocks of the openings. `LeftKept` has all of that from the run, the runtime and the books. `Homed` is what the records say afterwards.
-/

namespace SolanaLift.Vault.Crossing
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit PanZk.Zkvm.SolanaSquared.Book Life
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

section
variable {S : Runtime} {g m m' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat}

/-- The port after an account came home that was paid out of the places `ds`, with what is shown of its instance. -/
def homePort (P : Port) (ds : List (Nat × Nat)) (sh : List (Nat × Dg)) (n : Nat) : Port := ⟨{ P.v with escaped := ds ++ P.v.escaped, shown := sh ++ P.v.shown, lamports := P.v.lamports - n }, P.sent, P.window, P.gap⟩

/-- **The lamports**: what comes home is within what the batches took in and did not pay, after all that left, and it is out of the vault. -/
theorem draw_ok (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (W : Walked g c A L D l) (c7 : 7 ≤ c) (Fm : Flat m) (R : Roomy 32768 m) (hw : who = id ∨ who = keyToo) (q : SameOf Ks4 A who)
    (len : ∀ i ∈ Ks4, aData + ((wd m (A i + aLen)).getD 0).toNat ≤ extOf L (i + 1)) (N : ∀ x ∈ noteWs who, wd m x.1 = some (x.2.val ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩))
    {P : Port} {rent : Nat} (hV : Held P rent m (A 1)) (kp : Kept' P.v) {n : UInt64} (hn : wd m zLamports = some n) (r : Runs S statements drawS m m') :
    P.v.left + n.toNat ≤ P.v.taken - amt P.v.exits ∧ n.toNat ≤ P.v.lamports ∧ TagSame m m' ∧ ∀ (ds : List (Nat × Nat)) (sh : List (Nat × Dg)), (ds.map (·.2)).sum = n.toNat → Held (homePort P ds sh n.toNat) rent m' (A 1) := by
  have lt : ∀ i ∈ Ks4, i < c := fun i hi => by have : ∀ i ∈ Ks4, i < 5 := by decide
                                               have := this i hi; omega
  obtain ⟨o, ε, k, eb, -, e0, H, -, -⟩ := part_ok T Y F W Fm lt q len (begin_of N)
    (show partRuns (regionsOf Ks4 who) rentsJ (noteWs who) drawS drawnSays = true by rcases hw with rfl | rfl; exact draw_runs.1; exact draw_runs.2) r
  have mem : 0 ∈ regionsOf Ks4 who ∧ 2 ∈ regionsOf Ks4 who := by rcases hw with rfl | rfl <;> decide
  have hb : ε.base 0 = heap := H.lay.heap
  have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  simp only [drawnSays, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true] at k
  obtain ⟨⟨⟨⟨⟨kf, lf⟩, le'⟩, ll⟩, lt'⟩, f1, f2, f3, f4⟩ := k
  have vn : (heapV zLamports).val ε = n := by rw [heapV_val hb (by decide), e0, hn]; rfl
  have old : ∀ {w : MemWidth} {o : Nat} {x : UInt64}, m.load w (.ofNat (A 1 + o)) = some x → (V.old w 2 o).val ε = x := fun e => by
    show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [b2, e0, e]; rfl
  have after : ∀ {w : MemWidth} {o' : Nat} {v : V} {y : UInt64}, o' + size w ≤ 10328 → Sym.look w 2 o' o.at_.sym.cells = some v → m.load w (.ofNat (A 1 + o')) = some y → m'.load w (.ofNat (A 1 + o')) = some (v.val ε) := fun ho hl e => by
    have := H.field mem.2 ho hl (y := _) (by rw [e0]; show m.load _ (.ofNat (ε.base _ + _)) = _; rw [b2]; exact e)
    rwa [show ε.at_ _ _ = .ofNat (_ + _) from congrArg (fun a => UInt64.ofNat (a + _)) b2] at this
  obtain ⟨xs, s1, s2⟩ := hV.escaped
  obtain ⟨xt, t1, t2⟩ := hV.taken
  obtain ⟨xe, x1, x2⟩ := hV.exited
  obtain ⟨xl, l1, l2⟩ := hV.lamports
  have vs : (was 2 vEscaped).val ε = xs := old s1
  have vt : (was 2 vTaken).val ε = xt := old t1
  have ve : (was 2 vExited).val ε = xe := old x1
  have vl : (lam 2).val ε = xl := old l1
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have := xs.toNat_lt; have := n.toNat_lt; have := xt.toNat_lt; have := xl.toNat_lt
  have n1 := H.fact f1; have n2 := H.fact f2; have n3 := H.fact f3; have n4 := H.fact f4
  simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at n1 n2 n3 n4
  rw [ve, vt] at n1
  rw [vn, show (V.bin .sub most (was 2 vEscaped)).val ε = 0xffffffffffffffff - xs by show _ - V.val ε _ = _; rw [vs]; rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at n2
  have es : (xs + n).toNat = xs.toNat + n.toNat := by rw [UInt64.toNat_add]; omega
  rw [show (V.bin .add (was 2 vEscaped) (heapV zLamports)).val ε = xs + n by show V.val ε _ + V.val ε _ = _; rw [vs, vn], show (V.bin .sub (was 2 vTaken) (was 2 vExited)).val ε = xt - xe by show V.val ε _ - V.val ε _ = _; rw [vt, ve],
    es, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr n1)] at n3
  rw [vn, vl] at n4
  have tk : xt.toNat = P.v.taken := t2
  have lft : xs.toNat = P.v.left := s2
  have within : P.v.left + n.toNat ≤ P.v.taken - amt P.v.exits := by omega
  have rich := rich_left kp within (by omega)
  refine ⟨within, rich, tag_run H mem.1 e0 lt', fun ds sh hs => ?_⟩
  have kw : ∀ o' ∈ fields.erase vEscaped, ∀ x, dw m (A 1) o' = some x → dw m' (A 1) o' = some x := fun o' ho x e => by
    have := kept_word H mem.2 kf ho (x := x) (by rw [b2, e0]; exact e)
    rwa [b2] at this
  have go : ∀ {o' : Nat}, o' ∈ fields.erase vEscaped → ∀ {p : UInt64 → Prop}, (∃ x, dw m (A 1) o' = some x ∧ p x) → ∃ x, dw m' (A 1) o' = some x ∧ p x := fun ho _ ⟨x, e, q⟩ => ⟨x, kw _ ho x e, q⟩
  refine ⟨?_, go (by decide) hV.made, go (by decide) hV.sum, go (by decide) hV.inbox, go (by decide) hV.taken, go (by decide) hV.exited, go (by decide) hV.reclaimed,
    ⟨_, after (by decide) le' s1, ?_⟩, go (by decide) hV.settled, go (by decide) hV.lease, go (by decide) hV.wind, go (by decide) hV.window, go (by decide) hV.gap, go (by decide) hV.next, ?_, ⟨_, after (by decide) ll l1, ?_⟩⟩
  · exact (after (by decide) lf hV.frozen).trans (congrArg some (old hV.frozen))
  · show ((was 2 vEscaped).val ε + (heapV zLamports).val ε).toNat = ((ds ++ P.v.escaped).map (·.2)).sum
    rw [vs, vn, es, List.map_append, List.sum_append, hs, lft]; exact Nat.add_comm _ _
  · obtain ⟨x, hx, e⟩ := hV.root
    have : ∀ i, i < 4 → vState + 8 * i ∈ fields.erase vEscaped := by decide
    exact ⟨x, fun i hi => kw _ (this i hi) _ (hx i hi), e⟩
  · show ((lam 2).val ε - (heapV zLamports).val ε).toNat = rent + (P.v.lamports - n.toNat)
    rw [vl, vn, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr n4)]; omega

/-! ## What is taken for granted -/

/-- The accounts that are written: those of the escape itself, and as many records of instances as were given. -/
def homeKs (c : Nat) : List Nat := [0, 1, 2, 3, 4] ++ (if 8 ≤ c then [7] else []) ++ (if 9 ≤ c then [8] else [])

/-- The record at `a` says what left the port's account of a key at the place `i` (`Went`). -/
structure WentIs (P : Port) (g : GuestMem) (a i : Nat) : Prop where
  paid : ∀ x, wd g (a + wPaid) = some x → x.toNat = out P.v.escaped i
  legs : ∀ x, wd g (a + wLegs) = some x → (x = 0 → ∀ c, stand P.v.went i c = c) ∧ (x ≠ 0 → ∀ c, stand P.v.went i c = dgAt4 g (.ofNat (a + wStands)))

structure HomeFit (Q : Asked) (S : Runtime) (P : Port) (g : GuestMem) (c : Nat) (A : Nat → Nat) (D l : Nat) : Prop where
  whole : Whole g D l
  apart : ∃ who, (who = id ∨ who = keyToo) ∧ SameOf (homeKs c) A who
  /-- An opening of the input, of a state that took in as many entries as the vault did, or as a word of the input says. -/
  asked : ∀ o ib, input ≤ o → o < 2 ^ 41 → (ib = P.v.inbox ∨ ∃ p y, input ≤ p ∧ wd g p = some y ∧ ib = y.toNat) → ∀ b ∈ openBlocks g o (slotOf (blockAt g o 0)) ib, Q b.1 b.2
  places : ∀ i, i < 2 ^ 32 → Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQESCAP", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 4 (.ofNat (i / 2048))] (dgOf g (.ofNat (A 2 + aKey))) →
    (OwnedAt g (A 2) (D + l) → Places Q P g (A 2) (i / 2048)) ∧ ((∀ j, j < 4 → wd g (A 2 + (aOwner + 8 * j)) = some 0) → ∀ j, j < 2048 → ¬ paidAt Q P.v (i / 2048 * 2048 + j))
  went : 8 ≤ c → ∀ i, i < 2 ^ 32 → Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQWENT1", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 4 (.ofNat i)] (dgOf g (.ofNat (A 7 + aKey))) →
    (OwnedAt g (A 7) (D + l) → WentIs P g (A 7) i) ∧ ((∀ j, j < 4 → wd g (A 7 + (aOwner + 8 * j)) = some 0) → KeyAt Q P.v.root i → out P.v.escaped i = 0 ∧ ∀ c, stand P.v.went i c = c)

/-- All that was shown of an account that holds for others is of accounts that came home, whose own places were paid: this program pays no account that was made below, and no note. -/
def Shown (P : Port) : Prop := ∀ e ∈ P.v.shown, ∃ p, p < 2 ^ 32 ∧ e.2 = placeBelow p ∧ p ∈ placed P.v

theorem placeBelow_inj {p q : Nat} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) (e : placeBelow p = placeBelow q) : p = q := by
  have := congrArg (fun d : Dg => d.a.toNat) e
  simp only [placeBelow, w64, BitVec.toNat_ofNat] at this
  omega

theorem Shown.new {P : Port} (h : Shown P) {p i : Nat} (hp : p < 2 ^ 32) (once : p ∉ placed P.v) : (i, placeBelow p) ∉ P.v.shown := fun m => by
  obtain ⟨q, hq, e, there⟩ := h _ m
  rw [placeBelow_inj hp hq e] at once
  exact once there

/-- What lies in a state is an account of Solana's kind there, and of the instance that it went on into the state has a key's account. -/
theorem Lies.plain {Q : Asked} (nb : ¬ Broken turbo Q) {k root : Dg} {went : List (Nat × Dg)} {n : Nat} {ds : List (Nat × Nat × Nat)} (h : Lies turbo Q k went root n ds) : ¬ KeyAt Q root (slotOf k) := by
  cases h with
  | here _ _ _ _ _ _ _ sol op => exact no_key nb op (.inl sol)
  | further _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sol op => exact no_key nb op (.inl sol)
theorem Lies.own {Q : Asked} {k root : Dg} {went : List (Nat × Dg)} {n : Nat} {ds : List (Nat × Nat × Nat)} (h : Lies turbo Q k went root n ds) : slotOf k ∈ ds.map (·.1) := by cases h <;> simp
theorem Lies.keyed {Q : Asked} {k root : Dg} {went : List (Nat × Dg)} {n : Nat} {d e : Nat × Nat × Nat} (h : Lies turbo Q k went root n [d, e]) : KeyAt Q root e.1 := by
  cases h with
  | further _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inst key => exact ⟨_, _, _, _, _, _, inst, key⟩

/-! ## The text that is run -/

/-- The way of an account that is `d` instances down. -/
def downsT : Nat → List Stm
  | 0 => []
  | 1 => [down 0]
  | _ => [down 0, down 1]
def portsT : Nat → List Stm
  | 0 => []
  | 1 => [port 0]
  | _ => [port 0, port 1]
/-- `escape` for such an account: what is asked of the depth is known. -/
def homeText (d : Nat) : List Stm := headS ++ ((prepS ++ downsT d) ++ (ownerS ++ ([leavePlace] ++ (portsT d ++ drawS))))

/-- **What an account's way home did to the records**: `p` is the account's place, `d` how far down it was. Its place is among those that are paid, and what came out of the first instance is counted there. -/
structure Homed (Q : Asked) (S : Runtime) (P P' : Port) (g g' : GuestMem) (c : Nat) (A : Nat → Nat) (D l p : Nat) (ds : List (Nat × Nat)) : Prop where
  frozen : P.v.frozen = true
  plain : ¬ KeyAt Q P.v.root p
  place : Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQESCAP", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 4 (.ofNat (p / 2048))] (dgOf g (.ofNat (A 2 + aKey)))
  places : Places Q P' g' (A 2) (p / 2048)
  way : ∃ d, d ≤ 2 ∧ d + 7 ≤ c ∧ Runs S statements (homeText d) g g' ∧ ((d = 0 ∧ ∀ e ∈ ds, e.1 = p) ∨ (1 ≤ d ∧ ∃ i, i < 2 ^ 32 ∧ KeyAt Q P.v.root i ∧
    Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQWENT1", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 4 (.ofNat i)] (dgOf g (.ofNat (A 7 + aKey))) ∧ WentIs P' g' (A 7) i ∧ ∀ e ∈ ds, e.1 = p ∨ e.1 = i))

/-! ## Where the account lies -/

/-- The account that comes home. -/
abbrev homeKey (g : GuestMem) (A : Nat → Nat) : Dg := dgOf g (.ofNat (A 3 + aKey))

theorem lies_here {Q : Asked} {root : Dg} {o ib : Nat} {x : UInt64} (s : Seen g root o ib (A 3) x) (hQ : ∀ b ∈ openBlocks g o (slotOf (blockAt g o 0)) ib, Q b.1 b.2) (went : List (Nat × Dg)) :
    Lies turbo Q (homeKey g A) went root x.toNat [(slotOf (homeKey g A), x.toNat, x.toNat)] := by
  have e : (blockAt g o 2).b.toNat = x.toNat := by rw [s.lams]; rfl
  rw [← e]; exact .here went root _ _ _ _ _ s.sol (opens_seen s hQ)

theorem lies_further {Q : Asked} {root next : Dg} {o ib o' ib' n : Nat} {x held : UInt64} {ds : List (Nat × Nat × Nat)} (s : Seen g root o ib (A 3) x) (hQ : ∀ b ∈ openBlocks g o (slotOf (blockAt g o 0)) ib, Q b.1 b.2)
    (dn : Down g root o' ib' held) (hQ' : ∀ b ∈ openBlocks g o' (slotOf (blockAt g o' 0)) ib', Q b.1 b.2) (there : Lies turbo Q (homeKey g A) [] next n ds) {went : List (Nat × Dg)} (st : stand went (slotOf (blockAt g o' 0)) (blockAt g o' 4) = next) :
    Lies turbo Q (homeKey g A) went root (x.toNat + n) [(slotOf (homeKey g A), x.toNat, x.toNat), (slotOf (blockAt g o' 0), n, held.toNat)] := by
  have e : (blockAt g o 2).b.toNat = x.toNat := by rw [s.lams]; rfl
  have op : Opens turbo Q root (slotOf (blockAt g o' 0)) (openRec g o') := opens_ok (Q := Q) hQ' rfl dn.root
  have := Lies.further (H := turbo) (Q := Q) (k := homeKey g A) went root _ _ _ _ _ (blockAt g o' 0) (blockAt g o' 1) (blockAt g o' 2) (blockAt g o' 3) (blockAt g o' 4) (blockAt g o' 5) n ds s.sol (opens_seen s hQ) op
    (by rcases dn.tag with t | t; exact .inl t; exact .inr t) (by rw [st]; exact there)
  rw [e] at this
  rw [dn.held]; exact this

/-- What the reading of the openings comes to: `n` lamports, and where they are. Of the first instance on the way its place `pl`, what is held for it, and what comes out of it are noted; where its state
stood is `Stood`'s to say, by the record that is asked for later. -/
def Found (Q : Asked) (g m : GuestMem) (A : Nat → Nat) (D l d : Nat) (root : Dg) (n : UInt64) : Prop :=
  (d = 0 ∧ ∀ went, Lies turbo Q (homeKey g A) went root n.toNat [(slotOf (homeKey g A), n.toNat, n.toNat)]) ∨
  (1 ≤ d ∧ ∃ (x pl held am : UInt64) (cm next : Dg), wd m zBelow = some pl ∧ wd m (zBelow + 32) = some held ∧ wd m (zBelow + 40) = some am ∧ pl.toNat < 2 ^ 32 ∧ Stood g (A 7) (D + l) cm next ∧
    ∀ went, stand went pl.toNat cm = next → Lies turbo Q (homeKey g A) went root n.toNat [(slotOf (homeKey g A), x.toNat, x.toNat), (pl.toNat, am.toNat, held.toNat)])

theorem slot_small (k : Dg) : slotOf k < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-- **The openings, one after another.** -/
theorem found_ok {Q : Asked} (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (W : Walked g c A L D l) (c7 : 7 ≤ c) (R : Roomy 32768 g) (hw : who = id ∨ who = keyToo) (q : SameOf Ks5 A who) (N : Here who g m A D l) {o d : Nat}
    (ho : input ≤ o ∧ o < 2 ^ 40 + 2 ^ 34) (ha : wd m xAt = some (.ofNat o)) (d2 : d ≤ 2) (dc : d + 7 ≤ c) (hd : wd m zDepth = some (.ofNat d)) {xi : UInt64} (hi : dw g (A 1) vInbox = some xi) {xr : Nat → UInt64}
    (hr : ∀ i, i < 4 → dw g (A 1) (vState + 8 * i) = some (xr i)) {xk : UInt64} (hk : g.load .b4 (.ofNat (A 3 + aKey)) = some xk)
    (hQ : ∀ o ib, input ≤ o → o < 2 ^ 41 → (ib = xi.toNat ∨ ∃ p y, input ≤ p ∧ wd g p = some y ∧ ib = y.toNat) → ∀ b ∈ openBlocks g o (slotOf (blockAt g o 0)) ib, Q b.1 b.2)
    (r : Runs S statements (prepS ++ [.unless (Kit.lt (at_ zDepth) 1) (down 0), .unless (Kit.lt (at_ zDepth) 2) (down 1)]) m m') :
    Here who g m' A D l ∧ wd m' zDepth = some (.ofNat d) ∧ wd m' zPlaceOut = some xk ∧ Runs S statements (prepS ++ downsT d) m m' ∧ ∃ n, wd m' zLamports = some n ∧ Found Q g m' A D l d (dg4 xr) n := by
  obtain ⟨m1, r1, r2⟩ := Runs.cut r
  obtain ⟨x0, s0, N1, M1, p1, z1, b1, -⟩ := prep_ok T Y F W c7 R hw q N (by omega) ha hi hr hk r1
  rw [hd] at z1
  obtain ⟨n1, u1, m2, e2, r3⟩ := r2.cons
  obtain ⟨n2, u2, e3⟩ := r3.single
  -- Which way the tests go.
  have test : ∀ {u : GuestMem} {k : Nat} {b : Bool}, wd u zDepth = some (.ofNat d) → k < 3 → (Kit.lt (at_ zDepth) (lit k)).val u = some b → b = decide (d < k) := fun {u k b} hz hk h => by
    simp only [Kit.lt, Test.val, at_val, hz, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    cases hy
    have : (UInt64.ofNat d < UInt64.ofNat k) ↔ d < k := by rw [UInt64.lt_iff_toNat_lt, lit_toNat (by omega), lit_toNat (by omega)]
    simp only [evalJcc64, this]
  have q0 := hQ o xi.toNat ho.1 (by omega) (.inl rfl)
  rcases unless_ok e2 with ⟨t, e⟩ | ⟨t, e2⟩
  · -- It is in the vault's own ledger.
    have t := test (k := 1) z1 (by decide) t
    have d0 : d = 0 := by have := of_decide_eq_true t.symm; omega
    rw [e] at e3
    rcases unless_ok e3 with ⟨-, e⟩ | ⟨t', -⟩
    · rw [e]; exact ⟨N1, z1, p1, by rw [d0]; show Runs S statements (prepS ++ []) _ _; rw [List.append_nil]; exact r1, x0, M1.lams, .inl ⟨d0, lies_here s0 q0⟩⟩
    · have := of_decide_eq_false (test (k := 2) z1 (by decide) t').symm; omega
  · have t := test (k := 1) z1 (by decide) t
    have d1 : 1 ≤ d := by have := of_decide_eq_false t.symm; omega
    obtain ⟨h1, nx1, x1, y1, D1, yy1, s1, o1, N2, M2, z2, -, w1, am1, st1⟩ := down_ok T Y F W (.inl rfl) (by omega) R hw q N1 (by omega) M1 (Runs.one e2)
    obtain ⟨pl, w0, epl, sd⟩ := z2 rfl
    have a1 := am1 0 (Nat.le_refl _) 0 b1
    have zd2 : wd m2 zDepth = some (.ofNat d) := (st1 zDepth (by simp)).trans z1
    have zp2 : wd m2 zPlaceOut = some xk := (st1 zPlaceOut (by simp)).trans p1
    have qi := hQ (o + 1312 + 96) xi.toNat (by omega) (by omega) (.inl rfl)
    have q1 := hQ (o + 1312 + 1416) y1.toNat (by omega) (by omega) (.inr ⟨o + 1312 + 1408, y1, by omega, yy1, rfl⟩)
    have e1 : (x0 + x1).toNat = x0.toNat + x1.toNat := by rw [UInt64.toNat_add]; omega
    have ea : 0 + (x0 + x1 - x0) = x1 := by rw [UInt64.zero_add, UInt64.add_comm, UInt64.add_sub_cancel]
    rw [ea] at a1
    rcases unless_ok e3 with ⟨t', e⟩ | ⟨t', e3⟩
    · -- One instance down.
      rw [e]
      have d1' : d = 1 := by have := of_decide_eq_true (test (k := 2) zd2 (by decide) t').symm; omega
      refine ⟨N2, zd2, zp2, by rw [d1']; exact r1.join (Runs.one e2), x0 + x1, M2.lams, .inr ⟨d1, x0, pl, h1, x1, blockAt g (o + 1312 + 96) 4, nx1, w0, w1, a1, by rw [epl]; exact slot_small _, sd, fun went st => ?_⟩⟩
      rw [epl] at st ⊢
      rw [e1]; exact lies_further s0 q0 D1 qi (lies_here s1 q1 []) st
    · -- Two.
      have t' := test (k := 2) zd2 (by decide) t'
      have dd : d = 2 := by have := of_decide_eq_false t'.symm; omega
      obtain ⟨h2, nx2, x2, y2, D2, yy2, s2, o2, N3, M3, -, z3, -, am2, st2⟩ := down_ok T Y F W (.inr rfl) (by omega) R hw q N2 (by omega) M2 (Runs.one e3)
      have a2 := am2 0 (by omega) x1 a1
      have qi2 := hQ (o + 1312 + 2728 + 96) y1.toNat (by omega) (by omega) (.inr ⟨o + 1312 + 1408, y1, by omega, yy1, rfl⟩)
      have q2 := hQ (o + 1312 + 2728 + 1416) y2.toNat (by omega) (by omega) (.inr ⟨o + 1312 + 2728 + 1408, y2, by omega, yy2, rfl⟩)
      have e12 : (x0 + x1 + x2).toNat = x0.toNat + (x1.toNat + x2.toNat) := by rw [UInt64.toNat_add, e1]; rw [e1] at o2; omega
      have ex : (x1 + x2).toNat = x1.toNat + x2.toNat := by rw [UInt64.toNat_add]; rw [e1] at o2; omega
      have ea2 : x1 + (x0 + x1 + x2 - (x0 + x1)) = x1 + x2 := by rw [UInt64.add_comm (x0 + x1) x2, UInt64.add_sub_cancel]
      rw [ea2] at a2
      refine ⟨N3, (st2 zDepth (by simp)).trans zd2, (st2 zPlaceOut (by simp)).trans zp2, by rw [dd]; exact r1.join (a := prepS) (b := [down 0, down 1]) (Runs.join (a := [down 0]) (b := [down 1]) (Runs.one e2) (Runs.one e3)), _, M3.lams, .inr ⟨d1, x0, pl, h1, x1 + x2, blockAt g (o + 1312 + 96) 4, nx1, (st2 zBelow (by simp)).trans w0, (st2 (zBelow + 32) (by simp)).trans w1, a2, by
        rw [epl]; exact slot_small _, sd, fun went st => ?_⟩⟩
      rw [epl] at st ⊢
      rw [e12, ex]
      exact lies_further s0 q0 D1 qi (lies_further s1 q1 D2 qi2 (lies_here s2 q2 []) (z3 rfl).symm) st

theorem homeKs_five {i : Nat} (h : i ∈ Ks5) : i ∈ homeKs c := List.mem_append_left _ (List.mem_append_left _ h)
theorem homeKs_7 (h : 8 ≤ c) : 7 ∈ homeKs c := by simp [homeKs, h]
theorem homeKs_8 (h : 9 ≤ c) : 8 ∈ homeKs c := by simp [homeKs, h]

/-- Two of those accounts have no byte in common. -/
theorem apart_ok (W : Walked g c A L D l) (q : SameOf (homeKs c) A who) {i j : Nat} (hi : i ∈ homeKs c) (hj : j ∈ homeKs c) (ei : who i = i) (ej : who j = j) (ne : i ≠ j) (ci : i < c) (cj : j < c) :
    A i + 10328 ≤ A j ∨ A j + 10328 ≤ A i := by
  have := q.apart i hi j hj ei ej ne
  have := W.walk.apart i j ci cj
  simp only [span, aData, growth] at this; omega

set_option maxRecDepth 8000 in
/-- **An account that crossed comes home as the model says**, out of the dead instance and those below it. -/
theorem home_acts {M : Type} {Q : Asked} {N : Native M} {vault : Dg} (T : Tidy' S) (Y : SystemDoes S) {g0 g' : GuestMem} {n d : Nat} (B : Began g0 g c A L D l) (h : Crossing.escape.eval S statements (n + 1) d g = .ok g') (c7 : 7 ≤ c)
    {P : Port} {rent now : Nat} (hV : Held P rent g (A 1)) (kp : Kept' P.v) (fit : HomeFit Q S P g c A D l) (sho : Shown P) (nb : ¬ Broken turbo Q) :
    ∃ x ds sh, Acts turbo Q N vault now P [(homeKey g A, x)] (homePort P ds sh x) ∧ Held (homePort P ds sh x) rent g' (A 1) ∧ TagSame g g' ∧ Shown (homePort P ds sh x) ∧ Homed Q S P (homePort P ds sh x) g g' c A D l (slotOf (homeKey g A)) ds := by
  have F := B.flat; have W := B.walked; have few := W.few
  obtain ⟨who, hw, q⟩ := fit.apart
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have R : Roomy 32768 g := by obtain ⟨y, hy⟩ := fit.whole.heap; exact roomy_of F (o := 32760) (by decide) hy
  have there : ∀ p, input ≤ p → p + 8 ≤ D + l + 32 → ∃ x, wd g p = some x := fun p h1 h2 => by
    obtain ⟨y, hy⟩ := fit.whole.input
    have := W.high
    exact load_below F hy (by omega) (w := .b8) (by simp only [size]; omega) (.inl h1)
  have wi : ∀ i, i < 5 → i ≠ 3 → who i = i := fun i h1 h2 => by rcases hw with rfl | rfl <;> simp [keyToo, h2]
  have w7 : who 7 = 7 ∧ who 8 = 8 := by rcases hw with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have q5 : SameOf Ks5 A who := q.sub (fun i hi => homeKs_five hi) fun i hi => ⟨rfl, by
    have : ∀ i ∈ Ks5, id i ∈ Ks5 ∧ keyToo i ∈ Ks5 := by decide
    rcases hw with rfl | rfl; exact (this i hi).1; exact (this i hi).2⟩
  -- The parts.
  have r := (Runs.one h).list
  rw [escape_text] at r
  obtain ⟨m1, r1, r⟩ := Runs.cut r
  rw [← List.append_assoc] at r
  obtain ⟨m2, r2, r⟩ := Runs.cut r
  obtain ⟨m3, r3, r⟩ := Runs.cut r
  obtain ⟨m6, r4, r5⟩ := Runs.cut r
  obtain ⟨N1, froz, o, dp, o1, o2, xa, d2, dc, zd⟩ := head_ok T Y B c7 R hw q5 r1
  obtain ⟨xi, i1, i2⟩ := hV.inbox
  obtain ⟨xr, hr, er⟩ := hV.root
  have a3 := acct_in W (i := 3) (by omega); have a1 := acct_in W (i := 1) (by omega); have a0 := acct_in W (i := 0) (by omega); have a2 := acct_in W (i := 2) (by omega)
  have ck : aKey = 8 := rfl
  obtain ⟨k8, hk8⟩ := there (A 3 + aKey) (by omega) (by omega)
  obtain ⟨xk, hk⟩ : ∃ xk, g.load .b4 (.ofNat (A 3 + aKey)) = some xk := by
    obtain ⟨y, hy⟩ := fit.whole.input
    exact load_below F hy (by omega) (w := .b4) (by simp only [size]; omega) (.inl (by omega))
  have pk : xk.toNat = slotOf (homeKey g A) := by
    rw [slot_low F hk8 hk]
    show _ = (dgOf g (.ofNat (A 3 + aKey))).a.toNat % 2 ^ depth
    show _ = ((wAt g (.ofNat (A 3 + aKey) + .ofNat (8 * 0))).toBitVec).toNat % 2 ^ 32
    rw [ofNat_add, Nat.mul_zero, Nat.add_zero, wAt_load F hk8]; rfl
  obtain ⟨N2, zd2, zp2, rf, x, zl2, fd⟩ := found_ok (Q := Q) T Y F W c7 R hw q5 N1 ⟨o1, o2⟩ xa d2 dc zd i1 hr hk (by rw [i2]; exact fit.asked) r2
  obtain ⟨N3, cw⟩ := owner_ok T Y F W c7 R hw q5 N2 r3
  have R3 := R.keeps N3.keeps
  have ne : ∀ i j, i ∈ homeKs c → j ∈ homeKs c → who i = i → who j = j → i ≠ j → i < c → j < c → A i + 10328 ≤ A j ∨ A j + 10328 ≤ A i := fun i j => apart_ok W q
  have f5 : ∀ {i}, i < 5 → i ∈ homeKs c := fun {i} h => homeKs_five ((by decide : ∀ i, i < 5 → i ∈ Ks5) i h)
  have G : Given' (D + l + 32) g := by
    obtain ⟨y, hy⟩ := fit.whole.input
    have := W.high
    exact given_of (.refl (W := []) F) (p := D + l + 24) (w := .b8) (by omega) hy
  have rdk : ∀ {u : GuestMem} {W' : List (Nat × Nat)}, Keeps W' g u → ∀ p, input ≤ p → p + 8 ≤ D + l + 32 → ∃ x, wd u p = some x := fun K p h1 h2 => (G.keeps K).load K.flat (w := .b8) h1 (by simp only [size]; omega)
  have K3 := N3.keeps
  have w3 : ∀ {p : Nat}, input ≤ p → p < 2 ^ 42 → wd m3 p = wd g p := fun h1 h2 => K3.wd F (by omega) (heap_far h1)
  -- The place.
  obtain ⟨m4, r41, r42⟩ := Runs.cut (a := [leavePlace]) r4
  have low : ∀ {K : List Nat}, (∀ i ∈ K, i < c) → ∀ i ∈ K, aData + ((wd m3 (A i + aLen)).getD 0).toNat ≤ extOf L (i + 1) := fun h => lens_of F W K3 h
  have q0 : SameOf Ks0 A id := q.sub (fun i hi => f5 ((by decide : ∀ i ∈ Ks0, i < 5) i hi)) fun i hi => ⟨wi i ((by decide : ∀ i ∈ Ks0, i < 5) i hi) (by rintro rfl; revert hi; decide), hi⟩
  have cwz : ∀ p ∈ counted_, wd m3 p = wd m2 p := cw
  obtain ⟨K4, N4, rec4, bit4⟩ := place_ok T Y F W c7 K3.flat R3 hw q0 (low fun i hi => Nat.lt_of_lt_of_le ((by decide : ∀ i ∈ Ks0, i < 3) i hi) (by omega)) (rdk K3) N3.notes ((cwz zPlaceOut (by simp [counted_])).trans zp2) r41
  have after4 := place_after T Y F W c7 K3.flat R3 hw q0 (low fun i hi => Nat.lt_of_lt_of_le ((by decide : ∀ i ∈ Ks0, i < 3) i hi) (by omega)) (rdk K3) N3.notes ((cwz zPlaceOut (by simp [counted_])).trans zp2) r41
  have t3 : ∀ p ∈ tableAt, wd m3 p = wd g p := N3.table
  have p20 := ne 2 0 (f5 (by decide)) (f5 (by decide)) (wi 2 (by decide) (by decide)) (wi 0 (by decide) (by decide)) (by decide) (by omega) (by omega)
  have p12 := ne 1 2 (f5 (by decide)) (f5 (by decide)) (wi 1 (by decide) (by decide)) (wi 2 (by decide) (by decide)) (by decide) (by omega) (by omega)
  have p10 := ne 1 0 (f5 (by decide)) (f5 (by decide)) (wi 1 (by decide) (by decide)) (wi 0 (by decide) (by decide)) (by decide) (by omega) (by omega)
  have cl : aLamports = 72 := rfl
  have co : aOwner = 40 := rfl
  have cd : aData = 88 := rfl
  have ce : aLen = 80 := rfl
  have dg3 : ∀ {p : Nat}, input ≤ p → p < 2 ^ 41 → dgOf m3 (.ofNat p) = dgOf g (.ofNat p) := fun h1 h2 => K3.dg (by rw [lit_toNat (by omega)]; exact heap_far h1) (by rw [lit_toNat (by omega)]; omega)
  have own3 : ∀ {a : Nat}, input ≤ a → a + 10328 ≤ D → ((OwnedAt m3 a (D + l) ↔ OwnedAt g a (D + l)) ∧ ((∀ j, j < 4 → wd m3 (a + (aOwner + 8 * j)) = some 0) ↔ ∀ j, j < 4 → wd g (a + (aOwner + 8 * j)) = some 0)) := fun h1 h2 =>
    ⟨forall_congr' fun j => forall_congr' fun hj => by rw [w3 (by omega) (by omega), w3 (by omega) (by omega)], forall_congr' fun j => forall_congr' fun hj => by rw [w3 (by omega) (by omega)]⟩
  -- It was not paid.
  have sk := slot_small (homeKey g A)
  have plain : ¬ KeyAt Q P.v.root (slotOf (homeKey g A)) := by
    rw [← er]
    rcases fd with ⟨-, lies⟩ | ⟨-, _, pl, _, _, cm, next, -, -, -, -, -, lies⟩
    · exact Lies.plain nb (lies [])
    · exact Lies.plain nb (lies [(pl.toNat, next)] (by simp [stand]))
  obtain ⟨der2, own2⟩ := rec4
  rw [dg3 (by omega) (by omega), dg3 (by omega) (by omega), dg3 (by omega) (by omega), pk] at der2
  obtain ⟨f1, f2⟩ := fit.places _ sk der2
  have split_ : slotOf (homeKey g A) / 2048 * 2048 + slotOf (homeKey g A) % 2048 = slotOf (homeKey g A) := by omega
  -- The bits of its record once the place's is set.
  have bits4 : ∀ j, j < 2048 → (bitOf m4 (A 2 + (aData + 8)) j = true ↔ paidAt Q P.v (slotOf (homeKey g A) / 2048 * 2048 + j) ∨ j = slotOf (homeKey g A) % 2048) := fun j hj => by
    rcases after4 with ⟨o, b⟩ | ⟨z, b⟩
    · rw [b j hj, bit_off K3 (by omega) (heap_far (by omega)), Bool.or_eq_true, decide_eq_true_eq, pk]
      exact or_congr_left (f1 ((own3 a2.1 a2.2.1).1.1 o) j hj)
    · rw [b j hj, decide_eq_true_eq, pk]
      exact ⟨.inr, fun h => h.resolve_left (f2 ((own3 a2.1 a2.2.1).2.1 z) j hj)⟩
  have once : slotOf (homeKey g A) ∉ placed P.v := by
    have own := own2
    have none_ : (∀ j, j < 4 → wd m3 (A 2 + (aOwner + 8 * j)) = some 0) → slotOf (homeKey g A) ∉ placed P.v := fun z x => by
      have := f2 ((own3 a2.1 a2.2.1).2.1 z) (slotOf (homeKey g A) % 2048) (Nat.mod_lt _ (by decide))
      rw [split_] at this
      exact this ⟨x, plain⟩
    rcases own with o | z
    · rcases bit4 o with b | z
      · intro there_
        have := (f1 ((own3 a2.1 a2.2.1).1.1 o) (slotOf (homeKey g A) % 2048) (Nat.mod_lt _ (by decide))).2 (by rw [split_]; exact ⟨there_, plain⟩)
        rw [pk] at b
        have same : bitOf m3 (A 2 + (aData + 8)) (slotOf (homeKey g A) % 2048) = bitOf g (A 2 + (aData + 8)) (slotOf (homeKey g A) % 2048) := by
          unfold bitOf
          have : ¬ In [(heap, 32768)] (UInt64.ofNat (A 2 + (aData + 8) + slotOf (homeKey g A) % 2048 / 8)).toNat := fun ⟨w, hw', p1, p2⟩ => by
            cases List.mem_singleton.1 hw'; rw [lit_toNat (by omega)] at p1 p2; dsimp only at p1 p2; omega
          rw [K3.byte _ this]
        rw [← same, b] at this; cases this
      · exact none_ z
    · exact none_ z
  have zl3 : wd m3 zLamports = some x := (cwz zLamports (by simp [counted_])).trans zl2
  have zd3 : wd m3 zDepth = some (.ofNat dp) := (cwz zDepth (by simp [counted_])).trans zd2
  have zl4 : wd m4 zLamports = some x := (N4.words zLamports (by simp [counted_])).trans zl3
  have zd4 : wd m4 zDepth = some (.ofNat dp) := (N4.words zDepth (by simp [counted_])).trans zd3
  have hV4 : Held P rent m4 (A 1) := (hV.kept K3 F (by omega) fun w hw' => by cases List.mem_singleton.1 hw'; exact .inr (Nat.le_trans (show heap + 32768 ≤ input by decide) a1.1)).kept K4 K3.flat (by omega) fun w hw' => by
    simp only [recW, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> simp only <;> omega
  -- A record's part leaves the headers of the other accounts.
  have len_step : ∀ {u u' : GuestMem} {i a : Nat}, Keeps (recW (A a) (A 0)) u u' → Flat u → i < c → (A i + 10328 ≤ A a ∨ A a + 10328 ≤ A i) → wd u' (A i + aLen) = wd u (A i + aLen) := fun {u u' i a} K Fu ci ap => by
    have ai := acct_in W ci
    have := W.walk.apart i 0 ci (by omega)
    simp only [span, aData, growth] at this
    exact K.wd Fu (by omega) (off_three (by omega) (by omega) (by omega))
  have pairs : ∀ i a, i ∈ homeKs c → i < c → a ∈ homeKs c → a < c → who a = a → who i ≠ a → A i + 10328 ≤ A a ∨ A a + 10328 ≤ A i := fun i a hi ci ha ca ea e => by
    obtain ⟨f1, f2, f3⟩ := q.first i hi
    have : who i < c := by rcases hw with rfl | rfl <;> simp only [id, keyToo] <;> first | exact ci | (split <;> omega)
    rw [f3]; exact ne _ _ f1 ha f2 ea e this ca
  have w3a : ∀ a, 2 ≤ a → a ≠ 3 → who 3 ≠ a := fun a h h' => by rcases (who_ok hw).2.1 with e | e <;> omega
  have fromLen : ∀ {u : GuestMem} {i : Nat}, i < c → wd u (A i + aLen) = wd g (A i + aLen) → aData + ((wd u (A i + aLen)).getD 0).toNat ≤ extOf L (i + 1) := fun {u i} ci e => by
    rw [e]; exact lens_of (Ks := [i]) F W (.refl F) (by simpa using ci) i (by simp)
  have four : ∀ i ∈ Ks4, i < 5 ∧ (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4) := by decide
  have w4 : ∀ i ∈ Ks4, ∀ a, 2 ≤ a → a ≠ 3 → a ≠ 4 → who i ≠ a := fun i hi a h1 h2 h3 => by
    rcases (four i hi).2 with rfl | rfl | rfl | rfl
    · rw [wi 0 (by decide) (by decide)]; omega
    · rw [wi 1 (by decide) (by decide)]; omega
    · exact w3a a h1 h2
    · rw [wi 4 (by decide) (by decide)]; omega
  have l4 : ∀ i ∈ Ks4, wd m4 (A i + aLen) = wd g (A i + aLen) := fun i hi => by
    have := (four i hi).1
    have ai := acct_in W (i := i) (by omega)
    rw [len_step K4 K3.flat (by omega) (pairs i 2 (f5 this) (by omega) (f5 (by decide)) (by omega) (wi 2 (by decide) (by decide)) (w4 i hi 2 (by decide) (by decide) (by decide))), w3 (by omega) (by omega)]
  -- What is left to say: the lamports, once the instances' records are written.
  have last : ∀ {ds : List (Nat × Nat × Nat)}, Flat m6 → Roomy 32768 m6 → (∀ x ∈ noteWs who, wd m6 x.1 = some (x.2.val ⟨baseOf A D l, fun _ => 0, fun _ => 0, g⟩)) → Held P rent m6 (A 1) → wd m6 zLamports = some x → (∀ i ∈ Ks4, wd m6 (A i + aLen) = wd g (A i + aLen)) →
      TagSame g m6 → Lies turbo Q (homeKey g A) P.v.went (dg4 xr) x.toNat ds → (∀ d ∈ ds, out P.v.escaped d.1 + d.2.1 ≤ d.2.2) → Runs S statements (portsT dp) m4 m6 → (∀ j, j < 2048 → bitOf m6 (A 2 + (aData + 8)) j = bitOf m4 (A 2 + (aData + 8)) j) →
      (∀ e ∈ ds, e.1 = slotOf (homeKey g A) ∨ KeyAt Q P.v.root e.1) →
      ((dp = 0 ∧ ∀ e ∈ ds, e.1 = slotOf (homeKey g A)) ∨ (1 ≤ dp ∧ ∃ i, i < 2 ^ 32 ∧ KeyAt Q P.v.root i ∧ Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQWENT1", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 4 (.ofNat i)] (dgOf g (.ofNat (A 7 + aKey))) ∧
        (∀ sh n, WentIs (homePort P (ds.map fun d => (d.1, d.2.1)) sh n) m6 (A 7) i) ∧ ∀ e ∈ ds, e.1 = slotOf (homeKey g A) ∨ e.1 = i)) →
      ∃ x ds sh, Acts turbo Q N vault now P [(homeKey g A, x)] (homePort P ds sh x) ∧ Held (homePort P ds sh x) rent g' (A 1) ∧ TagSame g g' ∧ Shown (homePort P ds sh x) ∧ Homed Q S P (homePort P ds sh x) g g' c A D l (slotOf (homeKey g A)) ds := by
    intro ds F6 R6 n6 h6 z6 l6 t6 lies fits ports bits6 kinds_ way
    have q4 : SameOf Ks4 A who := q.sub (fun i hi => f5 (four i hi).1) fun i hi => ⟨rfl, by
      have : ∀ i ∈ Ks4, id i ∈ Ks4 ∧ keyToo i ∈ Ks4 := by decide
      rcases hw with rfl | rfl; exact (this i hi).1; exact (this i hi).2⟩
    obtain ⟨within, rich, t7, held⟩ := draw_ok T Y F W c7 F6 R6 hw q4 (fun i hi => fromLen (by have := (four i hi).1; omega) (l6 i hi)) n6 h6 kp z6 r5
    have frozen : P.v.frozen = true := by
      have := froz _ hV.frozen
      cases y : P.v.frozen with
      | true => rfl
      | false => rw [y] at this; exact absurd (show (0 : UInt64) = 1 from this) (by decide)
    refine ⟨x.toNat, ds.map (fun d => (d.1, d.2.1)), ds.tail.map (fun d => (d.1, placeBelow (slotOf (homeKey g A)))), ?_, held _ _ (by rw [← lies.sum]; simp [Function.comp_def]), t6.trans t7, fun e he => ?_, ?_⟩
    rotate_left
    · have own : slotOf (homeKey g A) ∈ ds.map (·.1) := Lies.own lies
      have more : ∀ p, p ∈ ds.map (·.1) ∨ p ∈ placed P.v → p ∈ placed (homePort P (ds.map fun d => (d.1, d.2.1)) (ds.tail.map fun d => (d.1, placeBelow (slotOf (homeKey g A)))) x.toNat).v := fun p h => by
        show p ∈ ((ds.map fun d => (d.1, d.2.1)) ++ P.v.escaped).map (·.1)
        rw [List.map_append, List.map_map]; exact List.mem_append.2 h
      rcases List.mem_append.1 he with he | he
      · obtain ⟨d, -, rfl⟩ := List.mem_map.1 he
        exact ⟨_, sk, rfl, more _ (.inl own)⟩
      · obtain ⟨p, hp, ep, there⟩ := sho e he
        exact ⟨p, hp, ep, more _ (.inr there)⟩
    · obtain ⟨W7, K7, off7⟩ := draw_frame T Y F W c7 F6 hw q4 (fun i hi => fromLen (by have := (four i hi).1; omega) (l6 i hi)) n6 r5
      have none4 : ∀ a, a ∈ homeKs c → a < c → who a = a → 2 ≤ a → a ≠ 3 → a ≠ 4 → ∀ k ∈ Ks4, A a ≠ A k := fun a ha ca ea h1 h2 h3 k hk e => by
        have := pairs k a (f5 (four k hk).1) (by have := (four k hk).1; omega) ha ca ea (w4 k hk a h1 h2 h3)
        omega
      have own : slotOf (homeKey g A) ∈ ds.map (·.1) := Lies.own lies
      refine ⟨frozen, plain, der2, fun j hj => ?_, dp, d2, dc, ?_, ?_⟩
      · rw [bit_off K7 (by omega) (off7 2 (by omega) (none4 2 (f5 (by decide)) (by omega) (wi 2 (by decide) (by decide)) (by decide) (by decide) (by decide)) _ _ (by omega) (by omega)), bits6 j hj, bits4 j hj]
        show _ ↔ _ ∈ ((ds.map fun d => (d.1, d.2.1)) ++ P.v.escaped).map (·.1) ∧ ¬ KeyAt Q P.v.root _
        rw [List.map_append, List.map_map, List.mem_append]
        constructor
        · rintro (h | h)
          · exact ⟨.inr h.1, h.2⟩
          · rw [h, split_]; exact ⟨.inl own, plain⟩
        · rintro ⟨h | h, nk⟩
          · obtain ⟨d, hd, e⟩ := List.mem_map.1 h
            have e : d.1 = _ := e
            rcases kinds_ d hd with e' | key
            · right; omega
            · exact absurd (e ▸ key) nk
          · exact .inl ⟨h, nk⟩
      · exact r1.join (rf.join (r3.join (r41.join (ports.join r5))))
      · refine way.imp (fun ⟨e, h⟩ => ⟨e, fun d hd => ?_⟩) fun ⟨h1, i, hi, key, der, wi_, h⟩ => ⟨h1, i, hi, key, der, ?_, fun d hd => ?_⟩
        · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd; exact h d' hd'
        · have k7 : ∀ o, o + 8 ≤ 10328 → wd g' (A 7 + o) = wd m6 (A 7 + o) := fun o ho => K7.wd F6 (by have := acct_in W (i := 7) (by omega); omega)
            (off7 7 (by omega) (none4 7 (homeKs_7 (by omega)) (by omega) w7.1 (by decide) (by decide) (by decide)) _ _ (by omega) (by omega))
          have w_ := wi_ (ds.tail.map (fun d => (d.1, placeBelow (slotOf (homeKey g A))))) x.toNat
          refine ⟨fun y hy => w_.paid y ((k7 _ (by decide)).symm.trans hy), fun y hy => ?_⟩
          obtain ⟨z1, z2⟩ := w_.legs y ((k7 _ (by decide)).symm.trans hy)
          refine ⟨z1, fun nz c => (z2 nz c).trans (dg4At_words fun j hj => ?_)⟩
          rw [Nat.add_assoc]; exact (k7 _ (by have : wStands = 112 := rfl; omega)).symm
        · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd; exact h d' hd'
    rw [er] at lies
    exact .rest P _ _ (.home P.v _ _ ds frozen lies once (fun d _ => sho.new sk once) fits within rich) rfl rfl rfl
  have t4 : TagSame g m4 := N3.tag.trans N4.tag
  have R4 := R3.keeps K4
  obtain ⟨n1, u1, m5, e5, r6⟩ := r42.cons
  obtain ⟨n2, u2, e6⟩ := r6.single
  have test : ∀ {u : GuestMem} {k : Nat} {b : Bool}, wd u zDepth = some (.ofNat dp) → k < 3 → (Kit.lt (at_ zDepth) (lit k)).val u = some b → b = decide (dp < k) := fun {u k b} hz hk h => by
    simp only [Kit.lt, Test.val, at_val, hz, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    cases hy
    have : (UInt64.ofNat dp < UInt64.ofNat k) ↔ dp < k := by rw [UInt64.lt_iff_toNat_lt, lit_toNat (by omega), lit_toNat (by omega)]
    simp only [evalJcc64, this]
  have o0 : out P.v.escaped (slotOf (homeKey g A)) = 0 := out_none once
  rcases unless_ok e5 with ⟨t, e⟩ | ⟨t, e5⟩
  · -- No instance on the way.
    have d1 : dp = 0 := by have := of_decide_eq_true (test (k := 1) zd4 (by decide) t).symm; omega
    rw [e] at e6
    rcases unless_ok e6 with ⟨-, e⟩ | ⟨t', -⟩
    · rcases fd with ⟨-, lies⟩ | ⟨d1', -⟩
      · refine last (by rw [e]; exact K4.flat) (by rw [e]; exact R4) (by rw [e]; exact N4.notes) (by rw [e]; exact hV4) (by rw [e]; exact zl4) (by rw [e]; exact l4) (by rw [e]; exact t4) (lies _) (fun d hd => ?_) (by rw [d1]; exact e) (fun j hj => by rw [e]) (fun d hd => .inl (by cases List.mem_singleton.1 hd; rfl)) (.inl ⟨d1, fun d hd => by cases List.mem_singleton.1 hd; rfl⟩)
        cases List.mem_singleton.1 hd; simp only [o0]; omega
      · omega
    · have := of_decide_eq_false (test (k := 2) zd4 (by decide) t').symm; omega
  have d1 := of_decide_eq_false (test (k := 1) zd4 (by decide) t).symm
  rcases fd with ⟨z, -⟩ | ⟨-, x0, pl, held, am, cm, next, b0, b1, b2, pl32, sd, lies⟩
  · omega
  -- What left the first.
  have c8 : 8 ≤ c := by omega
  have m7 := homeKs_7 c8
  have a7 := acct_in W (i := 7) (by omega)
  have p72 := ne 7 2 m7 (f5 (by decide)) w7.1 (wi 2 (by decide) (by decide)) (by decide) (by omega) (by omega)
  have p70 := ne 7 0 m7 (f5 (by decide)) w7.1 (wi 0 (by decide) (by decide)) (by decide) (by omega) (by omega)
  have p17 := ne 1 7 (f5 (by decide)) m7 (wi 1 (by decide) (by decide)) w7.1 (by decide) (by omega) (by omega)
  have b4 : ∀ p ∈ counted_, wd m4 p = wd m2 p := fun p hp => (N4.words p (List.mem_append_left _ hp)).trans (cwz p hp)
  have q7 : SameOf [0, 1, 7] A id := q.sub (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl; exact f5 (by decide); exact f5 (by decide); exact m7) fun i hi => ⟨by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl; exact wi 0 (by decide) (by decide); exact wi 1 (by decide) (by decide); exact w7.1, hi⟩
  have l47 : wd m4 (A 7 + aLen) = wd g (A 7 + aLen) := by rw [len_step K4 K3.flat (by omega) p72, w3 (by omega) (by omega)]
  have Gf : ∀ {p : Nat}, input ≤ p → p < 2 ^ 41 → (p + 8 ≤ A 2 + 40 ∨ A 2 + 10328 ≤ p) → (p + 8 ≤ A 0 + 72 ∨ A 0 + 80 ≤ p) → wd m4 p = wd g p := fun h1 h2 h3 h4 => by
    rw [K4.wd K3.flat (by omega) (off_three h1 h3 h4), w3 h1 (by omega)]
  obtain ⟨K5, N5, port5⟩ := port_ok T Y F W (.inl rfl) (by omega) K4.flat R4 hw q7 (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact fromLen (by omega) (l4 0 (by decide))
      · exact fromLen (by omega) (l4 1 (by decide))
      · exact fromLen (by omega) l47) (rdk ((K3.mono (W' := [(heap, 32768)] ++ recW (A 2) (A 0)) fun w hw => List.mem_append_left _ hw).trans (K4.mono fun w hw => List.mem_append_right _ hw))) N4.notes
    (by rw [show table + 56 + 8 * 0 = table + 56 from rfl, N4.words (table + 56) (by simp [tableAt]), t3 (table + 56) (by simp [tableAt])]; exact W.walk.table 7 (by omega))
    (fun _ => (b4 zBelow (by simp [counted_])).trans b0) (fun _ => (b4 (zBelow + 40) (by simp [counted_])).trans b2) (fun _ => (b4 (zBelow + 32) (by simp [counted_])).trans b1) (Runs.one e5)
  have after5 := port_after T Y F W c8 K4.flat R4 hw q7 (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact fromLen (by omega) (l4 0 (by decide))
      · exact fromLen (by omega) (l4 1 (by decide))
      · exact fromLen (by omega) l47) (rdk ((K3.mono (W' := [(heap, 32768)] ++ recW (A 2) (A 0)) fun w hw => List.mem_append_left _ hw).trans (K4.mono fun w hw => List.mem_append_right _ hw))) N4.notes
    (by rw [N4.words (table + 56) (by simp [tableAt]), t3 (table + 56) (by simp [tableAt])]; exact W.walk.table 7 (by omega))
    ((b4 (zBelow + 40) (by simp [counted_])).trans b2) (Runs.one e5)
  have K5 : Keeps (recW (A 7) (A 0)) m4 m5 := K5
  obtain ⟨⟨der, own⟩, le0, paid⟩ := port5 rfl
  have cw : wPaid = 96 := rfl
  have cg : wLegs = 104 := rfl
  have cs : wStands = 112 := rfl
  have own4 : (OwnedAt m4 (A 7) (D + l) ↔ OwnedAt g (A 7) (D + l)) ∧ ((∀ j, j < 4 → wd m4 (A 7 + (aOwner + 8 * j)) = some 0) ↔ ∀ j, j < 4 → wd g (A 7 + (aOwner + 8 * j)) = some 0) :=
    ⟨forall_congr' fun j => forall_congr' fun hj => by rw [Gf (by omega) (by omega) (by omega) (by omega), Gf (by omega) (by omega) (by omega) (by omega)], forall_congr' fun j => forall_congr' fun hj => by
      rw [Gf (by omega) (by omega) (by omega) (by omega)]⟩
  have dg4_ : ∀ {p : Nat}, input ≤ p → p < 2 ^ 40 → (p + 32 ≤ A 2 + 40 ∨ A 2 + 10328 ≤ p) → (p + 32 ≤ A 0 + 72 ∨ A 0 + 80 ≤ p) → dgOf m4 (.ofNat p) = dgOf g (.ofNat p) := fun h1 h2 h3 h4 => by
    rw [K4.dg (by rw [lit_toNat (by omega)]; exact off_three h1 h3 h4) (by rw [lit_toNat (by omega)]; omega), dg3 h1 (by omega)]
  rw [dg4_ (by omega) (by omega) (by omega) (by omega), dg4_ (by omega) (by omega) (by omega) (by omega), dg4_ (by omega) (by omega) (by omega) (by omega), ← UInt64.ofNat_toNat (x := pl)] at der
  have keyed : KeyAt Q P.v.root pl.toNat := by rw [← er]; exact Lies.keyed (lies [(pl.toNat, next)] (by simp [stand]))
  obtain ⟨g1, g2⟩ := fit.went c8 _ pl32 der
  have g2 := fun z => g2 z keyed
  have own := own.imp own4.1.1 own4.2.1
  -- Its state is where it stands, and what comes out of it is within what is held for it.
  have st : stand P.v.went pl.toNat cm = next := by
    rcases sd with ⟨rfl, z⟩ | ⟨e, o, y, y1, y2⟩
    · rcases own with o | o
      · exact ((g1 o).legs _ (z o)).1 rfl _
      · exact (g2 o).2 _
    · rw [((g1 o).legs _ y1).2 y2, e]
  have fit7 : out P.v.escaped pl.toNat + am.toNat ≤ held.toNat := by
    rcases paid with z | ⟨y, y1, y2⟩
    · rw [(g2 (own4.2.1 z)).1, Nat.zero_add]; exact UInt64.le_iff_toNat_le.1 le0
    · rcases own with o | o
      · rw [Gf (by omega) (by omega) (by omega) (by omega)] at y1
        rw [← (g1 o).paid y y1]; exact y2
      · rw [(g2 o).1, Nat.zero_add]; exact UInt64.le_iff_toNat_le.1 le0
  have fits : ∀ d ∈ [(slotOf (homeKey g A), x0.toNat, x0.toNat), (pl.toNat, am.toNat, held.toNat)], out P.v.escaped d.1 + d.2.1 ≤ d.2.2 := fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp only [o0]; omega
    · exact fit7
  have far : slotOf (homeKey g A) ≠ pl.toNat := fun e => plain (e ▸ keyed)
  have went5 : ∀ sh n, WentIs (homePort P [(slotOf (homeKey g A), x0.toNat), (pl.toNat, am.toNat)] sh n) m5 (A 7) pl.toNat := fun sh n => by
    have o7 : out ((slotOf (homeKey g A), x0.toNat) :: (pl.toNat, am.toNat) :: P.v.escaped) pl.toNat = am.toNat + out P.v.escaped pl.toNat := by simp [out, far]
    have small := held.toNat_lt
    have ca : wShown = 144 := rfl
    rcases after5 with ⟨o, ⟨y, y1, y2⟩, k⟩ | ⟨z, y1, y2⟩
    · have o := own4.1.1 o
      rw [Gf (by omega) (by omega) (by omega) (by omega)] at y1
      have ey := (g1 o).paid y y1
      have kg : ∀ o, wLegs ≤ o → o + 8 ≤ wShown → wd m5 (A 7 + o) = wd g (A 7 + o) := fun o h1 h2 => (k o h1 h2).trans (Gf (by omega) (by omega) (by omega) (by omega))
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · rw [y2] at hv; cases hv
        refine Eq.trans ?_ o7.symm
        rw [UInt64.toNat_add, ey]; omega
      · obtain ⟨z1, z2⟩ := (g1 o).legs v ((kg wLegs (by omega) (by omega)).symm.trans hv)
        refine ⟨z1, fun nz c => (z2 nz c).trans (dg4At_words fun j hj => ?_)⟩
        rw [Nat.add_assoc]; exact (kg _ (by omega) (by omega)).symm
    · have z := g2 (own4.2.1 z)
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · rw [y1] at hv; cases hv
        refine Eq.trans ?_ o7.symm
        rw [z.1]; rfl
      · rw [y2] at hv; cases hv
        exact ⟨fun _ => z.2, fun nz => absurd rfl nz⟩
  have bits5 : ∀ j, j < 2048 → bitOf m5 (A 2 + (aData + 8)) j = bitOf m4 (A 2 + (aData + 8)) j := fun j hj => bit_off K5 (by omega) (off_three (by omega) (by omega) (by omega))
  have kinds2 : ∀ e ∈ [(slotOf (homeKey g A), x0.toNat, x0.toNat), (pl.toNat, am.toNat, held.toNat)], e.1 = slotOf (homeKey g A) ∨ e.1 = pl.toNat := fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl; exact .inl rfl; exact .inr rfl
  have kinds3 : ∀ e ∈ [(slotOf (homeKey g A), x0.toNat, x0.toNat), (pl.toNat, am.toNat, held.toNat)], e.1 = slotOf (homeKey g A) ∨ KeyAt Q P.v.root e.1 := fun e he => (kinds2 e he).imp id fun h => by rw [h]; exact keyed
  have hV5 : Held P rent m5 (A 1) := hV4.kept K5 K4.flat (by omega) fun w hw' => by
    simp only [recW, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> simp only <;> omega
  have l5 : ∀ i ∈ Ks4, wd m5 (A i + aLen) = wd g (A i + aLen) := fun i hi => by
    have := (four i hi).1
    rw [len_step (a := 7) K5 K4.flat (by omega) (pairs i 7 (f5 this) (by omega) m7 (by omega) w7.1 (w4 i hi 7 (by decide) (by decide) (by decide))), l4 i hi]
  have b5 : ∀ p ∈ counted_, wd m5 p = wd m4 p := fun p hp => N5.words p (List.mem_append_left _ hp)
  have zd5 := (b5 zDepth (by simp [counted_])).trans zd4
  have zl5 := (b5 zLamports (by simp [counted_])).trans zl4
  have R5 := R4.keeps K5
  rcases unless_ok e6 with ⟨t', e⟩ | ⟨t', e6⟩
  · have d1' : dp = 1 := by have := of_decide_eq_true (test (k := 2) zd5 (by decide) t').symm; omega
    exact last (by rw [e]; exact K5.flat) (by rw [e]; exact R5) (by rw [e]; exact N5.notes) (by rw [e]; exact hV5) (by rw [e]; exact zl5) (by rw [e]; exact l5) (by rw [e]; exact t4.trans N5.tag) (lies _ st) fits (by rw [d1', e]; exact Runs.one e5) (by rw [e]; exact bits5) kinds3
      (.inr ⟨by omega, _, pl32, keyed, der, by rw [e]; exact went5, kinds2⟩)
  -- What left the second is counted by its name, which is no account of the vault's ledger.
  have d2' := of_decide_eq_false (test (k := 2) zd5 (by decide) t').symm
  have c9 : 9 ≤ c := by omega
  have m8 := homeKs_8 c9
  have a8 := acct_in W (i := 8) (by omega)
  have p82 := ne 8 2 m8 (f5 (by decide)) w7.2 (wi 2 (by decide) (by decide)) (by decide) (by omega) (by omega)
  have p87 := ne 8 7 m8 m7 w7.2 w7.1 (by decide) (by omega) (by omega)
  have p18 := ne 1 8 (f5 (by decide)) m8 (wi 1 (by decide) (by decide)) w7.2 (by decide) (by omega) (by omega)
  have q8 : SameOf [0, 1, 8] A id := q.sub (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl; exact f5 (by decide); exact f5 (by decide); exact m8) fun i hi => ⟨by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl; exact wi 0 (by decide) (by decide); exact wi 1 (by decide) (by decide); exact w7.2, hi⟩
  have l58 : wd m5 (A 8 + aLen) = wd g (A 8 + aLen) := by
    rw [len_step (a := 7) K5 K4.flat (by omega) p87, len_step (a := 2) K4 K3.flat (by omega) p82, w3 (by omega) (by omega)]
  have G5 : ∀ p, input ≤ p → p + 8 ≤ D + l + 32 → ∃ x, wd m5 p = some x := fun p h1 h2 => (((G.keeps K3).keeps K4).keeps K5).load K5.flat (w := .b8) h1 (by simp only [size]; omega)
  obtain ⟨K6, N6, -⟩ := port_ok (pl := 0) (am := 0) (held := 0) T Y F W (.inr rfl) (by omega) K5.flat R5 hw q8 (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact fromLen (by omega) (l5 0 (by decide))
      · exact fromLen (by omega) (l5 1 (by decide))
      · exact fromLen (by omega) l58) G5 N5.notes
    (by rw [show table + 56 + 8 * 1 = table + 64 from rfl, N5.words (table + 64) (by simp), N4.words (table + 64) (by simp [tableAt]), t3 (table + 64) (by simp [tableAt])]; exact W.walk.table 8 (by omega))
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (Runs.one e6)
  have K6 : Keeps (recW (A 8) (A 0)) m5 m6 := K6
  refine last K6.flat (R5.keeps K6) N6.notes (hV5.kept K6 K5.flat (by omega) fun w hw' => ?_) ((N6.words zLamports (by simp [counted_])).trans zl5) (fun i hi => ?_) ((t4.trans N5.tag).trans N6.tag) (lies _ st) fits (by rw [show dp = 2 by omega]; exact Runs.join (a := [port 0]) (b := [port 1]) (Runs.one e5) (Runs.one e6))
    (fun j hj => (bit_off K6 (by omega) (off_three (by omega) (by omega) (by omega))).trans (bits5 j hj)) kinds3 (.inr ⟨by omega, _, pl32, keyed, der, fun sh n => ?_, kinds2⟩)
  · simp only [recW, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> simp only <;> omega
  · have := (four i hi).1
    rw [len_step (a := 8) K6 K5.flat (by omega) (pairs i 8 (f5 this) (by omega) m8 (by omega) w7.2 (w4 i hi 8 (by decide) (by decide) (by decide))), l5 i hi]
  · have k6 : ∀ o, o + 8 ≤ 10328 → wd m6 (A 7 + o) = wd m5 (A 7 + o) := fun o ho => K6.wd K5.flat (by omega) (off_three (by omega) (by omega) (by omega))
    refine ⟨fun y hy => (went5 sh n).paid y ((k6 _ (by decide)).symm.trans hy), fun y hy => ?_⟩
    obtain ⟨z1, z2⟩ := (went5 sh n).legs y ((k6 _ (by decide)).symm.trans hy)
    refine ⟨z1, fun nz c => (z2 nz c).trans (dg4At_words fun j hj => ?_)⟩
    rw [Nat.add_assoc]; exact (k6 _ (by omega)).symm
end

#assert_std_axioms home_acts
end SolanaLift.Vault.Crossing
