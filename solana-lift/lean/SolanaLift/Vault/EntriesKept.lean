-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.RecordsKept

/-!
# An entry's record, made

Six instructions send the vault an entry and make its record: a deposit, a message, one that is sealed, an order's fill, and an account that crosses, in one step or two. `made_entry` reads off the last
state of such a run that the new account is the record of the port's new entry: at the address of its number, with who has it back, its lamports, the sum up to it and the slot that it is counted from.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

/-- The size of a new record is at least an entry's: that, or so much more than something that is no large number. -/
def longEnough (fs : List (List Fact)) : Option V → Bool
  | some (.lit n) => decide (depositLen ≤ n.toNat)
  | some (.bin .add x (.lit n)) => decide (n.toNat = depositLen) && (match x.most fs 6 with | some m => decide (m ≤ 2 ^ 32) | none => false)
  | some (.bin .add (.lit n) x) => decide (n.toNat = depositLen) && (match x.most fs 6 with | some m => decide (m ≤ 2 ^ 32) | none => false)
  | _ => false

/-- The account in place `r` was made in this run, by the event `e`, under this program and at the address of `SSQDEPST`, the vault in place `v` and the vault's number of entries. -/
def madeBy (v r : Nat) (e : Ev) (o : Trail) : Bool :=
  let h (p : Nat) (u : V) : Bool := Sym.look .b8 0 (p - heap) e.cells = some u
  (match e.act with
    | .create p t k n => t = r && k = 3 && e.notes = createNotes p r && decide (depositLen ≤ n ∧ n < 2 ^ 32)
    | .grow p t k _ => t = r && k = 3 && e.notes = createNotes p r && longEnough o.at_.sym.facts (Sym.look .b8 0 (cLen - heap) e.cells)
    | _ => false) &&
  h slices (.lit (.ofNat (nameAt 0))) && h (slices + 8) (.lit 8) && h (nameAt 0) (.lit (Kit.word "SSQDEPST")) && h (slices + 16) (.ptr v aKey) && h (slices + 24) (.lit 32) && h (slices + 32) (.lit (.ofNat eIndex)) &&
  h (slices + 40) (.lit 8) && h eIndex (was v vDeposits) &&
  (List.range 4).all (fun j => Sym.look .b8 v (aKey + 8 * j) e.cells = some (.old .b8 v (aKey + 8 * j)) && Sym.look .b8 r (aKey + 8 * j) e.cells = some (.old .b8 r (aKey + 8 * j)) &&
    Sym.look .b8 rProg (8 * j) e.cells = some (.old .b8 rProg (8 * j)) && Sym.look .b8 r (aOwner + 8 * j) o.at_.sym.cells = some (.new (e.given + 3 + j))) &&
  Sym.look .b8 r aLen o.at_.sym.cells = some (.new (e.given + 2))

/-- And has the words of the entry that the vault, in place `v`, was sent. -/
def entryWords (v r : Nat) (o : Trail) : Bool :=
  let l (q p : Nat) : Option V := Sym.look .b8 q (aData + p) o.at_.sym.cells
  l r 0 = some (.lit (Kit.word "SSQDEPST")) && l r dIndex = some (was v vDeposits) && ([⟨.eq, .old .b1 v (aData + vFrozen), .lit 0, true⟩] : List Fact) ∈ o.at_.sym.facts &&
  (match l r dAmount with
    | some a => l r dSum = some (.bin .add (was v vDeposited) a) && l v vDeposited = some (.bin .add (was v vDeposited) a)
    | none => false) &&
  o.evs.any fun e => e.act = .count v && e.notes = countNotes v && l r dSlot = some (.new e.given) && Sym.look .b8 v (aData + vNext) e.cells = some (was v vNext)

def madeEntry (v r : Nat) (o : Trail) : Bool := entryWords v r o && o.evs.any fun e => madeBy v r e o

section
variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat} {ε : Env} {U : List Nat} {P : Port} {Bs : List (List Exit)}

theorem made_entry (T : Tidy' S) (W : Whole g D l) (B : Began g0 g c A L D l) {o : Trail} (H : Holds ε U o.at_.sym g') (e0 : ε.g0 = g) (eb : ε.base = baseOf A D l) (h0 : 0 ∈ U) (hP : rProg ∈ U) (evs : ∀ e ∈ o.evs, e.holds S ε U)
    {v r : Nat} (hv : v < c) (hr : r < c) (uv : v + 1 ∈ U) (ur : r + 1 ∈ U) (h : madeEntry (v + 1) (r + 1) o = true) {rent rent' : Nat} (hV : Held P rent g (A v)) (kp : Kept' P.v) (ts : P.sent.length = P.v.deposits.length)
    {n now : Nat} (clk : Tells S now) {back : Dg} (hb : back = dgOf g' (.ofNat (A r + (aData + dBack)))) (hV' : Held (P.sends back n now) rent' g' (A v)) :
    At S (progOf g D l) (keyOf_ g A v) .entry P.v.deposits.length (keyOf_ g A r) ∧ (Acc.mk g' (A r)).own (progOf g D l) ∧ (Acc.mk g' (A r)).w 0 = some (Kit.word "SSQDEPST") ∧
      EntryRec (P.sends back n now) ⟨g', A r⟩ P.v.deposits.length := by
  have few := B.walked.few
  have sv := B.small hv; have sr := B.small hr
  have R : Roomy 32768 ε.g0 := by rw [e0]; obtain ⟨y, hy⟩ := W.heap; exact roomy_of B.flat (o := 32760) (by decide) hy
  have bs : ∀ {i}, i < c → ε.base (i + 1) = A i := fun {i} hi => by rw [eb]; exact base_acct (by omega)
  have bp : ε.base rProg = D + l := by rw [eb]; rfl
  have rm : ∀ {i}, i < c → room (i + 1) = 10328 := fun {i} hi => by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have at1 : ∀ {i p}, i < c → ε.at_ (i + 1) p = .ofNat (A i + p) := fun {i p} hi => congrArg (fun a => UInt64.ofNat (a + p)) (bs hi)
  have atp : ∀ {p}, ε.at_ rProg p = .ofNat (D + l + p) := fun {p} => congrArg (fun a => UInt64.ofNat (a + p)) bp
  -- A word of an account after a run, or on the way.
  have word : ∀ {s : Sym} {m : GuestMem} {i p : Nat} {u : V}, Holds ε U s m → i < c → i + 1 ∈ U → p + 8 ≤ 10328 → Sym.look .b8 (i + 1) p s.cells = some u → wd m (A i + p) = some (u.val ε) := fun {s m i p u} H hi hu hp hl => by
    obtain ⟨x, hx⟩ := W.there B hi (o := p) hp
    have := H.field hu (by rw [rm hi]; exact hp) hl (y := x) (by rw [e0, at1 hi]; exact hx)
    rwa [at1 hi] at this
  have old : ∀ {i p : Nat} {x : UInt64}, i < c → wd g (A i + p) = some x → (V.old .b8 (i + 1) p).val ε = x := fun hi hx => by
    show (ε.g0.load _ (ε.at_ _ _)).getD 0 = _; rw [e0, at1 hi, show g.load .b8 _ = _ from hx]; rfl
  simp only [madeEntry, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨w, e, he, mb⟩ := h
  obtain ⟨dv, d1, d2⟩ := hV.made
  have vd : (was (v + 1) vDeposits).val ε = .ofNat P.v.deposits.length := by rw [show (was (v + 1) vDeposits).val ε = dv from old hv d1, ← d2, UInt64.ofNat_toNat]
  have small : P.v.deposits.length < 2 ^ 64 := by rw [← d2]; exact dv.toNat_lt
  -- How it was made.
  obtain ⟨ge, me, He, does, gave⟩ := evs e he
  simp only [madeBy, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at mb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨act, s0⟩, s1⟩, nm⟩, s2⟩, s3⟩, s4⟩, s5⟩, ix⟩, keys⟩, len⟩ := mb
  have hw : ∀ {p : Nat} {u : V}, heap ≤ p → p + 8 ≤ heap + 32768 → Sym.look .b8 0 (p - heap) e.cells = some u → wd ge p = some (u.val ε) := fun a b hl => He.heap_word h0 R (Nat.le_refl _) a b hl
  obtain ⟨p, sz, cr, szw, nts⟩ : ∃ p sz, Created S (ε.base p) (ε.base (r + 1)) (ε.base rProg) 3 sz ge me ∧ (depositLen ≤ (UInt64.ofNat sz).toNat) ∧ e.notes = createNotes p (r + 1) := by
    have szok : longEnough o.at_.sym.facts (Sym.look .b8 0 (cLen - heap) e.cells) = true → ∃ x, wd ge cLen = some x ∧ depositLen ≤ x.toNat := fun big => by
      have dl : depositLen = 226 := rfl
      cases q : Sym.look .b8 0 (cLen - heap) e.cells with
      | none => rw [q] at big; cases big
      | some u =>
        refine ⟨_, hw (by decide) (by decide) q, ?_⟩
        rw [q] at big
        unfold longEnough at big
        split at big
        · rename_i e; cases e; exact of_decide_eq_true big
        · rename_i x n e; cases e
          simp only [Bool.and_eq_true, decide_eq_true_eq] at big
          obtain ⟨b1, b2⟩ := big
          split at b2
          · rename_i m hm
            have := V.most_ok H.flat0 H.facts _ _ _ hm
            have := of_decide_eq_true b2
            show _ ≤ (V.val ε x + n).toNat
            rw [UInt64.toNat_add]; omega
          · cases b2
        · rename_i n x _ e; cases e
          simp only [Bool.and_eq_true, decide_eq_true_eq] at big
          obtain ⟨b1, b2⟩ := big
          split at b2
          · rename_i m hm
            have := V.most_ok H.flat0 H.facts _ _ _ hm
            have := of_decide_eq_true b2
            show _ ≤ (n + V.val ε x).toNat
            rw [UInt64.toNat_add]; omega
          · cases b2
        · cases big
    cases ea : e.act with
    | create p t k n =>
      rw [ea] at act does
      simp only [Bool.and_eq_true, decide_eq_true_eq] at act
      obtain ⟨⟨⟨rfl, rfl⟩, nt⟩, z, z'⟩ := act
      exact ⟨p, n, does, by rw [lit_toNat (by omega)]; exact z, nt⟩
    | grow p t k n =>
      rw [ea] at act does
      simp only [Bool.and_eq_true, decide_eq_true_eq] at act
      obtain ⟨⟨⟨rfl, rfl⟩, nt⟩, z⟩ := act
      obtain ⟨sz, -, e1, cr⟩ := does
      obtain ⟨x, h1, h2⟩ := szok z
      rw [h1] at e1
      exact ⟨p, sz, cr, by rw [e1]; exact h2, nt⟩
    | permute | count | piece => rw [ea] at act; cases act
  have gv : ∀ {j i q : Nat} {x : UInt64}, i < c → (createNotes p (r + 1))[j]? = some (i + 1, q) → wd me (A i + q) = some x → ε.gave (e.given + j) = x := fun {j i q x} hi hj hx => by
    rw [gave j (i + 1) q (by rw [nts]; exact hj), at1 hi, show me.load .b8 _ = _ from hx]; rfl
  rw [bs hr, bp] at cr
  have own : ∀ j, j < 4 → ∃ x, wd g (D + l + 8 * j) = some x ∧ wd g' (A r + (aOwner + 8 * j)) = some x := fun j hj => by
    obtain ⟨x, hx⟩ := W.prog B hj
    have w1 := word H hr ur (by have : aOwner = 40 := rfl; omega) (keys j hj).2
    have pg : wd ge (D + l + 8 * j) = some x := by
      have := He.field (w := .b8) (r := rProg) hP (by show 8 * j + 8 ≤ 65536; omega) (keys j hj).1.2 (y := x) (by rw [e0, atp]; exact hx)
      rw [atp] at this
      exact this.trans (congrArg some (by show (ε.g0.load _ (ε.at_ _ _)).getD 0 = x; rw [e0, atp, show g.load .b8 _ = _ from hx]; rfl))
    have nw := cr.now.owner j hj
    rw [pg] at nw
    refine ⟨x, hx, w1.trans (congrArg some ?_)⟩
    show ε.gave (e.given + 3 + j) = x
    rw [Nat.add_assoc]
    exact gv hr (by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl) nw
  have ln : wd g' (A r + aLen) = some (.ofNat sz) := (word H hr ur (by decide) len).trans (congrArg some (gv (j := 2) hr rfl cr.now.len))
  have kee : ∀ {i}, i < c → i + 1 ∈ U → (∀ j, j < 4 → Sym.look .b8 (i + 1) (aKey + 8 * j) e.cells = some (.old .b8 (i + 1) (aKey + 8 * j))) → ∀ j, j < 4 → ∃ x, wd g (A i + (aKey + 8 * j)) = some x ∧ wd ge (A i + (aKey + 8 * j)) = some x := fun {i} hi hu hl j hj => by
    have k8 : aKey = 8 := rfl
    obtain ⟨x, hx⟩ := W.there B hi (o := aKey + 8 * j) (by have : aData + growth = 10328 := rfl; omega)
    exact ⟨x, hx, (word He hi hu (by omega) (hl j hj)).trans (congrArg some (old hi hx))⟩
  have same : ∀ {m m' : GuestMem} {a a' : Nat}, Flat m → Flat m' → (∀ j, j < 4 → ∃ x, wd m (a + 8 * j) = some x ∧ wd m' (a' + 8 * j) = some x) → dgOf m (.ofNat a) = dgOf m' (.ofNat a') := fun {m m' a a'} F F' h => by
    have : ∀ j, ∃ x, j < 4 → wd m (a + 8 * j) = some x ∧ wd m' (a' + 8 * j) = some x := fun j => by
      by_cases q : j < 4
      · obtain ⟨x, hx⟩ := h j q; exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun z => absurd z q⟩
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice this
    rw [dgOf_load F fun j hj => by rw [← UInt64.ofNat_add]; exact (hf j hj).1, dgOf_load F' fun j hj => by rw [← UInt64.ofNat_add]; exact (hf j hj).2]
  have kv := kee hv uv fun j hj => (keys j hj).1.1.1
  have kr := kee hr ur fun j hj => (keys j hj).1.1.2
  obtain ⟨u, call, ad⟩ := cr.address
  have a : At S (progOf g D l) (keyOf_ g A v) .entry P.v.deposits.length (keyOf_ g A r) := by
    refine ⟨by simpa [Kind.bound, Kind.bytes] using small, ?_⟩
    have Fu : Flat u := (T.tidy sysFindPda _ [(3, 32), (4, 1)] ge 0 u He.flat rfl call).flat
    have d := derived_at (S := S) He.flat (name := "SSQDEPST") (hw (by decide) (by decide) s0) (hw (by decide) (by decide) s1) ((hw (by decide) (by decide) s2).trans (congrArg some (at1 hv))) (hw (by decide) (by decide) s3)
      (hw (by decide) (by decide) s4) (hw (by decide) (by decide) s5) (hw (by decide) (by decide) nm) call
    have e1 : dgOf ge (.ofNat (D + l)) = progOf g D l := (same B.flat He.flat fun j hj => by
      obtain ⟨x, hx⟩ := W.prog B hj
      have := He.field (w := .b8) (r := rProg) hP (by show 8 * j + 8 ≤ 65536; omega) (keys j hj).1.2 (y := x) (by rw [e0, atp]; exact hx)
      rw [atp] at this
      exact ⟨x, hx, this.trans (congrArg some (by show (ε.g0.load _ (ε.at_ _ _)).getD 0 = x; rw [e0, atp, show g.load .b8 _ = _ from hx]; rfl))⟩).symm
    have e2 : dgOf ge (.ofNat (A v + aKey)) = keyOf_ g A v := (same B.flat He.flat fun j hj => by simpa only [Nat.add_assoc] using kv j hj).symm
    have e3 : dgOf u (.ofNat pdaAt) = keyOf_ g A r := (same B.flat Fu fun j hj => by
      obtain ⟨x, h1, h2⟩ := ad j hj
      obtain ⟨y, h3, h4⟩ := kr j hj
      cases (show some x = some y from h1.symm.trans h4)
      exact ⟨x, by simpa only [Nat.add_assoc] using h3, h2⟩).symm
    rw [e1, e2, e3, show ((V.lit 8).val ε).toNat = 8 from rfl, bytes_word, wAt_load He.flat (hw (by decide) (by decide) ix), vd] at d
    exact d
  -- What it says.
  simp only [entryWords, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at w
  obtain ⟨⟨⟨⟨w0, wi⟩, lv⟩, wa⟩, ec, hec, ⟨⟨c1, c2⟩, c3⟩, c4⟩ := w
  have ad' : aData = 88 := rfl
  have rd : ∀ {p : Nat} {u : V}, p + 8 ≤ 10240 → Sym.look .b8 (r + 1) (aData + p) o.at_.sym.cells = some u → (Acc.mk g' (A r)).w p = some (u.val ε) := fun hp hl => word H hr ur (by omega) hl
  have there : ∀ p, p + 8 ≤ 10240 → ∃ x, (Acc.mk g' (A r)).w p = some x := fun p hp => by
    obtain ⟨x, hx⟩ := W.there B hr (o := aData + p) (by have : aData + growth = 10328 := rfl; omega)
    exact H.frame.there H.flat0 (w := .b8) ⟨x, by rw [e0]; exact hx⟩
  cases qa : Sym.look .b8 (r + 1) (aData + dAmount) o.at_.sym.cells with
  | none => rw [qa] at wa; cases wa
  | some av =>
    rw [qa] at wa
    simp only [Bool.and_eq_true, decide_eq_true_eq] at wa
    obtain ⟨sv0, s1', s2'⟩ := hV.sum
    obtain ⟨sv1, s3', s4'⟩ := hV'.sum
    have vsum := word H hv uv (p := aData + vDeposited) (by decide) wa.2
    have e5 : (V.bin .add (was (v + 1) vDeposited) av).val ε = sv1 := Option.some.inj (vsum.symm.trans s3')
    have s4' : sv1.toNat = amt (P.v.deposits ++ [(back, n)]) := s4'
    have tot : amt (P.v.deposits ++ [(back, n)]) = amt P.v.deposits + n := by simp [amt]
    have amount : (av.val ε).toNat = n := by
      have : sv0 + av.val ε = sv1 := by rw [← e5]; show _ = V.val ε _ + V.val ε _; rw [show (was (v + 1) vDeposited).val ε = sv0 from old hv s1']
      have := congrArg UInt64.toNat this
      rw [UInt64.toNat_add] at this
      have := (av.val ε).toNat_lt; have := sv1.toNat_lt
      omega
    have live : P.v.frozen = false := by
      have f := H.fact lv
      have z := hV.frozen
      simp only [Fact.holds, evalJcc64, beq_iff_eq, V.val, e0, at1 hv] at f
      rw [z] at f
      cases q : P.v.frozen with
      | false => rfl
      | true => rw [q] at f; exact absurd (show (1 : UInt64) = 0 from f) (by decide)
    have ys : ∀ j, ∃ x, j < 4 → (Acc.mk g' (A r)).w (dBack + 8 * j) = some x := fun j => by
      by_cases q : j < 4
      · obtain ⟨x, hx⟩ := there (dBack + 8 * j) (by have : dBack = 114 := rfl; omega); exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun z => absurd z q⟩
    obtain ⟨y, hy⟩ := Classical.axiomOfChoice ys
    have eback : back = dg4 y := by
      rw [hb]; exact dgOf_load H.flat fun j hj => by
        rw [← UInt64.ofNat_add]
        have := hy j hj
        simpa only [Acc.w, dw, wd, Nat.add_assoc] using this
    refine ⟨a, ?_, rd (by decide) w0, ?_⟩
    · have ch : ∀ j, ∃ x, j < 4 → wd g (D + l + 8 * j) = some x ∧ wd g' (A r + (aOwner + 8 * j)) = some x := fun j => by
        by_cases q : j < 4
        · obtain ⟨x, hx⟩ := own j q; exact ⟨x, fun _ => hx⟩
        · exact ⟨0, fun z => absurd z q⟩
      obtain ⟨f, hf⟩ := Classical.axiomOfChoice ch
      exact ⟨f, fun j hj => (hf j hj).2, (dgOf_load B.flat fun j hj => by rw [← UInt64.ofNat_add]; exact (hf j hj).1).symm⟩
    · have last : (P.sends back n now).v.deposits[P.v.deposits.length]? = some (back, n) := by show (P.v.deposits ++ _)[_]? = _; simp
      refine ⟨?_, (rd (by decide) wi).trans (congrArg some vd), by show _ < (P.v.deposits ++ _).length; simp, ⟨y, n, by rw [← eback]; exact last, hy, _, rd (by decide) qa, amount⟩, ⟨sv1, (rd (by decide) wa.1).trans (congrArg some e5), ?_⟩, ?_, ?_⟩
      · show _ ≤ ((wd g' (A r + aLen)).getD 0).toNat; rw [ln]; exact szw
      · rw [s4']; show _ = amt ((P.v.deposits ++ [(back, n)]).take (P.v.deposits.length + 1)); rw [List.take_of_length_le (by simp)]
      · obtain ⟨gc, mc, Hc, dc, nc⟩ := evs ec hec
        rw [c1] at dc
        obtain ⟨t, nx, gp, f, yy, ⟨uc, k1, k2⟩, x1, -, ⟨f1, f2⟩, -, -⟩ := dc
        rw [bs hv] at x1
        obtain ⟨xn, xn1, xn2⟩ := hV.next
        have vn := word Hc hv uv (p := aData + vNext) (by decide) c4
        have : nx = xn := Option.some.inj (x1.symm.trans (vn.trans (congrArg some (old hv xn1))))
        subst this
        have tnow : t.toNat = now := clk _ ⟨_, _, _, k1, k2, rfl⟩
        have gf : ε.gave ec.given = f := by
          have := nc 0 0 (eFrom - heap) (by rw [c2]; rfl)
          rw [Nat.add_zero, show ε.at_ 0 (eFrom - heap) = .ofNat eFrom from congrArg UInt64.ofNat (by rw [H.lay.heap]; decide), show mc.load .b8 _ = _ from f1] at this
          exact this
        refine ⟨f, (rd (by decide) c3).trans (congrArg some gf), ?_⟩
        show (P.sent ++ [P.counts now])[P.v.deposits.length]? = _
        rw [← ts, f2, tnow, ← xn2 now]; simp
      · show _ ∉ P.v.reclaimed; rw [(kp.live live).1]; exact List.not_mem_nil

/-- An account that signs and has no data was given to this program, or to nobody else. -/
def handed (r : Nat) (o : Trail) : Bool := ([⟨.ne, .old .b1 r aSigner, .lit 0, true⟩] : List Fact) ∈ o.at_.sym.facts && bare r o && lenKept r o

/-- So it is at no address of a record's, and has no data still. -/
theorem handed_ok (B : Began g0 g c A L D l) {v : Nat} (st : Setting S Q g g' c A D l v) {o : Trail} (H : Holds ε U o.at_.sym g') {j : Nat} (p : Place ε U g A D l c j) (h : handed (j + 1) o = true) :
    (∀ {t : Kind} {n : Nat}, ¬ At S (progOf g D l) (keyOf_ g A v) t n (keyOf_ g A j)) ∧ Did S Tx (progOf g D l) (keyOf_ g A v) (keyOf_ g A j) ⟨g, A j⟩ ⟨g', A j⟩ := by
  simp only [handed, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨sg, br⟩, ln⟩ := h
  obtain ⟨x, hx⟩ := st.whole.there B p.lt (o := 0) (by decide)
  obtain ⟨s, hs⟩ : ∃ s, g.load .b1 (.ofNat (A j + aSigner)) = some s := by
    obtain ⟨y, hy⟩ := st.whole.input
    have := B.small p.lt
    exact load_below B.flat (q := D + l + 24) hy (by omega) (w := .b1) (by simp only [size, aSigner]; omega) (.inl (by omega))
  have f := H.fact sg
  simp only [Fact.holds, evalJcc64, V.val, p.start, p.at_, hs, Option.getD_some, bne_iff_ne] at f
  have z : (Acc.mk g (A j)).len = 0 := by
    have f := H.fact (of_decide_eq_true br)
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
    unfold Acc.len Acc.hw
    rw [p.old st.whole B (o := aLen) (by decide), f]; rfl
  exact ⟨st.signs j p.lt s hs f, .given ⟨s, hs, f⟩ ((lenKept_ok st.whole B H p ln).trans z)⟩

/-- What is asked of every state of a handler that sends: the vault, in place `v`, was sent something, and the account in place `r` is the entry's record, with the lamports that it was made with. An account may be handed over. -/
def sendSays (Ks : List Nat) (v r : Nat) (who : Nat → Nat) (o : Trail) : Bool :=
  isSent (who v + 1) o && madeEntry (who v + 1) (who r + 1) o && fundedBy (who r + 1) o && sitsSent (who v + 1) o && tidy (who v + 1) Ks who (fun q o => q == who r + 1 || handed q o) o
/-- Or it was sent nothing. -/
def idleSays (Ks : List Nat) (v : Nat) (who : Nat → Nat) (o : Trail) : Bool := untouches o.at_ (who v + 1) && sits (who v + 1) o && tidy (who v + 1) Ks who handed o

/-- **A handler that sends the vault something keeps its records.** The vault is account `v` and the record account `r`. -/
theorem sends_kept (T : Tidy' S) (Y : SystemDoes S) {H : Comp} {N : Native Unit} {vault : Dg} {Ks : List Nat} (nd : Ks.Nodup) {v r : Nat} (kv : v ∈ Ks) (kr : r ∈ Ks) {J : (Nat → Nat) → List Join} {s : Stm} {k : Nat}
    (count : ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ i ∈ Ks, i < c)
    (e : sweepsOf Ks J s k (fun who o => sendSays Ks v r who o || idleSays Ks v who o) = true) : Kept H N vault S Tx K Q v s := by
  intro g0 g g' c D l n A L B run st nz _ P Bs rent more slot now _ clk since mine time hV seat right
  have lt := count B run
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H', -, evs⟩ := sweepsOf_ok T Y B nd lt e run
  have few := B.walked.few
  obtain ⟨f1, f2, f3⟩ := q.first v kv
  obtain ⟨h1, h2, h3⟩ := q.first r kr
  have cv := lt _ f1; have cr := lt _ h1
  have z0 : 0 ∈ regionsOf Ks who := mem_regionsOf.2 (.inl rfl)
  have p0 := placeIn (who := who) B e0 eb cv f1 f2
  have hd : ∀ j ∈ Ks, who j = j → handed (j + 1) o = true → _ := fun j hj wj s => handed_ok (Tx := Tx) B st H' (placeIn (who := who) B e0 eb (lt j hj) hj wj) s
  rcases Bool.or_eq_true_iff.1 says with says | says
  · simp only [sendSays, Bool.and_eq_true] at says
    obtain ⟨⟨⟨⟨sent, made⟩, fd⟩, si⟩, t⟩ := says
    have ur := mem_regionsOf.2 (.inr (.inr (.inr ⟨who r, h1, h2, rfl⟩)))
    have zp : rProg ∈ regionsOf Ks who := mem_regionsOf.2 (.inr (.inr (.inl rfl)))
    have kv' : keyOf_ g A (who v) = keyOf_ g A v := by unfold keyOf_; rw [← f3]
    have kp : Kept' P.v := by have := reached_kept (port_reached since); exact this
    have ts : P.sent.length = P.v.deposits.length := by have := (since_timed since).all; exact this
    have ad := st.addresses
    rw [f3] at hV seat ⊢
    obtain ⟨m, now', told, pos, acts, held, some_, kept⟩ := sent_port (H := H) (Q := Q) (N := N) (vault := vault) H' evs e0 z0 p0.there (by omega) p0.base sent hV kp mine.1 time
      (dgOf g' (.ofNat (A (who r) + (aData + dBack))))
    obtain rfl := clk _ told
    obtain ⟨a, own, tag, entry⟩ := made_entry T st.whole B H' e0 eb z0 zp evs cv cr p0.there ur made hV kp ts clk rfl held
    rw [kv'] at a
    -- At its address nothing else is said.
    have new : Rec S K Q (progOf g D l) (keyOf_ g A v) (P.sends (dgOf g' (.ofNat (A (who r) + (aData + dBack)))) m now') Bs (keyOf_ g A (who r)) ⟨g', A (who r)⟩ :=
      ⟨fun {t n} a' _ => by obtain ⟨rfl, rfl⟩ := ad.two a a'; exact ⟨tag, entry⟩, fun _ no => absurd own no⟩
    have no := (made_own st.whole B H' (placeIn (who := who) B e0 eb cr h1 h2) zp evs (fundedBy_own fd)).1
    have isr : ∀ {j : Nat}, (j + 1 == who r + 1) = true → j = who r := fun s => by have := eq_of_beq s; omega
    refine .inr ⟨_, Bs, _, .inr (acts.wait more), ⟨some_, mine.2⟩, held, seat.sent H' e0 p0.there ⟨by omega, by omega⟩ p0.base si hV, kept, right_after B st lt q H' e0 eb ex evs t right (fun j hj wj s => ?_) (fun _ _ _ _ r => r.sent ts), fun _ _ _ r => r.sent ts,
      foot_after B st.whole lt q H' e0 eb ex evs kv t fun j hj wj s => ?_⟩
    · rcases Bool.or_eq_true_iff.1 s with s | s
      · obtain rfl := isr s
        exact new
      · exact ⟨fun a => absurd a (hd j hj wj s).1, fun a => absurd a (hd j hj wj s).1⟩
    · rcases Bool.or_eq_true_iff.1 s with s | s
      · obtain rfl := isr s
        exact .made _ no own tag (.kind a) (names_apart .entry _ (by simp [otherNames])) fun _ _ => fundedBy_ok st.whole B H' (placeIn (who := who) B e0 eb cr h1 h2) evs fd
      · exact (hd j hj wj s).2
  · simp only [idleSays, Bool.and_eq_true] at says
    obtain ⟨⟨un, si⟩, t⟩ := says
    rw [f3] at hV seat ⊢
    obtain ⟨held, kept⟩ := untouched H' eb e0 (i := who v) (by omega) z0 p0.there un hV
    exact .inr ⟨P, Bs, [], .inl rfl, mine, held, Seat.stays (P := P) H' e0 p0.there p0.base si rfl rfl rfl seat, kept, right_after B st lt q H' e0 eb ex evs t right (fun j hj wj s => ⟨fun a => absurd a (hd j hj wj s).1, fun a => absurd a (hd j hj wj s).1⟩)
      (fun _ _ _ _ r => r), fun _ _ _ r => r, foot_after B st.whole lt q H' e0 eb ex evs kv t fun j hj wj s => (hd j hj wj s).2⟩

section
variable {H : Comp} {N : Native Unit} {vault : Dg}
/-- Both of an order's handlers ask for their number of accounts first, among other things. -/
theorem fill_count {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (r : OrderFill.fill.eval S statements (n + 1) 1 g = .ok g') : ∀ i ∈ [0, 1, 2, 4], i < c := by
  obtain ⟨m, h1, -⟩ := Res.bind_ok r
  obtain ⟨m, h1, -⟩ := Res.bind_ok h1
  rw [count_is (N := 5) (by decide +kernel) B h1]; decide
theorem expire_count {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (r : OrderFill.expire.eval S statements (n + 1) 1 g = .ok g') : ∀ i ∈ [0, 1, 3], i < c := by
  obtain ⟨m, h1, -⟩ := Res.bind_ok r
  rw [count_is (N := 4) (by decide +kernel) B h1]; decide

theorem deposit_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 1 Life.deposit :=
  sends_kept T Y (Ks := [0, 1, 2]) (r := 2) (J := fun _ => []) (k := 4000) (by decide) (by decide) (by decide) (fun B r => by rw [count_is (N := 4) (by decide +kernel) B r]; decide) (by decide +kernel)
theorem post_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 1 Life.post :=
  sends_kept T Y (Ks := [0, 1, 2]) (r := 2) (J := fun _ => postJ) (k := 4000) (by decide) (by decide) (by decide) (fun B r => below (m := 4) (by decide) (four_first B rfl r)) (by decide +kernel)
theorem seal_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 1 SealedQueue.post :=
  sends_kept T Y (Ks := [0, 1, 2]) (r := 2) (J := fun _ => sealJ) (k := 4000) (by decide) (by decide) (by decide) (fun B r => below (m := 4) (by decide) (four_first B rfl r)) (by decide +kernel)
theorem crossing_seal_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 3 Crossing.seal_ :=
  sends_kept T Y (Ks := [0, 1, 2, 3, 4]) (r := 4) (J := fun _ => sealedJ) (k := 4000) (by decide) (by decide) (by decide) (fun B r => by rw [count_is (N := 6) (by decide +kernel) B r]; decide) (by decide +kernel)
/-- An order is filled: beside the entry's record it has one of its own, under a name of its own. -/
theorem fill_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 1 OrderFill.fill :=
  sends_kept T Y (Ks := [0, 1, 2, 4]) (r := 2) (J := fun _ => []) (k := 4000) (by decide) (by decide) (by decide) (fun B r => fill_count B r) (by decide +kernel)
/-- Or it expires, and the vault is sent nothing. -/
theorem expire_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 1 OrderFill.expire :=
  sends_kept T Y (Ks := [0, 1, 3]) (r := 3) (J := fun _ => []) (k := 4000) (by decide) (by decide) (by decide) (fun B r => expire_count B r) (by decide +kernel)
theorem take_kept_1 : sweepsIn ((shapes 5).take 1) [0, 2, 3, 4, 5] (fun _ => sealedJ) Crossing.take 4000 (fun who o => sendSays [0, 2, 3, 4, 5] 4 5 who o || idleSays [0, 2, 3, 4, 5] 4 who o) = true := by decide +kernel
theorem take_kept_2 : sweepsIn (((shapes 5).drop 1).take 4) [0, 2, 3, 4, 5] (fun _ => sealedJ) Crossing.take 4000 (fun who o => sendSays [0, 2, 3, 4, 5] 4 5 who o || idleSays [0, 2, 3, 4, 5] 4 who o) = true := by decide +kernel
theorem take_kept_3 : sweepsIn (((shapes 5).drop 1).drop 4) [0, 2, 3, 4, 5] (fun _ => sealedJ) Crossing.take 4000 (fun who o => sendSays [0, 2, 3, 4, 5] 4 5 who o || idleSays [0, 2, 3, 4, 5] 4 who o) = true := by decide +kernel
/-- An account goes down: it has a shell, and an address with nothing at it is handed over at once. -/
theorem crossing_take_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 4 Crossing.take :=
  sends_kept T Y (Ks := [0, 2, 3, 4, 5]) (r := 5) (J := fun _ => sealedJ) (k := 4000) (by decide) (by decide) (by decide) (fun B r => by rw [count_is (N := 7) (by decide +kernel) B r]; decide)
    (sweepsIn_cut 1 take_kept_1 (sweepsIn_cut 4 take_kept_2 take_kept_3))
end

/-- The instructions whose books are proved, in all. -/
def booked' : List Nat := booked ++ [Life.opDeposit, Life.opPost, SealedQueue.opSeal, Crossing.opSeal, OrderFill.opFill, OrderFill.opExpire, Crossing.opTake]
/-- What is left. -/
def unkept : List Nat := (onVault.map (·.1)).filter fun op => !booked'.contains op
example : unkept = [Settle.opSettle, Life.opClaim, Life.opEscape, SealedQueue.opResolve, Crossing.opLand, Crossing.opEscape] := by decide

end
#assert_std_axioms made_entry sends_kept deposit_kept post_kept seal_kept crossing_seal_kept fill_kept expire_kept crossing_take_kept
end SolanaLift.Vault
