-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Accepted
import SolanaLift.Vault.OpenKept

/-!
# A vault can be opened

`open_accepted`: whoever signs and has what the account costs opens a vault, on terms that the program takes. Which terms those are is a check of the instruction's bytes that anybody can run (`termsFit`): it evaluates the tests that
the program itself makes of them. The vault names a step ledger and ends some day, has no committee, no keys to wait for, and begins in the slot in which it is opened.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

/-! ## Tests of the instruction's bytes alone -/

/-- The little-endian word of the bytes at `o`. -/
def wordIn (bs : List UInt8) (w : MemWidth) (o : Nat) : UInt64 := wordOf (fun a => bs.getD a.toNat 0) (.ofNat o) w

/-- What a value is, where it is made of the instruction's `bs` alone. -/
def V.told (bs : List UInt8) : V → Option UInt64
  | .lit v => some v
  | .old w r o => if r = rData ∧ o + size w ≤ bs.length then some (wordIn bs w o) else none
  | .bin op a b => (a.told bs).bind fun x => (b.told bs).map (op.val x)
  | .low w a => (a.told bs).map (lowOf w)
  | _ => none
def Fact.told (bs : List UInt8) (f : Fact) : Bool := match f.a.told bs, f.b.told bs with | some x, some y => evalJcc64 f.op x y == f.is | _, _ => false

/-- A value of the instruction alone. -/
def V.data : V → Bool
  | .lit _ => true
  | .old _ r _ => r = rData
  | .bin _ a b => a.data && b.data
  | .low _ a => a.data
  | _ => false
def Need.data : Need → Bool
  | .fact l _ _ => l.all fun f => f.a.data && f.b.data
  | _ => false
/-- One of its facts is so of the bytes. -/
def Need.told (bs : List UInt8) : Need → Bool
  | .fact l _ _ => l.any (·.told bs)
  | _ => false

section
variable {S : Runtime} {ε : Env} {U : List Nat} {C : Nat → Nat} {s : Sym} {g : GuestMem} {D l : Nat} {A L : Nat → Nat}

/-- One word, of the same bytes in two places. -/
theorem wordOf_two {f f' : UInt64 → UInt8} {a a' : UInt64} {w : MemWidth} (h : ∀ k, k < size w → f (a + .ofNat k) = f' (a' + .ofNat k)) : wordOf f a w = wordOf f' a' w := by
  have h0 := h 0 (size_pos w).1
  rw [show a + UInt64.ofNat 0 = a by simp, show a' + UInt64.ofNat 0 = a' by simp] at h0
  cases w <;> simp only [wordOf, h0]
  · rw [show f (a + 1) = f' (a' + 1) from h 1 (by decide)]
  · rw [show f (a + 1) = f' (a' + 1) from h 1 (by decide), show f (a + 2) = f' (a' + 2) from h 2 (by decide), show f (a + 3) = f' (a' + 3) from h 3 (by decide)]
  · rw [show f (a + 1) = f' (a' + 1) from h 1 (by decide), show f (a + 2) = f' (a' + 2) from h 2 (by decide), show f (a + 3) = f' (a' + 3) from h 3 (by decide),
      show f (a + 4) = f' (a' + 4) from h 4 (by decide), show f (a + 5) = f' (a' + 5) from h 5 (by decide), show f (a + 6) = f' (a' + 6) from h 6 (by decide), show f (a + 7) = f' (a' + 7) from h 7 (by decide)]

theorem V.told_ok (F : Flat g) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) (r : Readable g (.ofNat D) l) (low : D + l < 2 ^ 40) : ∀ {v : V} {x : UInt64}, v.told (bytesAt g (.ofNat D) l) = some x → v.val ε = x
  | .lit _, _, h => by cases h; rfl
  | .old w q o, x, h => by
    simp only [V.told] at h
    split at h
    · rename_i c
      obtain ⟨rfl, c⟩ := c
      cases h
      rw [show (bytesAt g (.ofNat D) l).length = l by simp [bytesAt]] at c
      show (ε.g0.load w (.ofNat (ε.base rData + o))).getD 0 = _
      rw [eb, e0, show baseOf A D l rData = D from rfl, load_word F (w := w) fun k hk => by have := r (o + k) (by omega); rwa [ofNat_add, ← Nat.add_assoc, ← ofNat_add] at this]
      show wordOf (memOf g).byte (.ofNat (D + o)) w = wordIn _ w o
      have b : ∀ k, k < size w → (memOf g).byte (.ofNat (D + o) + .ofNat k) = (bytesAt g (.ofNat D) l).getD (UInt64.ofNat o + .ofNat k).toNat 0 := fun k hk => by
        rw [ofNat_add, ofNat_add, lit_toNat (by omega), List.getD_eq_getElem?_getD]
        simp only [bytesAt, List.getElem?_map, List.getElem?_range (show o + k < l by omega), Option.map_some, Option.getD_some]
        rw [ofNat_add, Nat.add_assoc]
      exact wordOf_two b
    · cases h
  | .bin op a b, x, h => by
    simp only [V.told, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    show op.val (a.val ε) (b.val ε) = _
    rw [told_ok F eb e0 r low hu, told_ok F eb e0 r low hv]
  | .low w a, x, h => by
    simp only [V.told, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    show lowOf w (a.val ε) = _
    rw [told_ok F eb e0 r low hu]
  | .ptr _ _, _, h | .new _, _, h => by cases h

/-- What a way needs of the instruction is so, where its bytes say it. -/
theorem data_met (F : Flat g) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) (r : Readable g (.ofNat D) l) (low : D + l < 2 ^ 40) {x : Need} (h : x.told (bytesAt g (.ofNat D) l) = true) : x.met S ε U := by
  cases x with
  | call => cases h
  | fact fs log evs =>
    obtain ⟨f, hf, h⟩ := List.any_eq_true.1 h
    refine fun _ _ => ⟨f, hf, ?_⟩
    unfold Fact.told at h
    split at h
    · rename_i x y hx hy
      show (evalJcc64 f.op (f.a.val ε) (f.b.val ε)) = f.is
      rw [V.told_ok F eb e0 r low hx, V.told_ok F eb e0 r low hy]; exact eq_of_beq h
    · cases h

/-! ## An address of a key and of bytes that the instruction gives -/

/-- The slices are a name, a key, and `n` bytes at `o` of region `r2`. -/
def seedsFor (cells : List Cell) (name : String) (r1 r2 o n : Nat) : Bool :=
  Sym.look .b8 0 (nameAt 0 - heap) cells = some (.lit (word name)) && Sym.look .b8 0 (slices - heap) cells = some (.lit (.ofNat (nameAt 0))) && Sym.look .b8 0 (slices + 8 - heap) cells = some (.lit 8) &&
  Sym.look .b8 0 (slices + 16 - heap) cells = some (.ptr r1 aKey) && Sym.look .b8 0 (slices + 24 - heap) cells = some (.lit 32) &&
  Sym.look .b8 0 (slices + 32 - heap) cells = some (.ptr r2 o) && Sym.look .b8 0 (slices + 40 - heap) cells = some (.lit (.ofNat n))
/-- The call that found the address, noted with its bump. -/
def findsFor (c : Call) (name : String) (r1 r2 o n : Nat) : Bool :=
  c.name = sysFindPda && c.args = [.lit (.ofNat slices), .lit (.ofNat 3), .ptr rProg 0, .lit (.ofNat pdaAt), .lit (.ofNat bumpAt)] && c.cells.all Cell.inHeap && c.notes = findNotes ++ [(0, bumpAt - heap)] && seedsFor c.cells name r1 r2 o n

theorem seeds_at (H : Holds ε U s g) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {name : String} {r1 r2 o n : Nat} (is : seedsFor s.cells name r1 r2 o n = true) (u1 : r1 ∈ U) (u2 : r2 ∈ U) (k1 : aKey + 32 ≤ C r1) (k2 : o + n ≤ C r2)
    (hn : n < 32768) (same1 : dgOf g (ε.at_ r1 aKey) = dgOf ε.g0 (ε.at_ r1 aKey)) (same2 : bytesAt g (ε.at_ r2 o) n = bytesAt ε.g0 (ε.at_ r2 o) n) :
    Sliced g [(.ofNat (nameAt 0), 8), (ε.at_ r1 aKey, 32), (ε.at_ r2 o, .ofNat n)] ∧
      [(.ofNat (nameAt 0), 8), (ε.at_ r1 aKey, 32), (ε.at_ r2 o, .ofNat n)].map (fun y : UInt64 × UInt64 => bytesAt g y.1 y.2.toNat) = [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), bytesAt ε.g0 (ε.at_ r2 o) n] := by
  simp only [seedsFor, Bool.and_eq_true, decide_eq_true_eq] at is
  obtain ⟨⟨⟨⟨⟨⟨i6, s1⟩, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := is
  have cs : slices = 12884902192 := rfl
  have ch : heap = 12884901888 := rfl
  have cn : nameAt 0 = 12884903640 := rfl
  have w : ∀ {p : Nat} {v : V}, heap ≤ p → p + 8 ≤ heap + 1760 → Sym.look .b8 0 (p - heap) s.cells = some v → wd g p = some (v.val ε) := fun a b l => H.hword R h0 c0 a (Nat.le_trans b (Nat.add_le_add_left (by decide) _)) l
  refine ⟨⟨fun i y hy => ?_, fun y hy => ?_⟩, ?_⟩
  · rw [ofNat_add, ofNat_add]
    match i, hy with
    | 0, hy => cases hy; exact ⟨w (by omega) (by omega) s1, w (by omega) (by omega) s2⟩
    | 1, hy => cases hy; exact ⟨w (by omega) (by omega) s3, w (by omega) (by omega) s4⟩
    | 2, hy => cases hy; exact ⟨w (by omega) (by omega) s5, w (by omega) (by omega) s6⟩
    | i + 3, hy => simp at hy
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact heap_there (R.roomy H.lay.heap h0 c0 H.frame.rd) (by rw [lit_toNat (by omega)]; show _ ∧ _ + 8 ≤ _; omega)
    · unfold Readable; rw [H.frame.rd]; exact R.bytes u1 k1
    · show Readable g _ (UInt64.ofNat n).toNat
      rw [lit_toNat (by omega)]; unfold Readable; rw [H.frame.rd]; exact R.bytes u2 k2
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (8 : UInt64).toNat = 8 from rfl, bytes_word, wAt_load H.flat (w (p := nameAt 0) (by omega) (by omega) i6)]; rfl
    · rw [show (32 : UInt64).toNat = 32 from rfl, bytes_dg, same1]
    · rw [lit_toNat (by omega)]; exact same2

/-- The account in place `t` is made at that address, which the program signs for by the same seeds and the bump. -/
def Need.isMakeFor (U : List Nat) (p t : Nat) (name : String) (r1 r2 o n : Nat) (ok : List Call → V → Bool → Bool) : Need → Bool
  | .call nm us s log _ => match toMake U s.cells with
    | some (p', t', pay, _, two) => p' = p && t' = t && ok log pay two && nm = sysInvoke && us = [.lit (.ofNat ixAt), .lit (.ofNat infosAt), .lit (if two then 2 else 1), .lit (.ofNat signersAt), .lit 1] && s.cells.all Cell.inHeap &&
      seedsFor s.cells name r1 r2 o n && Sym.look .b8 0 (slices + 48 - heap) s.cells = some (.lit (.ofNat bumpAt)) && Sym.look .b8 0 (slices + 56 - heap) s.cells = some (.lit 1) &&
      Sym.look .b8 0 (signersAt - heap) s.cells = some (.lit (.ofNat slices)) && Sym.look .b8 0 (signersAt + 8 - heap) s.cells = some (.lit 4) &&
      log.any fun c => findsFor c name r1 r2 o n && Sym.look .b8 0 (bumpAt - heap) s.cells = some (.new (c.given + 4))
    | none => false
  | _ => false

theorem make_for_met {I : Dg} (Py : Pays S I) (Sv : Serves S) (T : Tidy' S) (R : Reach ε U C) (gd : Ground ε U) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {name : String} {p t z r1 r2 o n : Nat} (u1 : r1 ∈ U) (u2 : r2 ∈ U) (up : rProg ∈ U) (ut : t ∈ U ∧ 1 ≤ t ∧ t ≤ 32)
    (k1 : aKey + 32 ≤ C r1) (k2 : o + n ≤ C r2) (kp : 32 ≤ C rProg) (ct : C t = room t) (hn : o < 32768 ∧ n < 32768) (a1 : input ≤ ε.base r1 ∧ ε.base r1 < 2 ^ 41) (a2 : input ≤ ε.base r2 ∧ ε.base r2 < 2 ^ 41)
    (ap : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41) (bt : ε.base t < 2 ^ 41) (bp : ε.base p < 2 ^ 41)
    (hI : dgOf ε.g0 (ε.at_ rProg 0) = I) (d : Derived S I [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), bytesAt ε.g0 (ε.at_ r2 o) n] (dgOf ε.g0 (.ofNat (ε.base t + aKey))))
    (sys : input ≤ ε.base z ∧ ε.base z < 2 ^ 41 ∧ ∀ j, j < 4 → wd ε.g0 (ε.base z + (aKey + 8 * j)) = some 0) (pt : Plain ε.g0 (ε.base t)) (pp : Plain ε.g0 (ε.base p)) (sg : ε.g0.load .b1 (.ofNat (ε.base p + aSigner)) = some 1)
    {x y : UInt64} (hx : wd ε.g0 (ε.base p + aLamports) = some x) (hy : wd ε.g0 (ε.base t + aLamports) = some y) {ok : List Call → V → Bool → Bool}
    (pays : ∀ log pay two, ok log pay two = true → (∀ c ∈ log, c.holds S ε U) → if two = true then (pay.val ε).toNat ≤ x.toNat ∧ y.toNat + (pay.val ε).toNat < 2 ^ 64 else pay.val ε = 0) {m : Need} (e : m.isMakeFor U p t name r1 r2 o n ok = true) :
    m.met S ε U := by
  cases m with
  | fact => cases e
  | call nm us s log evs =>
    simp only [Need.isMakeFor] at e
    split at e
    · rename_i p' t' pay len two hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at e
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hok⟩, rfl⟩, rfl⟩, ih⟩, sw⟩, b1⟩, b2⟩, g1⟩, g2⟩, c, hc, fw, bu⟩ := e
      intro lg _ g H
      have i0 : input = 17179869184 := rfl
      have ch : heap = 12884901888 := rfl
      have cs : slices = 12884902192 := rfl
      have cb : bumpAt = 12884902896 := rfl
      have cp : pdaAt = 12884902904 := rfl
      have cg : signersAt = 12884902800 := rfl
      have ak : aKey = 8 := rfl
      have lowt := gd.low _ ut.1 ut.2.1 ut.2.2
      have hw : ∀ {p : Nat} {v : V}, heap ≤ p → p + 8 ≤ heap + 32768 → Sym.look .b8 0 (p - heap) s.cells = some v → wd g p = some (v.val ε) := fun a b l => H.hword R h0 c0 a b l
      -- What lies in the input is as it was, in any memory in which only the heap was written.
      have same : ∀ {q : GuestMem} {cs : List Cell} {k : Nat} {fs : List (List Fact)}, Holds ε U ⟨cs, fs, k⟩ q → cs.all Cell.inHeap = true → (∀ {r : Nat}, input ≤ ε.base r ∧ ε.base r < 2 ^ 41 → ∀ o, o < 32768 → dgOf q (ε.at_ r o) = dgOf ε.g0 (ε.at_ r o)) ∧
          bytesAt q (ε.at_ r2 o) n = bytesAt ε.g0 (ε.at_ r2 o) n := fun {q cs k fs} H ih => by
        have Kg := H.only_heap ih
        refine ⟨fun {r} a o ho => ?_, ?_⟩
        · have e : (ε.at_ r o).toNat = ε.base r + o := lit_toNat (by omega)
          exact Kg.dg (by rw [e]; exact off_heap (by omega)) (by rw [e]; omega)
        · have e : (ε.at_ r2 o).toNat = ε.base r2 + o := lit_toNat (by omega)
          exact Kg.bytes (by rw [e]; exact off_heap (by omega)) (by rw [e]; omega)
      have who : SignedBy S I g (ε.base t') := by
        -- The call that found it.
        obtain ⟨u, m, Hu, e, k⟩ := lg c hc
        simp only [findsFor, Bool.and_eq_true, decide_eq_true_eq] at fw
        obtain ⟨⟨⟨⟨i1, i2⟩, i3⟩, i5⟩, sf⟩ := fw
        obtain ⟨sd, sb⟩ := same (k := c.given) (fs := []) Hu i3
        obtain ⟨sl, bs⟩ := seeds_at (s := ⟨c.cells, [], c.given⟩) Hu R h0 c0 sf u1 u2 k1 k2 hn.2 (sd a1 _ (by decide)) sb
        have dp := sd ap 0 (by decide)
        obtain ⟨m', hm', hx'⟩ := Sv.finds (p := ε.at_ rProg 0) (x := dgOf ε.g0 (.ofNat (ε.base t' + aKey))) Hu.flat (R.whole Hu.lay.heap h0 c0 Hu.flat Hu.frame.rd) (by unfold Readable; rw [Hu.frame.rd]; exact R.bytes up (by omega)) (dp.trans hI) sl (by rw [bs]; exact d)
        rw [i1, i2] at e
        have e1 : S sysFindPda [.ofNat slices, .ofNat 3, ε.at_ rProg 0, .ofNat pdaAt, .ofNat bumpAt] u = some (0, m) := e
        cases hm'.symm.trans e1
        have Km := T.tidy sysFindPda _ [(3, 32), (4, 1)] u 0 m Hu.flat rfl e1
        have bump : wAt m (.ofNat bumpAt) = ε.gave (c.given + 4) := by
          have at_ : ε.at_ 0 (bumpAt - heap) = .ofNat bumpAt := by unfold Env.at_; rw [Hu.lay.heap]; rfl
          have rd : Readable m (ε.at_ 0 (bumpAt - heap)) (size .b8) := by unfold Readable; rw [Km.rd, Hu.frame.rd]; exact R 0 h0 _ .b8 (by rw [c0]; decide)
          have := k 4 0 (bumpAt - heap) (by rw [i5]; rfl)
          rw [this, at_, load_word Km.flat (at_ ▸ rd)]; rfl
        -- The seeds as the invocation shows them.
        obtain ⟨sd', sb'⟩ := same (q := g) (k := s.given) (fs := s.facts) H ih
        obtain ⟨sl', bs'⟩ := seeds_at H R h0 c0 sw u1 u2 k1 k2 hn.2 (sd' a1 _ (by decide)) sb'
        have wb := hw (p := bumpAt) (by omega) (by omega) bu
        obtain ⟨l4, h4⟩ : ∃ l4 : List (UInt64 × UInt64), l4 = [((.ofNat (nameAt 0) : UInt64), (8 : UInt64)), (ε.at_ r1 aKey, 32), (ε.at_ r2 o, .ofNat n)] ++ [((.ofNat bumpAt : UInt64), (1 : UInt64))] := ⟨_, rfl⟩
        have n4 : l4.length = 4 := by rw [h4]; rfl
        have kt : dgOf g (.ofNat (ε.base t' + aKey)) = dgOf ε.g0 (.ofNat (ε.base t' + aKey)) := sd' ⟨lowt, bt⟩ aKey (by decide)
        refine ⟨u, m, _, _, l4, dp.trans hI, sl, e1, by rw [hx', kt], hw (by omega) (by omega) g1, by rw [n4]; exact hw (by omega) (by omega) g2, ⟨fun i y hy => ?_, fun y hy => ?_⟩, ?_⟩
        · rw [h4] at hy
          by_cases hi : i < 3
          · rw [List.getElem?_append_left (by simpa using hi)] at hy; exact sl'.words i y hy
          · have : i = 3 := by have := (List.getElem?_eq_some_iff.1 hy).1; simp at this; omega
            subst this
            cases hy
            rw [ofNat_add, ofNat_add]
            exact ⟨hw (p := slices + 48) (by omega) (by omega) b1, hw (p := slices + 56) (by omega) (by omega) b2⟩
        · rw [h4] at hy
          rcases List.mem_append.1 hy with hy | hy
          · exact sl'.bytes y hy
          · cases List.mem_singleton.1 hy
            exact heap_there (R.roomy H.lay.heap h0 c0 H.frame.rd) (by rw [lit_toNat (by omega)]; show _ ∧ _ + 1 ≤ _; omega)
        · rw [h4, List.map_append, bs', bs]
          refine congrArg _ (congrArg (fun x => [x]) ?_)
          show bytesAt g (.ofNat bumpAt) 1 = _
          rw [bytes_take g _ (m := 8) (by decide), bytes_take m _ (m := 8) (by decide), bytes_word, bytes_word, bump, wAt_load H.flat wb]; rfl
      have := make_does Py R gd h0 c0 ct bt bp sys pt pp sg hx hy hm (pays _ _ _ hok lg) ih H who
      cases two <;> exact this
    · cases e
end

/-! ## The way through `OPEN` -/

/-- What is asked of the bonds' account, in place 3: the Token program's, of the mint that the instruction names, the vault's alone. -/
def bondAsks : List (List Fact) := (tokenKey.zipIdx.map fun (w, j) => [⟨.eq, .old .b8 3 (aOwner + 8 * j), .lit w, true⟩]) ++ [[⟨.eq, .old .b8 3 aLen, .lit 165, true⟩]] ++ eqs 3 aData rData iMint ++ eqs 3 (aData + 32) 2 aKey ++
  [[⟨.eq, .old .b4 3 (aData + 72), .lit 0, true⟩]] ++ [[⟨.eq, .old .b1 3 (aData + 108), .lit 1, true⟩]] ++ [[⟨.eq, .old .b4 3 (aData + 129), .lit 0, true⟩]]
/-- And that the present slot is not past itself, for the ledger begins in it. -/
def nowAsks : List (List Fact) := [[⟨.le, .new 0, .new 0, true⟩]] ++ [[⟨.le, .bin .sub (.new 0) (.new 0), .lit (.ofNat maxWind), true⟩]]
def openAsks : List (List Fact) := shapeAsks 4 openLen ++ zeros 4 aKey ++ bondAsks ++ nowAsks

def openRun (d : Nat) (ss : List Stm) (a : Way) : Way × List Need := (walks (claimU id) (capOf openLen) 4000 d ss a).getD default
/-- The checks, up to the account; the ends that a vault may choose are chosen: it ends, waits for no keys, and begins now. -/
def openA : Way × List Need := openRun 1 (Life.open_.list.take 2) ⟨begins [0, 1, 2, 3] id, [], [], [true, false, false, true, false]⟩
def openB (c3 c4 : Bool) : Way × List Need := openRun 1 [openMakes] (openA.1.bare [c3, c4, c4])
def openC (c3 c4 : Bool) : Way × List Need := openRun 1 openTail ((openB c3 c4).1.bare [])

def openNeedA (x : Need) : Bool := x.data || x.plain openAsks || x.isClock
def openNeedB (c3 c4 : Bool) (x : Need) : Bool :=
  x.plain (makeAsks 2) || x.isFind "SSQVAULT" 1 rData iNamespace 32 || x.isKey 2 "SSQVAULT" 1 rData iNamespace 32 || x.isRent || x.toldBy sysRent [.lit (.ofNat rentAt)] 7 rentNotes (rentAsks (.ofNat (vaultLen + 128)) 7 c3 c4 2) ||
    x.isMakeFor (claimU id) 1 2 "SSQVAULT" 1 rData iNamespace 32 (fun log pay two => rentIn 7 log && pay = payV (.ofNat (vaultLen + 128)) 7 c3 c4 2 && two = c4)

/-- **The program takes these terms**: each test that it makes of the instruction's bytes alone holds. Anybody can run it before the instruction is sent. -/
def termsFit (bs : List UInt8) : Bool := (openA.2.filter Need.data).all (·.told bs)

def openIs (ss : List Stm) (a : Way) (r : Way × List Need) (ok : Need → Bool) : Bool := decide (walks (claimU id) (capOf openLen) 4000 1 ss a = some r) && r.2.all ok

/-- What the vault has of its terms: it is counted from the slot that the runtime told, and its lease and the slots past it are the instruction's. -/
def openSays (c3 c4 : Bool) (b : Way) : Bool := decide (Sym.look .b8 2 aLamports b.sym.cells = some (madeLam (.ofNat (vaultLen + 128)) 7 c3 c4 2)) && rentIn 7 b.log && (tagHeld b && decide (Sym.look .b8 2 (aData + vSettled) b.sym.cells = some (.new 0)) && decide (Sym.look .b8 2 (aData + Life.vLease) b.sym.cells = some (.old .b8 rData iLease)) &&
  decide (Sym.look .b8 2 (aData + vWindSlots) b.sym.cells = some (.old .b8 rData iWind)) && b.log.any fun c => c.name = sysClock && c.args = [.lit (.ofNat clockAt)] && c.given = 0 && c.notes[0]? = some (0, clockAt - heap))

theorem openA_is : openIs (Life.open_.list.take 2) ⟨begins [0, 1, 2, 3] id, [], [], [true, false, false, true, false]⟩ openA openNeedA = true := by decide +kernel
theorem openB_is (c3 c4 : Bool) : openIs [openMakes] (openA.1.bare [c3, c4, c4]) (openB c3 c4) (openNeedB c3 c4) = true := by cases c3 <;> cases c4 <;> decide +kernel
theorem openC_is (c3 c4 : Bool) : (openIs openTail ((openB c3 c4).1.bare []) (openC c3 c4) (·.isHash (claimU id) (capOf openLen)) && openSays c3 c4 (openC c3 c4).1) = true := by cases c3 <;> cases c4 <;> decide +kernel

/-- Its first root is the instruction's; and who pays has the price less, or nothing less, and the other two have what they had. -/
def openHas (c3 c4 : Bool) (b : Way) : Bool := (List.range 4).all (fun j => decide (Sym.look .b8 2 (aData + (vState + 8 * j)) b.sym.cells = some (.old .b8 rData (iState + 8 * j)))) &&
  decide (Sym.look .b8 1 aLamports b.sym.cells = some (if c4 then .bin .sub (lam 1) (payV (.ofNat (vaultLen + 128)) 7 c3 c4 2) else lam 1)) && decide (Sym.look .b8 3 aLamports b.sym.cells = some (lam 3)) && decide (Sym.look .b8 4 aLamports b.sym.cells = some (lam 4))
theorem openC_has (c3 c4 : Bool) : openHas c3 c4 (openC c3 c4).1 = true := by cases c3 <;> cases c4 <;> decide +kernel

/-- **The bonds' account**: the Token program's, of the mint that the instruction names, and nobody but the vault may move what it holds. -/
structure BondsOf (g : GuestMem) (a v D : Nat) : Prop where
  own : ∀ (j : Nat) (w : UInt64), tokenKey[j]? = some w → wd g (a + (aOwner + 8 * j)) = some w
  size : wd g (a + aLen) = some 165
  mint : ∀ j, j < 4 → ∃ x, wd g (a + (aData + 8 * j)) = some x ∧ wd g (D + (iMint + 8 * j)) = some x
  holder : ∀ j, j < 4 → ∃ x, wd g (a + (aData + 32 + 8 * j)) = some x ∧ wd g (v + (aKey + 8 * j)) = some x
  delegate : g.load .b4 (.ofNat (a + (aData + 72))) = some 0
  state : g.load .b1 (.ofNat (a + (aData + 108))) = some 1
  closer : g.load .b4 (.ofNat (a + (aData + 129))) = some 0

section
variable {S : Runtime} {g0 g : GuestMem} {D : Nat} {A L : Nat → Nat}

/-- What the vault's account costs, `per` a byte. -/
def vaultCost (per : UInt64) : UInt64 := .ofNat (vaultLen + 128) * per

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
/-- **A vault is opened**, by whoever signs and has what its account costs, on terms that the program takes, at the address of its opener and a name of 32 bytes, where nobody has an account; that somebody sent lamports there does not
stop it. The bonds' account is there already. -/
theorem open_accepted (Sv : Serves S) (Py : Pays S (progOf g D openLen)) {rate years : UInt64} (Rn : Rents S rate years) (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g 4 A L D openLen) (W : Whole g D openLen)
    (terms : termsFit (bytesAt g (.ofNat D) openLen) = true) (bonds : BondsOf g (A 2) (A 1) D)
    (at_ : Derived S (progOf g D openLen) [tagB "SSQVAULT", dgB (keyOf_ g A 0), bytesAt g (.ofNat (D + iNamespace)) 32] (keyOf_ g A 1)) (free : Plain g (A 1)) (payer : Plain g (A 0))
    (signs : g.load .b1 (.ofNat (A 0 + aSigner)) = some 1) (sys : ∀ j, j < 4 → wd g (A 3 + (aKey + 8 * j)) = some 0) (four : ∀ i j, i < 4 → j < 4 → i ≠ j → A i ≠ A j) (cheap : (perByte rate years).toNat < 2 ^ 40)
    {x : UInt64} (hx : wd g (A 0 + aLamports) = some x) (has : (vaultCost (perByte rate years)).toNat ≤ x.toNat) (few : ∀ i, i < 2 → ∀ x, wd g (A i + aLamports) = some x → x.toNat < 2 ^ 62) :
    ∃ g', Thru S 1 Life.open_ g g' ∧ Ends g g' ∧ (∃ s, dw g' (A 1) vSettled = some s ∧ Clock S s.toNat) ∧ (∃ z, dw g' (A 1) Life.vLease = some z ∧ wd g (D + iLease) = some z) ∧
      (∃ z, dw g' (A 1) vWindSlots = some z ∧ wd g (D + iWind) = some z) ∧ (∃ y y', wd g (A 1 + aLamports) = some y ∧ wd g' (A 1 + aLamports) = some y' ∧ y'.toNat ≤ y.toNat + (vaultCost (perByte rate years)).toNat) ∧
      (∀ j, j < 4 → ∃ z, dw g' (A 1) (vState + 8 * j) = some z ∧ wd g (D + (iState + 8 * j)) = some z) ∧ ∀ i, i < 4 → i ≠ 1 → ∃ y y', wd g (A i + aLamports) = some y ∧ wd g' (A i + aLamports) = some y' ∧ y'.toNat ≤ y.toNat := by
  have ol : openLen = 370 := rfl
  have vl : vaultLen + 128 = 9399 := rfl
  have q : SameOf [0, 1, 2, 3] A id := ⟨fun i hi => ⟨hi, rfl, rfl⟩, fun i hi j hj _ _ ne => four i j (by simp at hi; omega) (by simp at hj; omega) ne⟩
  obtain ⟨lr, lr1⟩ := W.there B (i := 1) (by decide) (o := aLamports) (by decide)
  have fr := few 1 (by decide) lr lr1; have fx := few 0 (by decide) x hx
  obtain ⟨per, hper⟩ : ∃ per, per = perByte rate years := ⟨_, rfl⟩
  rw [← hper] at cheap has
  have cost : (vaultCost per).toNat = 9399 * per.toNat := by
    show (UInt64.ofNat (vaultLen + 128) * per).toNat = _; rw [vl, UInt64.toNat_mul, show (UInt64.ofNat 9399).toNat = 9399 from rfl]; omega
  rw [cost] at has
  generalize h3 : (years != 0x4000000000000000) = c3
  generalize h4 : decide (lr < vaultCost per) = c4
  have st0 := begins_stands (S := S) (K := [0, 1, 2, 3]) (who := id) B W (by decide) q [true, false, false, true, false]
  let Good : Env → Prop := fun ε => ε.base = baseOf A D openLen ∧ ε.g0 = g
  have grows : ∀ {ε ε' : Env} {n : Nat}, Good ε → ε.Grows ε' n → Good ε' := fun a G => ⟨G.base.trans a.1, G.g0.trans a.2⟩
  have lowD := B.walked.low; have highD := B.walked.high
  have i0 : input = 17179869184 := rfl
  have rd : Readable g (.ofNat D) openLen := by obtain ⟨y, hy⟩ := W.input; exact below_readable B.flat hy (by omega) (by omega) (.inl (by omega))
  -- What each part needs is so.
  have mets : ∀ {ε : Env}, Good ε → Reach ε (claimU id) (capOf openLen) → Ground ε (claimU id) → ∀ m : Need, (m ∈ openA.2 ∧ openNeedA m = true ∨ openNeedB c3 c4 m = true ∨ m.isHash (claimU id) (capOf openLen) = true) → m.met S ε (claimU id) :=
    fun {ε} ⟨eb, e0⟩ R gd m hw => by
      have b0 : ε.base 0 = heap := by rw [eb]; rfl
      have u0 : 0 ∈ claimU id := by decide
      have up : rProg ∈ claimU id := by decide
      have cr : ∀ {r}, 1 ≤ r ∧ r ≤ 32 → capOf openLen r = room r := fun {r} h => by unfold capOf rData rProg; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have base : ∀ {i}, i < 4 → ε.base (i + 1) = A i ∧ input ≤ A i ∧ A i < 2 ^ 41 := fun {i} hi => ⟨by rw [eb, base_acct (by omega)], by have := B.small hi; omega, by have := B.small hi; omega⟩
      have bp1 : ε.base 1 = A 0 := (base (i := 0) (by decide)).1
      have bp2 : ε.base 2 = A 1 := (base (i := 1) (by decide)).1
      have bp4 : ε.base 4 = A 3 := (base (i := 3) (by decide)).1
      have bd : ε.base rData = D := by rw [eb]; rfl
      have brp : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41 := by rw [eb, show baseOf A D openLen rProg = D + openLen from rfl]; omega
      have ow : ∀ {w : MemWidth} {i o : Nat} {x : UInt64}, i < 4 → g.load w (.ofNat (A i + o)) = some x → (V.old w (i + 1) o).val ε = x := fun hi e => old_word eb e0 (by omega) e
      have od : ∀ {w : MemWidth} {o : Nat} {x : UInt64}, g.load w (.ofNat (D + o)) = some x → (V.old w rData o).val ε = x := fun {w o x} h => by
        show (ε.g0.load w (.ofNat (ε.base rData + o))).getD 0 = x
        rw [bd, e0, show g.load w (.ofNat (D + o)) = some x from h]; rfl
      have vr : (lam 2).val ε = lr := ow (i := 1) (by decide) lr1
      have pI : dgOf ε.g0 (ε.at_ rProg 0) = progOf g D openLen := by unfold Env.at_ progOf; rw [eb, e0]; rfl
      have kv : dgOf ε.g0 (ε.at_ 1 aKey) = keyOf_ g A 0 := by unfold Env.at_ keyOf_; rw [bp1, e0]
      have ns : ε.at_ rData iNamespace = .ofNat (D + iNamespace) := by unfold Env.at_; rw [bd]
      rcases hw with ⟨mem, h⟩ | h | h
      · unfold openNeedA at h
        simp only [Bool.or_eq_true] at h
        rcases h with (h | h) | h
        · have := List.all_eq_true.mp terms m (List.mem_filter.2 ⟨mem, h⟩)
          exact data_met B.flat eb e0 rd (by omega) this
        · refine plain_met (and_facts (and_facts (and_facts (shape_facts B eb e0) (zeros_hold fun j hj => ow (w := .b8) (i := 3) (by decide) (sys j hj))) ?_) ?_) h
          · refine and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (fun f hf => ?_) (one_holds (eq_fact (ow (w := .b8) (i := 2) (by decide) bonds.size)))) (eqs_hold fun j hj => ?_)) (eqs_hold fun j hj => ?_))
              (one_holds (eq_fact (ow (w := .b4) (i := 2) (by decide) bonds.delegate)))) (one_holds (eq_fact (ow (w := .b1) (i := 2) (by decide) bonds.state)))) (one_holds (eq_fact (ow (w := .b4) (i := 2) (by decide) bonds.closer)))
            · obtain ⟨⟨w, j⟩, hj, rfl⟩ := List.mem_map.1 hf
              exact ⟨_, List.mem_singleton_self _, eq_fact (ow (w := .b8) (i := 2) (by decide) (bonds.own j w (List.mem_zipIdx_iff_getElem?.1 hj)))⟩
            · obtain ⟨z, z1, z2⟩ := bonds.mint j hj
              rw [ow (w := .b8) (i := 2) (by decide) z1, od (w := .b8) z2]
            · obtain ⟨z, z1, z2⟩ := bonds.holder j hj
              rw [ow (w := .b8) (i := 2) (by decide) z1, ow (w := .b8) (i := 1) (by decide) z2]
          · refine and_facts (one_holds (le_fact (Nat.le_refl _))) (one_holds (le_fact ?_))
            show ((V.new 0).val ε - (V.new 0).val ε).toNat ≤ _
            rw [UInt64.sub_self]; exact Nat.zero_le _
        · exact clock_met Sv R u0 rfl h
      · unfold openNeedB at h
        simp only [Bool.or_eq_true] at h
        rcases h with ((((h | h) | h) | h) | h) | h
        · refine plain_met (make_facts (t := 2) (fun e => ?_) (ow (w := .b8) (i := 0) (by decide) payer.empty) (ow (w := .b1) (i := 0) (by decide) signs) (fun j hj => ow (w := .b8) (i := 1) (by decide) (free.owner j hj)) (ow (w := .b8) (i := 1) (by decide) free.empty)) h
          have e : UInt64.ofNat (ε.base 1 + 0) = .ofNat (ε.base 2 + 0) := e
          have e := congrArg UInt64.toNat e
          have := base (i := 0) (by decide); have := base (i := 1) (by decide)
          rw [bp1, bp2, lit_toNat (by omega), lit_toNat (by omega)] at e
          exact four 0 1 (by decide) (by decide) (by decide) (by simpa using e)
        · exact at_met Sv T W B eb e0 (Ks := [0, 1, 2, 3]) (who := id) R (v := 0) (r := 1) (q := rData) (o := iNamespace) (n := 32) ⟨by decide, rfl, by decide⟩ (by decide) (by decide) (by rw [bd]; omega) (by decide) (by decide) (by rw [ns]) at_
            (by rw [h]; rfl)
        · exact at_met Sv T W B eb e0 (Ks := [0, 1, 2, 3]) (who := id) R (v := 0) (r := 1) (q := rData) (o := iNamespace) (n := 32) ⟨by decide, rfl, by decide⟩ (by decide) (by decide) (by rw [bd]; omega) (by decide) (by decide) (by rw [ns]) at_
            (by rw [h, Bool.or_true])
        · exact rent_met Rn R u0 rfl h
        · exact rent_facts (t := 2) (cost := vaultCost per) Rn R u0 rfl b0 h3 h4 vr (by rw [← hper]; rfl) h
        · have kr : dgOf ε.g0 (.ofNat (ε.base 2 + aKey)) = keyOf_ g A 1 := by unfold keyOf_; rw [bp2, e0]
          refine make_for_met Py Sv T R gd u0 rfl (z := 4) (by decide) (by decide) up ⟨by decide, by decide, by decide⟩ (by decide) (by decide) (by decide) (cr ⟨by decide, by decide⟩) (by decide) (by rw [bp1]; exact (base (i := 0) (by decide)).2) (by rw [bd]; omega)
            brp (by rw [bp2]; exact (base (i := 1) (by decide)).2.2) (by rw [bp1]; exact (base (i := 0) (by decide)).2.2) pI (by rw [kv, kr, ns, e0]; exact at_)
            (by rw [bp4]; exact ⟨(base (i := 3) (by decide)).2.1, (base (i := 3) (by decide)).2.2, by rw [e0]; exact sys⟩) (by rw [bp2, e0]; exact free) (by rw [bp1, e0]; exact payer) (by rw [bp1, e0]; exact signs)
            (x := x) (y := lr) (by rw [bp1, e0]; exact hx) (by rw [bp2, e0]; exact lr1) (fun log pay two ok lg => ?_) h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
          obtain ⟨⟨ri, rfl⟩, rfl⟩ := ok
          have py := pay_told (k := .ofNat (vaultLen + 128)) (r := 7) (t := 2) (c3 := c3) h4 vr (cost_told (k := .ofNat (vaultLen + 128)) (cost := vaultCost per) Rn h3 (rent_in Rn R u0 rfl b0 ri lg).1 (by rw [← hper]; rfl))
          rw [cost] at py
          split at py
          · rename_i z; rw [ite_eq_left z]; have := py.1; have := py.2; omega
          · rename_i z; rw [ite_eq_right z]; exact py
      · exact hash_met Sv R u0 rfl h
  -- One part after another.
  have piece : ∀ {ss : List Stm} {a : Way} {r : Way × List Need} {ok : Need → Bool} {ε : Env} {m : GuestMem}, openIs ss a r ok = true → (∀ x ∈ r.2, ok x = true → (x ∈ openA.2 ∧ openNeedA x = true ∨ openNeedB c3 c4 x = true ∨ x.isHash (claimU id) (capOf openLen) = true)) →
      Good ε → Stood S ε (claimU id) (capOf openLen) a m → ∃ ε' m', Good ε' ∧ Thrus S 1 ss m m' ∧ Stood S ε' (claimU id) (capOf openLen) r.1 m' := fun {ss a r ok ε m} h im a' st => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨ε', m', G, -, r', st'⟩ := walks_goes T Y ss (b := r.1) (l := r.2) (of_decide_eq_true h1) st fun ε' G x hx => mets (grows a' G) (st.reach.grows G) (st.ground.grows G) x (im x hx (List.all_eq_true.mp h2 x hx))
    exact ⟨ε', m', grows a' G, r', st'⟩
  have bare : ∀ {ε : Env} {a : Way} {m : GuestMem} (ps : List Bool), Stood S ε (claimU id) (capOf openLen) a m → Stood S ε (claimU id) (capOf openLen) (a.bare ps) m := fun ps st => by
    have t := st.tight; simp only [Trail.tight, Sym.scoped, Bool.and_eq_true] at t
    exact ⟨⟨st.holds.flat, st.holds.flat0, st.holds.lay, st.holds.reads, st.holds.frame, fun _ h => by cases h⟩, st.ground, st.reach, st.log, st.evs, by
      simp only [Trail.tight, Sym.scoped, Way.bare, List.all_nil, Bool.and_true, Bool.and_eq_true]; exact ⟨⟨t.1.1.1, t.1.2⟩, t.2⟩⟩
  obtain ⟨ε1, m1, g1, r1, s1⟩ := piece openA_is (fun _ m h => .inl ⟨m, h⟩) (show Good _ from ⟨rfl, rfl⟩) st0
  obtain ⟨ε2, m2, g2, r2, s2⟩ := piece (openB_is c3 c4) (fun _ _ h => .inr (.inl h)) g1 (bare [c3, c4, c4] s1)
  obtain ⟨hc, tg⟩ := Bool.and_eq_true_iff.1 (openC_is c3 c4)
  obtain ⟨ε3, m3, g3, r3, s3⟩ := piece hc (fun _ _ h => .inr (.inr h)) g2 (bare [] s2)
  obtain ⟨tl, tg⟩ := Bool.and_eq_true_iff.1 tg
  obtain ⟨tl, ri⟩ := Bool.and_eq_true_iff.1 tl
  have most : ((madeLam (.ofNat (vaultLen + 128)) 7 c3 c4 2).val ε3).toNat ≤ lr.toNat + (vaultCost per).toNat :=
    made_lam h4 (old_word (w := .b8) (i := 1) g3.1 g3.2 (by decide) lr1) (cost_told (k := .ofNat (vaultLen + 128)) (cost := vaultCost per) Rn h3 (rent_in Rn s3.reach (by decide) rfl (by rw [g3.1]; rfl) ri s3.log).1 (by rw [← hper]; rfl)) (by rw [cost]; omega)
  have lams := s3.holds.word s3.reach (w := .b8) (r := 2) (o := aLamports) (by decide) (by decide) (by decide) (of_decide_eq_true tl)
  rw [show ε3.at_ 2 aLamports = .ofNat (A 1 + aLamports) by unfold Env.at_; rw [g3.1]; exact congrArg (fun a => UInt64.ofNat (a + _)) (base_acct (i := 1) (by decide))] at lams
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at tg
  obtain ⟨⟨⟨⟨tg, t1⟩, t2⟩, t3⟩, cl, hcl, ⟨⟨n1, n2⟩, n3⟩, n4⟩ := tg
  have hs := openC_has c3 c4
  unfold openHas at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hs
  obtain ⟨⟨⟨h1, h2⟩, h2b⟩, h2c⟩ := hs
  have here : ∀ {o : Nat} {v : V}, aData + o + 8 ≤ aData + growth → Sym.look .b8 2 (aData + o) (openC c3 c4).1.sym.cells = some v → dw m3 (A 1) o = some (v.val ε3) := fun {o v} ho hl => by
    have := s3.holds.word s3.reach (w := .b8) (r := 2) (o := aData + o) (by decide) (by exact ho) (by exact ho) hl
    rwa [show ε3.at_ 2 (aData + o) = .ofNat (A 1 + (aData + o)) by unfold Env.at_; rw [g3.1]; exact congrArg (fun a => UInt64.ofNat (a + _)) (base_acct (i := 1) (by decide))] at this
  have there : ∀ {o : Nat}, o + 8 ≤ openLen → wd g (D + o) = some ((V.old .b8 rData o).val ε3) := fun {o} ho => by
    have l := load_word B.flat (w := .b8) (a := .ofNat (D + o)) fun k hk => by have := rd (o + k) (by simp only [size] at hk; omega); rwa [ofNat_add, ← Nat.add_assoc, ← ofNat_add] at this
    show g.load .b8 (.ofNat (D + o)) = some ((ε3.g0.load .b8 (.ofNat (ε3.base rData + o))).getD 0)
    rw [g3.1, g3.2, show baseOf A D openLen rData = D from rfl, l]; rfl
  refine ⟨m3, Thru.of_list ?_, ends_of s3 g3.2 (by decide) rfl tg, ⟨_, here (by decide) t1, ?_⟩, ⟨_, here (by decide) t2, there (by decide)⟩, ⟨_, here (by decide) t3, there (by decide)⟩, ⟨_, _, lr1, lams, by rw [← hper]; exact most⟩, fun j hj => ⟨_, here (by have : vState = 286 := rfl; have : growth = 10240 := rfl; omega) (h1 j hj), there (by have : iState = 65 := rfl; omega)⟩, fun i hi ne => ?_⟩
  rotate_left
  rotate_left
  · -- Lamports of the others.
    obtain ⟨li, li1⟩ := W.there B hi (o := aLamports) (by decide)
    have back : ∀ {v : V}, Sym.look .b8 (i + 1) aLamports (openC c3 c4).1.sym.cells = some v → wd m3 (A i + aLamports) = some (v.val ε3) := fun {v} hl => by
      have := s3.holds.word s3.reach (w := .b8) (r := i + 1) (o := aLamports) (by have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
                                                                                  rcases this with rfl | rfl | rfl | rfl <;> decide) (by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide) (by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide) hl
      rwa [show ε3.at_ (i + 1) aLamports = .ofNat (A i + aLamports) by unfold Env.at_; rw [g3.1]; exact congrArg (fun a => UInt64.ofNat (a + _)) (base_acct (by omega))] at this
    have was : (V.old .b8 (i + 1) aLamports).val ε3 = li := old_word (w := .b8) (i := i) g3.1 g3.2 (by omega) li1
    rcases (by omega : i = 0 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
    · refine ⟨li, _, li1, back h2, ?_⟩
      cases hx.symm.trans li1
      have py := pay_told (k := .ofNat (vaultLen + 128)) (r := 7) (t := 2) (c3 := c3) (ε := ε3) h4 (old_word (w := .b8) (i := 1) g3.1 g3.2 (by decide) lr1)
        (cost_told (k := .ofNat (vaultLen + 128)) (cost := vaultCost per) Rn h3 (rent_in Rn s3.reach (by decide) rfl (by rw [g3.1]; rfl) ri s3.log).1 (by rw [← hper]; rfl))
      rw [cost] at py
      split at py
      · rename_i z
        rw [ite_eq_left z]
        show ((V.old .b8 1 aLamports).val ε3 - (payV (.ofNat (vaultLen + 128)) 7 c3 c4 2).val ε3).toNat ≤ _
        rw [show (V.old .b8 1 aLamports).val ε3 = x from was, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
      · rename_i z; rw [ite_eq_right z]; exact Nat.le_of_eq (congrArg UInt64.toNat was)
    · exact ⟨li, _, li1, back h2b, Nat.le_of_eq (congrArg UInt64.toNat was)⟩
    · exact ⟨li, _, li1, back h2c, Nat.le_of_eq (congrArg UInt64.toNat was)⟩
  rotate_left
  · -- The slot is the one that was told.
    obtain ⟨u, m', H, e, k⟩ := s3.log cl hcl
    rw [n1, n2] at e
    have Km := T.tidy sysClock _ [(0, 40)] u 0 m' H.flat rfl e
    have at0 : ε3.at_ 0 (clockAt - heap) = .ofNat clockAt := by unfold Env.at_; rw [H.lay.heap]; rfl
    have rm : Readable m' (.ofNat clockAt) (size .b8) := by unfold Readable; rw [Km.rd, H.frame.rd, ← at0]; exact s3.reach 0 (by decide) _ .b8 (by decide)
    have z := load_word Km.flat rm
    have := k 0 0 (clockAt - heap) n4
    rw [n3, at0, z] at this
    exact ⟨u, m', _, e, z, by rw [show (V.new 0).val ε3 = _ from this]; rfl⟩
  rw [open_text]
  exact r1.append (Thrus.append (a := [openMakes]) r2 r3)
end
#assert_std_axioms open_accepted
end SolanaLift.Vault
