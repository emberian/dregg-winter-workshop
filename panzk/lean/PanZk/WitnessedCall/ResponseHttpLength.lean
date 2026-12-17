import PanZk.WitnessedCall.ResponseHttpHeaders

/-! # `PanZk.WitnessedCall.ResponseHttpLength` — header lines of a response framed by `Content-Length`

The header check of a response whose body is framed by its length (RFC 9112 §6.2) rather than by
chunks: `readResponse` reads such a response when no field line is a `Transfer-Encoding` and the
first `Content-Length` is the decimal length of what follows the head (`decimal`, canonical: no
leading zero).

* `dec_run` on `(pos, len)`, carried `[sb, acc]`: one lane a byte, each a decimal digit, the value of
  the run after `acc` (`decC`).
* `http_hdr_cl` on `(cell, pos)`, carried `[sb, tb, tb2, want]`: one lane a header line, as
  `http_hdr` (`ResponseHttpHeaders.hdrProg`) reads them, then the empty line; no line is a
  `Transfer-Encoding`, and while `want` is nonzero, the first `Content-Length` line's value is a
  canonical decimal number of value `want - 1` (`dec_run`), after which `want` is `0`; the empty
  line requires `want = 0`, so a list that reaches it from a nonzero `want` has such a line
  (`hdrClC`). -/

namespace PanZk.WitnessedCall.Resp

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text

set_option autoImplicit false

/-! ## 1. Decimal numbers -/

/-- An ASCII decimal digit. -/
def isDigitB (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-- The value of a run of decimal digits after `acc`. -/
def decFold (acc : Nat) (l : Bytes) : Nat := l.foldl (fun a c => 10 * a + (c - 48)) acc

theorem digitChar_toNat : ∀ d < 10, (Nat.digitChar d).toNat = 48 + d := by decide

theorem decimal_digit (d : Nat) (h : d < 10) : decimal d = [48 + d] := by
  unfold decimal
  rw [Nat.toDigits_of_lt_base h]
  simp [digitChar_toNat d h]

theorem decimal_snoc (n d : Nat) (hn : 0 < n) (hd : d < 10) :
    decimal (10 * n + d) = decimal n ++ [48 + d] := by
  unfold decimal
  rw [← Nat.toDigits_append_toDigits (by decide) hn hd, Nat.toDigits_of_lt_base hd]
  simp [digitChar_toNat d hd]

theorem decFold_append (acc : Nat) (l r : Bytes) : decFold acc (l ++ r) = decFold (decFold acc l) r := by
  simp [decFold, List.foldl_append]

theorem decFold_ge (l : Bytes) : ∀ acc, acc ≤ decFold acc l := by
  induction l with
  | nil => intro acc; exact Nat.le_refl _
  | cons c l ih =>
    intro acc
    have := ih (10 * acc + (c - 48))
    simp only [decFold, List.foldl_cons] at this ⊢
    omega

/-- **A canonical run of decimal digits is the decimal form of its value**: digits, not empty, and
no leading zero unless it is the single digit `0`. -/
theorem decimal_decFold : ∀ (k : Nat) (l : Bytes), l.length = k → l.all isDigitB = true → l ≠ [] →
    (l.head? ≠ some 48 ∨ l.length = 1) → decimal (decFold 0 l) = l := by
  intro k
  induction k with
  | zero => intro l hk _ hne; exact absurd (List.eq_nil_of_length_eq_zero hk) hne
  | succ k ih =>
    intro l hk hd _ hc
    rcases List.eq_nil_or_concat l with h | ⟨xs, c, rfl⟩
    · subst h; simp at hk
    · simp only [List.concat_eq_append] at hk hd hc ⊢
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hd
      have hcd : 48 ≤ c ∧ c ≤ 57 := by simpa [isDigitB] using hd.2
      rw [decFold_append]
      have e1 : decFold (decFold 0 xs) [c] = 10 * decFold 0 xs + (c - 48) := rfl
      rw [e1]
      by_cases hx : xs = []
      · subst hx
        rw [show decFold 0 [] = 0 from rfl, Nat.mul_zero, Nat.zero_add, decimal_digit (c - 48) (by omega),
          show 48 + (c - 48) = c by omega]
        rfl
      · obtain ⟨x, r, rfl⟩ : ∃ x r, xs = x :: r := List.exists_cons_of_ne_nil hx
        have hx48 : x ≠ 48 := by
          rcases hc with h | h
          · simpa using h
          · simp at h
        have hxd : 48 ≤ x ∧ x ≤ 57 := by
          have := List.all_eq_true.mp hd.1 x (by simp)
          simpa [isDigitB] using this
        have hpos : 0 < decFold 0 (x :: r) := by
          have := decFold_ge r (10 * 0 + (x - 48))
          simp only [decFold, List.foldl_cons] at this ⊢
          omega
        rw [decimal_snoc _ _ hpos (by omega),
          ih (x :: r) (by simp at hk ⊢; omega) hd.1 (by simp) (Or.inl (by simpa using hx48)),
          show 48 + (c - 48) = c by omega]

/-! ## 2. `dec_run` -/

/-- `dec_run` on `(pos, len)`, carried `[sb, acc]`. -/
def decProg (id : Nat) : SemM (W .u64) := do
  let pos ← arg0W
  let len ← arg1W
  let sb ← carryInW 0
  let acc ← carryInW 1
  let more ← neZeroW len
  let b ← byteAtW sb pos
  let k48 ← constW 48#64
  let d ← subW b k48
  let k10 ← constW 10#64
  let dig ← ltW d k10
  let lim ← constW (BitVec.ofNat 64 (2 ^ 56))
  let small ← ltW acc lim
  let ok0 ← andW dig small
  let nm ← notW more
  let ok ← orW nm ok0
  requireW ok
  let a8 ← shlW acc 3
  let a2 ← shlW acc 1
  let a10 ← addW a8 a2
  let acc1 ← addW a10 d
  let pos1 ← addKW pos 1#64
  let len1 ← subKW len 1#64
  let sid ← constW (BitVec.ofNat 64 id)
  let ret ← withGuard more (callW sid pos1 len1 [sb, acc1])
  muxW more ret acc

def decSrc (id : Nat) : SemSrc := SemM.regionC id "dec_run" 1 2 (decProg id)

/-- `dec_run` on `(pos, len)`, carried `[sb, acc]`: the `len` bytes from `pos` are decimal digits,
and the value is that of the run after `acc`. -/
def decC : RegionContract
  | mem, pos, len, [sb, acc], ret => pos.toNat + len.toNat < 2 ^ 62 → acc.toNat < 2 ^ 60 →
      (streamBytes mem sb pos.toNat len.toNat).all isDigitB = true ∧
        ret.toNat = decFold acc.toNat (streamBytes mem sb pos.toNat len.toNat)
  | _, _, _, _, _ => True

theorem dec_satisfies (book : SemBook) (id : Nat) (hid : id < 2 ^ 64) (C : BookContracts book)
    (hC : C id = decC) (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (decSrc id) := by
  refine region2 book sponge C id "dec_run" (decProg id) ?_
  intro mem a0 a1 sb acc V es h0 h1 h2 h3
  simp only [decProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (SemBWP.of_semWP (wp_neZeroW (by dsimp only; omega))).step ?_
  intro more n1 _ _ ⟨hn1, hmore, _, hmorev⟩
  refine (bwp_byteAtW (by dsimp only; omega) (by dsimp only; omega)).step ?_
  intro b n2 _ _ ⟨hn2, hb, hbv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k48 n3 _ _ ⟨hn3, hk48, _, hk48v⟩
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).step ?_
  intro d n4 _ _ ⟨hn4, hd, _, hdv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k10 n5 _ _ ⟨hn5, hk10, _, hk10v⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro dig n6 _ _ ⟨hn6, hdig, _, hdigv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro lim n7 _ _ ⟨hn7, hlim, _, hlimv⟩
  refine (SemBWP.of_semWP (wp_ltW (by dsimp only; omega) (by omega))).step ?_
  intro small n8 _ _ ⟨hn8, hsmall, _, hsmallv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro ok0 n9 _ _ ⟨hn9, hok0, _, hok0v⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nm n10 _ _ ⟨hn10, hnm, _, hnmv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro ok n11 _ _ ⟨hn11, hok, _, hokv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n12 _ _ ⟨hn12, _, hreq⟩
  refine (SemBWP.of_semWP (wp_shlW (by dsimp only; omega))).step ?_
  intro a8 n13 _ _ ⟨hn13, ha8, _, ha8v⟩
  refine (SemBWP.of_semWP (wp_shlW (by dsimp only; omega))).step ?_
  intro a2 n14 _ _ ⟨hn14, ha2, _, ha2v⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro a10 n15 _ _ ⟨hn15, ha10, _, ha10v⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro acc1 n16 _ _ ⟨hn16, hacc1, _, hacc1v⟩
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro pos1 n17 _ _ ⟨hn17, hpos1, _, hpos1v⟩
  refine (SemBWP.of_semWP (wp_subKW (by dsimp only; omega))).step ?_
  intro len1 n18 _ _ ⟨hn18, hlen1, _, hlen1v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n19 _ _ ⟨hn19, hsid, _, hsidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro ret n20 _ hn20 hret hretT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by dsimp only; omega))).weaken ?_
  intro out n21 _ _ ⟨_, _, _, houtv⟩
  -- the contract
  intro hpl hacc
  simp only [h0, h1, h2, h3] at hbv hmorev hdv hsmallv ha8v ha2v hpos1v hlen1v houtv
  rw [houtv, hmorev, maskOf_getLsbD_zero]
  by_cases hz : a1 = 0#64
  · subst hz; simp [decFold, streamBytes]
  · have hmb : (V more.id).getLsbD 0 = true := by rw [hmorev, maskOf_getLsbD_zero]; simpa using hz
    simp only [ne_eq, hz, not_false_eq_true, decide_true, ite_true]
    have hok := hreq rfl
    rw [hokv, BitVec.getLsbD_or, hnmv, not_bit, hmb, hok0v, BitVec.getLsbD_and, hdigv, hsmallv,
      maskOf_getLsbD_zero, maskOf_getLsbD_zero, hlimv, hk10v] at hok
    simp at hok
    obtain ⟨hdig10, hsm⟩ := hok
    obtain ⟨m, hm⟩ : ∃ m, a1.toNat = m + 1 := ⟨a1.toNat - 1, by
      have : a1.toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
      omega⟩
    have hsbv := streamByte_lt mem sb a0.toNat
    -- the digit
    obtain ⟨B, hB⟩ : ∃ B, B = streamByte mem sb a0.toNat := ⟨_, rfl⟩
    rw [← hB] at hbv hsbv
    have hBd : 48 ≤ B ∧ B ≤ 57 ∧ (V d.id).toNat = B - 48 := by
      have hdv' : (V d.id).toNat = (2 ^ 64 - 48 + B) % 2 ^ 64 := by
        rw [hdv, hbv, hk48v, BitVec.toNat_sub, toNat_ofNat_lt B (by omega)]; rfl
      rw [hdv'] at hdig10 ⊢
      by_cases h48 : 48 ≤ B
      · refine ⟨h48, ?_, ?_⟩
        · have : (2 ^ 64 - 48 + B) % 2 ^ 64 = B - 48 := by omega
          rw [this] at hdig10; omega
        · omega
      · exfalso
        have : (2 ^ 64 - 48 + B) % 2 ^ 64 = 2 ^ 64 - 48 + B := Nat.mod_eq_of_lt (by omega)
        rw [this] at hdig10; omega
    obtain ⟨hB48, hB57, hdN⟩ := hBd
    have hacc1N : (V acc1.id).toNat = 10 * acc.toNat + (B - 48) := by
      have h8 : (acc <<< (3 : UInt8).toNat).toNat = 8 * acc.toNat := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
          show acc.toNat * 2 ^ 3 < 2 ^ 64; omega)]
        show acc.toNat * 2 ^ 3 = 8 * acc.toNat; omega
      have h2 : (acc <<< (1 : UInt8).toNat).toNat = 2 * acc.toNat := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
          show acc.toNat * 2 ^ 1 < 2 ^ 64; omega)]
        show acc.toNat * 2 ^ 1 = 2 * acc.toNat; omega
      have h10 : (V a10.id).toNat = 10 * acc.toNat := by
        rw [ha10v, ha8v, ha2v, toNat_add_lt _ _ (by rw [h8, h2]; omega), h8, h2]; omega
      rw [hacc1v, toNat_add_lt _ _ (by rw [h10, hdN]; omega), h10, hdN]
    have hc := hretT hmb
    simp only [hsidv, toNat_ofNat_lt _ hid, hC, decC, List.map_cons, List.map_nil, h2] at hc
    have e1 : (a0 + 1#64).toNat = a0.toNat + 1 := toNat_addK a0 1 (by omega)
    rw [hpos1v, hlen1v, e1, toNat_sub_one a1 hz, hm, Nat.add_sub_cancel, hacc1N] at hc
    obtain ⟨hall, hval⟩ := hc (by omega) (by omega)
    rw [hm, streamBytes_succ, ← hB]
    refine ⟨?_, ?_⟩
    · simp only [List.all_cons, hall, Bool.and_true]
      simp [isDigitB, hB48, hB57]
    · rw [hval]; rfl

/-! ## 3. `http_hdr_cl` -/

theorem hdrCl_split (R a P NL VL : Nat) (hP : P = a) (h : P + NL + 2 + VL + 2 ≤ R) :
    R - a = (NL + 2 + VL + 2) + (R - (P + NL + 2 + VL + 2)) := by omega

theorem hdrCl_assoc (P NL VL : Nat) : P + (NL + 2 + VL + 2) = P + NL + 2 + VL + 2 := by omega

theorem hdrCl_lt (P NL VL : Nat) (h1 : P < 2 ^ 60) (h2 : NL < 2 ^ 60) (h3 : VL < 2 ^ 60) :
    P + NL + 2 + VL < 2 ^ 62 := by omega

/-- `http_hdr_cl` on `(cell, pos)`, carried `[sb, tb, tb2, want]`, with `dec_run` at `decId`. -/
def hdrClProg (tx : TextIds) (decId id : Nat) : SemM (W .u64) := do
  let h ← arg0W
  let pos ← arg1W
  let sb ← carryInW 0
  let tb ← carryInW 1
  let tb2 ← carryInW 2
  let want ← carryInW 3
  let l ← constW limit
  requireLtW pos l
  let c0 ← consReadW h.toConsPtr
  let h1 ← addKW h 1#64
  let c1 ← consReadW h1.toConsPtr
  requireLtW c0.1 l
  requireLtW c1.1 l
  let isNil ← isZeroW c0.1
  let okName ← scanOkW tx sb tb2 pos c0.1 12
  let p1 ← addW pos c0.1
  let okSep ← mW sb p1 [58, 32]
  let p2 ← addKW p1 2#64
  let okVal ← scanOkW tx sb tb p2 c1.1 14
  let p3 ← addW p2 c1.1
  let okEnd ← mW sb p3 [13, 10]
  let k17 ← constW 17#64
  let l17 ← eqW c0.1 k17
  let isTE ← matchW true sb pos nTE l17
  let k14 ← constW 14#64
  let l14 ← eqW c0.1 k14
  let isCL ← matchW true sb pos nCL l14
  let pending ← neZeroW want
  let firstCL ← andW isCL pending
  let z ← constW 0#64
  let did ← constW (BitVec.ofNat 64 decId)
  let v ← withGuard firstCL (callW did p2 c1.1 [sb, z])
  let w1 ← subKW want 1#64
  let vOk ← eqW v w1
  let fb ← byteAtW sb p2
  let k48 ← constW 48#64
  let lead0 ← eqW fb k48
  let one ← constW 1#64
  let single ← eqW c1.1 one
  let nlead ← notW lead0
  let canon ← orW nlead single
  let vNz ← neZeroW c1.1
  let d1 ← andW vOk canon
  let d2 ← andW d1 vNz
  let nf ← notW firstCL
  let clOk ← orW nf d2
  let notTE ← notW isTE
  let o1 ← andW okName okSep
  let o2 ← andW o1 okVal
  let o3 ← andW o2 okEnd
  let o4 ← andW o3 notTE
  let lineOk ← andW o4 clOk
  let okBlank ← mW sb pos [13, 10]
  let done ← isZeroW want
  let blankOk ← andW okBlank done
  let ok ← muxW isNil blankOk lineOk
  requireW ok
  let want1 ← muxW isCL z want
  let p4 ← addKW p3 2#64
  let cons ← notW isNil
  let sid ← constW (BitVec.ofNat 64 id)
  let r ← withGuard cons (callW sid c0.2 p4 [sb, tb, tb2, want1])
  let pe ← addKW pos 2#64
  muxW isNil pe r

def hdrClSrc (tx : TextIds) (decId id : Nat) : SemSrc :=
  SemM.regionC id "http_hdr_cl" 1 4 (hdrClProg tx decId id)

/-- `http_hdr_cl` on `(cell, pos)`, carried `[sb, tb, tb2, want]`: from `pos` the stream holds
header lines and the empty line; none is a `Transfer-Encoding`; when `want` is nonzero, the first
`Content-Length` among them has the value `decimal (want - 1)`. -/
def hdrClC : RegionContract
  | mem, _, pos, [sb, tb, tb2, want], ret => TableOk mem tb → TableFor respStep mem tb2 →
      ∃ hs : List (Bytes × Bytes), (∀ x ∈ hs, HeaderOk x) ∧ pos.toNat ≤ ret.toNat ∧
        ret.toNat < 2 ^ 60 + 2 ∧
        streamBytes mem sb pos.toNat (ret.toNat - pos.toNat) = hs.flatMap headerLine ++ [13, 10] ∧
        hs.find? (fun x => lower x.1 = nTE) = none ∧
        (want ≠ 0#64 → (hs.find? fun x => lower x.1 = nCL).map (·.2) = some (decimal (want.toNat - 1)))
  | _, _, _, _, _ => True

theorem hdrCl_satisfies (book : SemBook) (tx : TextIds) (htx : tx.part < 2 ^ 64) (decId id : Nat)
    (hdid : decId < 2 ^ 64) (hid : id < 2 ^ 64) (C : BookContracts book) (hCp : C tx.part = partC)
    (hCd : C decId = decC) (hC : C id = hdrClC) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (hdrClSrc tx decId id) := by
  obtain ⟨hte, hcl, _, hte17, hcl14, _⟩ := names_ok
  refine region4 book sponge C id "http_hdr_cl" (hdrClProg tx decId id) ?_
  intro mem a0 a1 sb tb tb2 want V es h0 h1 h2 h3 h4 h5
  simp only [hdrClProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (Classical.em (TableOk mem tb)).elim (fun htab => ?_)
    (fun hn => ⟨fun _ _ _ _ _ _ => fun h _ => absurd h hn⟩)
  refine (Classical.em (TableFor respStep mem tb2)).elim (fun htab2 => ?_)
    (fun hn => ⟨fun _ _ _ _ _ _ => fun _ h => absurd h hn⟩)
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n1 _ _ ⟨hn1, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by dsimp only; omega) (by omega))).step ?_
  intro _ n2 _ _ ⟨hn2, _, hposlt⟩
  refine (bwp_consReadW (by show 0 < _; omega)).step ?_
  intro c0 n3 _ _ ⟨hn3, hc00, hc01, hc0T, _⟩
  obtain ⟨hc00v, hc01v⟩ := hc0T rfl
  change V c0.1.id = (mem (V 0)).1 at hc00v
  change V c0.2.id = (mem (V 0)).2 at hc01v
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro hh1 n4 _ _ ⟨hn4, hhh1, _, hhh1v⟩
  refine (bwp_consReadW (p := hh1.toConsPtr) (by exact hhh1)).step ?_
  intro c1 n5 _ _ ⟨hn5, hc10, hc11, hc1T, _⟩
  obtain ⟨hc10v, _⟩ := hc1T rfl
  change V c1.1.id = (mem (V hh1.id)).1 at hc10v
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n6 _ _ ⟨hn6, _, hnllt⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n7 _ _ ⟨hn7, _, hvllt⟩
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro isNil n8 _ _ ⟨hn8, hisNil, _, hisNilv⟩
  refine (bwp_scanOkW tx htx hCp respStep respStep_lt 12 (by decide) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by omega) (by simpa [h4] using htab2)).step ?_
  intro okName n9 _ _ ⟨hn9, hokName, hokNamev⟩
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro p1 n10 _ _ ⟨hn10, hp1, _, hp1v⟩
  refine (bwp_mW' [58, 32] (by dsimp only; omega) (by omega) (by decide)).step ?_
  intro okSep n11 _ _ ⟨hn11, hokSep, hokSepv⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p2 n12 _ _ ⟨hn12, hp2, _, hp2v⟩
  refine (bwp_scanOkW tx htx hCp strScanStep strScanStep_lt 14 (by decide) (by dsimp only; omega)
    (by dsimp only; omega) (by omega) (by omega) (by simpa [h3] using htab)).step ?_
  intro okVal n13 _ _ ⟨hn13, hokVal, hokValv⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro p3 n14 _ _ ⟨hn14, hp3, _, hp3v⟩
  refine (bwp_mW' [13, 10] (by dsimp only; omega) (by omega) (by decide)).step ?_
  intro okEnd n15 _ _ ⟨hn15, hokEnd, hokEndv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k17 n16 _ _ ⟨hn16, hk17, _, hk17v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro l17 n17 _ _ ⟨hn17, hl17, _, hl17v⟩
  refine (bwp_matchW true nTE _ l17 n17 _ (by dsimp only; omega) (by dsimp only; omega) hl17 hte).step ?_
  intro isTE n18 _ _ ⟨hn18, hisTE, hisTEv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k14 n19 _ _ ⟨hn19, hk14, _, hk14v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro l14 n20 _ _ ⟨hn20, hl14, _, hl14v⟩
  refine (bwp_matchW true nCL _ l14 n20 _ (by dsimp only; omega) (by dsimp only; omega) hl14 hcl).step ?_
  intro isCL n21 _ _ ⟨hn21, hisCL, hisCLv⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by dsimp only; omega))).step ?_
  intro pending n22 _ _ ⟨hn22, hpending, _, hpendingv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro firstCL n23 _ _ ⟨hn23, hfirstCL, _, hfirstCLv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n24 _ _ ⟨hn24, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro did n25 _ _ ⟨hn25, hdidw, _, hdidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro v n26 _ hn26 hv hvT _
  refine (SemBWP.of_semWP (wp_subKW (by dsimp only; omega))).step ?_
  intro w1 n27 _ _ ⟨hn27, hw1, _, hw1v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro vOk n28 _ _ ⟨hn28, hvOk, _, hvOkv⟩
  refine (bwp_byteAtW (by dsimp only; omega) (by omega)).step ?_
  intro fb n29 _ _ ⟨hn29, hfb, hfbv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k48 n30 _ _ ⟨hn30, hk48, _, hk48v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro lead0 n31 _ _ ⟨hn31, hlead0, _, hlead0v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro one n32 _ _ ⟨hn32, hone, _, honev⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro single n33 _ _ ⟨hn33, hsingle, _, hsinglev⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nlead n34 _ _ ⟨hn34, hnlead, _, hnleadv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro canon n35 _ _ ⟨hn35, hcanon, _, hcanonv⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro vNz n36 _ _ ⟨hn36, hvNz, _, hvNzv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro d1 n37 _ _ ⟨hn37, hd1, _, hd1v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro d2 n38 _ _ ⟨hn38, hd2, _, hd2v⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nf n39 _ _ ⟨hn39, hnf, _, hnfv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro clOk n40 _ _ ⟨hn40, hclOk, _, hclOkv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro notTE n41 _ _ ⟨hn41, hnotTE, _, hnotTEv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro o1 n42 _ _ ⟨hn42, ho1, _, ho1v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro o2 n43 _ _ ⟨hn43, ho2, _, ho2v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro o3 n44 _ _ ⟨hn44, ho3, _, ho3v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro o4 n45 _ _ ⟨hn45, ho4, _, ho4v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro lineOk n46 _ _ ⟨hn46, hlineOk, _, hlineOkv⟩
  refine (bwp_mW' [13, 10] (by dsimp only; omega) (by dsimp only; omega) (by decide)).step ?_
  intro okBlank n47 _ _ ⟨hn47, hokBlank, hokBlankv⟩
  refine (SemBWP.of_semWP (wp_isZeroW (by dsimp only; omega))).step ?_
  intro done n48 _ _ ⟨hn48, hdone, _, hdonev⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro blankOk n49 _ _ ⟨hn49, hblankOk, _, hblankOkv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro ok n50 _ _ ⟨hn50, hok, _, hokv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n51 _ _ ⟨hn51, _, hreq⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by dsimp only; omega))).step ?_
  intro want1 n52 _ _ ⟨hn52, hwant1, _, hwant1v⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p4 n53 _ _ ⟨hn53, hp4, _, hp4v⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro cons n54 _ _ ⟨hn54, hcons, _, hconsv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n55 _ _ ⟨hn55, hsid, _, hsidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro r n56 _ hn56 hr hrT _
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro pe n57 _ _ ⟨hn57, hpe, _, hpev⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro ret n58 _ _ ⟨_, _, _, hretv⟩
  -- the contract
  intro _ _
  simp only [h0, h1, h2, h5] at hc00v hc01v hhh1v hokNamev hp1v hokSepv hp2v hokValv hp3v hokEndv hisTEv hisCLv hpendingv hw1v hfbv hokBlankv hdonev hwant1v hpev
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hokSepv hokEndv hokBlankv
  have hpos : a1.toNat < 2 ^ 60 := by
    have := hposlt rfl; simp only [h1, hlv, limit_toNat] at this; exact this
  have hnl : (mem a0).1.toNat < 2 ^ 60 := by
    have := hnllt rfl; rwa [hc00v, hlv, limit_toNat] at this
  have hvl : (mem (a0 + 1#64)).1.toNat < 2 ^ 60 := by
    have := hvllt rfl; rwa [hc10v, hhh1v, hlv, limit_toNat] at this
  rw [hhh1v] at hc10v
  obtain ⟨P, hP⟩ : ∃ P, P = a1.toNat := ⟨_, rfl⟩
  obtain ⟨NL, hNL⟩ : ∃ NL, NL = (mem a0).1.toNat := ⟨_, rfl⟩
  obtain ⟨VL, hVL⟩ : ∃ VL, VL = (mem (a0 + 1#64)).1.toNat := ⟨_, rfl⟩
  have hp1N : (V p1.id).toNat = P + NL := by
    rw [hp1v, hc00v, toNat_add_lt _ _ (by omega), ← hP, ← hNL]
  have hp2N : (V p2.id).toNat = P + NL + 2 := by
    rw [hp2v, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, toNat_addK _ 2 (by omega), hp1N]
  have hp3N : (V p3.id).toNat = P + NL + 2 + VL := by
    rw [hp3v, toNat_add_lt _ _ (by rw [hp2N, hc10v]; omega), hp2N, hc10v, ← hVL]
  have hp4N : (V p4.id).toNat = P + NL + 2 + VL + 2 := by
    rw [hp4v, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, toNat_addK _ 2 (by omega), hp3N]
  have hnilb : (V isNil.id).getLsbD 0 = decide ((mem a0).1 = 0#64) := by
    rw [hisNilv, maskOf_getLsbD_zero, hc00v]
  have hokb := hreq rfl
  rw [hokv] at hokb
  by_cases hz0 : (mem a0).1 = 0#64
  · -- the empty line
    rw [iteT (by rw [hnilb]; simpa using hz0), hblankOkv, BitVec.getLsbD_and, hdonev,
      maskOf_getLsbD_zero, hokBlankv (by omega)] at hokb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hokb
    obtain ⟨hblank, hdone⟩ := hokb
    rw [hretv, iteT (by rw [hnilb]; simpa using hz0), hpev]
    have hpeN : (a1 + 2#64).toNat = P + 2 := by
      rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, toNat_addK _ 2 (by omega), hP]
    rw [hpeN]
    refine ⟨[], fun _ h => by simp at h, by omega, by omega, ?_, rfl, fun h => absurd hdone h⟩
    rw [← hP] at hblank ⊢
    rw [show P + 2 - P = 2 by omega, hblank]; rfl
  · -- a header line
    have hnb : (V isNil.id).getLsbD 0 = false := by rw [hnilb]; simpa using hz0
    have hcb : (V cons.id).getLsbD 0 = true := by rw [hconsv, not_bit, hnb]; rfl
    have hNL0 : NL ≠ 0 := fun h0 => hz0 (BitVec.eq_of_toNat_eq (by rw [← hNL, h0]; rfl))
    rw [iteF (by rw [hnb]; decide), hlineOkv, BitVec.getLsbD_and, ho4v, BitVec.getLsbD_and, ho3v,
      BitVec.getLsbD_and, ho2v, BitVec.getLsbD_and, ho1v, BitVec.getLsbD_and, hnotTEv, not_bit,
      hclOkv, BitVec.getLsbD_or, hnfv, not_bit] at hokb
    simp only [Bool.and_eq_true] at hokb
    obtain ⟨⟨⟨⟨⟨hName, hSep⟩, hVal⟩, hEnd⟩, hNotTE⟩, hCl⟩ := hokb
    -- the line's bytes
    obtain ⟨N, hNdef⟩ : ∃ N, N = streamBytes mem sb P NL := ⟨_, rfl⟩
    obtain ⟨Vb, hVdef⟩ : ∃ Vb, Vb = streamBytes mem sb (P + NL + 2) VL := ⟨_, rfl⟩
    have hNrun : scanRun respStep 12 N = 12 := by
      rw [hokNamev (by rw [hc00v]; omega), hc00v, ← hNL, ← hP, ← hNdef] at hName
      exact of_decide_eq_true hName
    have hNt : N.all isTchar = true := (respRun_tchar N).mp hNrun
    have hsep : streamBytes mem sb (P + NL) 2 = [58, 32] := by
      rw [hokSepv (by omega), hp1N] at hSep; exact of_decide_eq_true hSep
    have hVrun : strScanRun 14 Vb = 14 := by
      rw [hokValv (by rw [hc10v]; omega), hp2N, hc10v, ← hVL, ← hVdef] at hVal
      exact of_decide_eq_true hVal
    have hVp : Vb.all isPrint = true := by
      rw [List.all_eq_true]; intro x hx
      have := (strScan_header_iff Vb).mp hVrun x hx
      simp [isPrint]; omega
    have hcrlf : streamBytes mem sb (P + NL + 2 + VL) 2 = [13, 10] := by
      rw [hokEndv (by omega), hp3N] at hEnd; exact of_decide_eq_true hEnd
    have hline : streamBytes mem sb P (NL + 2 + VL + 2) = headerLine (N, Vb) := by
      rw [show NL + 2 + VL + 2 = NL + (2 + (VL + 2)) by omega, streamBytes_add, streamBytes_add,
        streamBytes_add, hsep, hcrlf, ← hNdef, ← hVdef]
      simp [headerLine]
    have hNok : HeaderOk (N, Vb) := ⟨by
      intro hN; have h' := congrArg List.length hN; rw [hNdef, streamBytes_length] at h'
      exact hNL0 (by simpa using h'), hNt, hVp⟩
    -- the names
    have hTEb : (V isTE.id).getLsbD 0 = decide (lower N = nTE) := by
      rw [hisTEv (by omega), hl17v, maskOf_getLsbD_zero, hc00v, hk17v,
        show (17#64 : BitVec 64) = BitVec.ofNat 64 17 from rfl, eqK_bit _ 17 (by decide), ← hNL, ← hP,
        ← hte17, name_bit, ← hNdef]
    have hCLb : (V isCL.id).getLsbD 0 = decide (lower N = nCL) := by
      rw [hisCLv (by omega), hl14v, maskOf_getLsbD_zero, hc00v, hk14v,
        show (14#64 : BitVec 64) = BitVec.ofNat 64 14 from rfl, eqK_bit _ 14 (by decide), ← hNL, ← hP,
        ← hcl14, name_bit, ← hNdef]
    rw [hTEb] at hNotTE
    have hnTE : ¬ lower N = nTE := by simpa using hNotTE
    have hfirstb : (V firstCL.id).getLsbD 0 = (decide (lower N = nCL) && decide (want ≠ 0#64)) := by
      rw [hfirstCLv, BitVec.getLsbD_and, hCLb, hpendingv, maskOf_getLsbD_zero]
    -- the rest of the lines
    have hc := hrT hcb
    rw [hsidv, toNat_ofNat_lt _ hid, hC] at hc
    simp only [List.map_cons, List.map_nil, h2, h3, h4, hc01v] at hc
    obtain ⟨hs, hhs, hle, hlt, hbytes, hfindTE, hfindCL⟩ := hc htab htab2
    rw [hp4N] at hle hbytes
    have hle' : a1.toNat ≤ (V r.id).toNat := by
      have : P ≤ P + NL + 2 + VL + 2 := by simp only [Nat.add_assoc]; exact Nat.le_add_right _ _
      rw [← hP]; exact Nat.le_trans this hle
    rw [hretv, iteF (by rw [hnb]; decide)]
    refine ⟨(N, Vb) :: hs, ?_, hle', hlt, ?_, ?_, ?_⟩
    · intro x hx; simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hNok
      · exact hhs x hx
    · rw [hdrCl_split _ _ P NL VL hP hle, streamBytes_add, ← hP, hline, hdrCl_assoc, hbytes]
      simp [List.flatMap_cons]
    · simp [hnTE, hfindTE]
    · intro hw0
      by_cases hCLN : lower N = nCL
      · -- the first `Content-Length`: its value is the canonical decimal `want - 1`
        have hfirst : (V firstCL.id).getLsbD 0 = true := by
          rw [hfirstb]; simp [hCLN, hw0]
        rw [hfirst] at hCl
        simp only [Bool.not_true, Bool.false_or] at hCl
        rw [hd2v, BitVec.getLsbD_and, hd1v, BitVec.getLsbD_and, hvOkv, hcanonv, BitVec.getLsbD_or,
          hnleadv, not_bit, hlead0v, hsinglev, hvNzv] at hCl
        simp only [maskOf_getLsbD_zero, Bool.and_eq_true, decide_eq_true_eq] at hCl
        obtain ⟨⟨hveq, hcan⟩, hvnz⟩ := hCl
        have hdec := hvT hfirst
        simp only [hdidv, toNat_ofNat_lt _ hdid, hCd, decC, List.map_cons, List.map_nil, h2, hzv,
          hc10v] at hdec
        rw [hp2N, ← hVL] at hdec
        obtain ⟨hdig, hval⟩ := hdec (hdrCl_lt P NL VL (by rw [hP]; exact hpos) (by rw [hNL]; exact hnl)
          (by rw [hVL]; exact hvl)) (by decide)
        rw [← hVdef] at hdig hval
        simp only [show (0#64 : BitVec 64).toNat = 0 from rfl] at hval
        have hVL0 : VL ≠ 0 := by
          intro h0; apply hvnz; rw [hc10v]
          exact BitVec.eq_of_toNat_eq (by rw [← hVL, h0]; rfl)
        have hVne : Vb ≠ [] := by
          intro hV; have := congrArg List.length hV; rw [hVdef, streamBytes_length] at this
          exact hVL0 (by simpa using this)
        have hlead : Vb.head? ≠ some 48 ∨ Vb.length = 1 := by
          obtain ⟨m, hm⟩ : ∃ m, VL = m + 1 := Nat.exists_eq_succ_of_ne_zero hVL0
          have hhead : Vb.head? = some (streamByte mem sb (P + NL + 2)) := by
            rw [hVdef, hm, streamBytes_succ]; rfl
          rw [hfbv, hp2N, hk48v] at hcan
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hcan
          rcases hcan with hc1 | hc1
          · left
            rw [hhead]
            intro he
            have he' : streamByte mem sb (P + NL + 2) = 48 := Option.some.inj he
            apply hc1
            rw [he']
          · right
            rw [hVdef, streamBytes_length, hVL, ← hc10v, hc1, honev]; rfl
        have hwN : want.toNat - 1 = decFold 0 Vb := by
          rw [← hval, hveq, hw1v, toNat_sub_one want hw0]
        have hdecV : decimal (want.toNat - 1) = Vb :=
          hwN ▸ decimal_decFold Vb.length Vb rfl hdig hVne hlead
        rw [hdecV]
        simp [hCLN]
      · -- another line: `want` is passed on
        have hwant1 : V want1.id = want := by
          rw [hwant1v, iteF (by rw [hCLb]; simpa using hCLN)]
        rw [hwant1] at hfindCL
        simpa [List.find?_cons, hCLN] using hfindCL hw0

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.decimal_decFold PanZk.WitnessedCall.Resp.dec_satisfies
  PanZk.WitnessedCall.Resp.hdrCl_satisfies
