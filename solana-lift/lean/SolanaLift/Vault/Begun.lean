-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.OpenAccepted
import SolanaLift.Vault.PaidOut

/-!
# A vault begins, and is sent something, by one transaction each

`anyone_opens`: whoever has what the account costs opens a vault, and that is one more step of the program's life, after which the vault's books are those of a port on its first day. `anyone_deposits`: whoever has the lamports
sends a live vault an entry, and the port has it. With `anyone_freezes` and `anyone_reclaims` a vault's whole life goes by such steps.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

section
variable {S₀ S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {I : Dg} {Vs : Dg → Prop} {W : World} {ns : List Passed} {data : List UInt8} {h : SyscallHandler} {m : GuestMem}

/-! ## What the handler finds -/

/-- The bytes of the instruction, where the handler finds them. -/
theorem began_data (N : Allowed W ns) (d : data.length < 2 ^ 20) (B : Begins W I ns data m) : bytesAt m (.ofNat (dataOf W ns)) data.length = data := by
  obtain ⟨F, -, -, -, b, -⟩ := input_laid (I := I) N d
  have := B.walked.low; have := B.walked.high
  have h0 : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  exact (B.kept.bytes (fun y hy => by cases List.mem_singleton.1 hy; rw [lit_toNat (by omega)]; simp only; omega) (by rw [lit_toNat (by omega)]; omega)).trans b
theorem data_part {D : Nat} {a b c : List UInt8} (e : bytesAt m (.ofNat D) data.length = data) (cut : data = a ++ (b ++ c)) : bytesAt m (.ofNat (D + a.length)) b.length = b := by
  rw [cut, List.length_append, List.length_append, bytes_add, bytes_add] at e
  have e := (List.append_inj e (bytesAt_length' _ _ _)).2
  have e := (List.append_inj e (bytesAt_length' _ _ _)).1
  rwa [ofNat_add] at e

theorem began_reads {g0 : GuestMem} {c D l : Nat} {A L : Nat → Nat} (B : Began g0 m c A L D l) (Wm : Whole m D l) {o n : Nat} (h : o + n ≤ l) : Readable m (.ofNat (D + o)) n := by
  obtain ⟨y, hy⟩ := Wm.input
  have := B.walked.low; have := B.walked.high
  have i0 : input = 17179869184 := rfl
  exact below_readable B.flat hy (by omega) (by omega) (.inl (by omega))

/-- Whether a new account signs, and is to be written. -/
theorem began_flags (N : Allowed W ns) (d : data.length < 2 ^ 20) (B : Begins W I ns data m) {i : Nat} {x : Dg} {s w : Bool} (hi : ns[i]? = some (Passed.new x s w)) :
    m.load .b1 (.ofNat (headOf W ns i + aSigner)) = some (if s then 1 else 0) ∧ m.load .b1 (.ofNat (headOf W ns i + aWritable)) = some (if w then 1 else 0) := by
  have il : i < ns.length := (List.getElem?_eq_some_iff.1 hi).1
  have e1 : headOf W ns i = slotAt W ns i := by unfold headOf; rw [hi]
  obtain ⟨F, -⟩ := input_laid (I := I) N d
  have small := B.small il
  rw [e1, show lenOf W ns i = (W x).len by unfold lenOf; rw [hi]] at small
  have sh := (input_shows (I := I) N d hi).keeps F B.kept small.1 (by omega)
  rw [e1]; exact ⟨sh.signs, sh.writes⟩

theorem began_plain (N : Allowed W ns) (d : data.length < 2 ^ 20) (B : Begins W I ns data m) {i : Nat} {x : Dg} {s : Bool} (hi : ns[i]? = some (Passed.new x s true)) (no : (W x).nobodys) (none_ : (W x).hw aLen = some 0) : Plain m (headOf W ns i) := by
  obtain ⟨-, -, lk, -⟩ := began_new N d B hi
  exact ⟨fun j hj => (lk.owner j hj).trans (no j hj), lk.len.trans none_, (began_flags N d B hi).2⟩

/-- The number of the instruction names its handler, so what a run of it left is that handler's. -/
theorem left_by (N : Allowed W ns) (d : data.length < 2 ^ 20) {op : Nat} {s : Stm} (hs : (op, s) ∈ handlers) (hd : data[0]? = some (.ofNat op)) (B : Begins W I ns data m) (wk : Walks S (inputOf W I ns data) m) {g' u : GuestMem} (t : Thru S 1 s m g')
    (lv : Leaves_ S m u) : u = g' := by
  obtain ⟨x, hx, tag, n, r⟩ := lv
  have small : ∀ y ∈ handlers, y.1 < 256 := fun y hy => of_decide_eq_true (List.all_eq_true.mp (show handlers.all (fun x => decide (x.1 < 256)) = true by decide) y hy)
  have pos : 0 < data.length := (List.getElem?_eq_some_iff.1 hd).1
  obtain ⟨F, -, Wh, -, bd, rd⟩ := input_laid (I := I) N d
  -- The word that the walk noted is the first byte of the data.
  obtain ⟨k, m0, t0, e0, v0, K1, w1_⟩ := wk
  have K0 : Keeps own_ (inputOf W I ns data) m0 := by obtain ⟨_, _, _, _, _, K, -⟩ := walked F e0; exact K
  have key : t0 = .ofNat op := by
    have hD : wd m0 dataAt = some (.ofNat (dataOf W ns)) := by rw [← B.walked.data]; exact (K1.wd K0.flat (by decide) (by decide)).symm
    rw [w1, ixd, ld_at hD, off_zero, UInt64.add_zero] at v0
    have e := (load_some K0.flat v0).2
    have low := B.walked.low; have high := B.walked.high
    have h0 : heap = 12884901888 := rfl
    have i0 : input = 17179869184 := rfl
    have by_ : (memOf m0).byte (.ofNat (dataOf W ns)) = .ofNat op := by
      rw [K0.byte _ fun ⟨y, hy, q1, q2⟩ => by cases List.mem_singleton.1 hy; rw [lit_toNat (by omega)] at q1 q2; simp only at q2; omega]
      have := congrArg (fun l : List UInt8 => l[0]?) bd
      rw [hd] at this
      simp only [bytesAt, List.getElem?_map, List.getElem?_range pos, Option.map_some, Option.some.injEq] at this
      rwa [show UInt64.ofNat (dataOf W ns) + UInt64.ofNat 0 = .ofNat (dataOf W ns) by simp] at this
    rw [e]; show ((memOf m0).byte _).toUInt64 = _
    rw [by_]
    have := small _ hs
    apply UInt64.toNat_inj.mp
    rw [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', lit_toNat (by omega)]; omega
  have same : UInt64.ofNat x.1 = .ofNat op := Option.some.inj (tag.symm.trans (w1_.trans (congrArg some key)))
  obtain rfl : x = (op, s) := handler_is hx hs same
  exact t.one r

theorem dg4_zeros : dg4 (fun _ => 0) = Dg.zero := rfl

/-! ## A vault is opened -/

/-- The transaction: who opens it, signing, and pays; the vault; the account of its bonds; and the System program. -/
def openSlots (who V bond : Dg) : List Passed := [.new who true true, .new V false true, .new bond false false, .new Dg.zero false false]

/-- The bonds' account `x`, as Solana has it: the Token program's, of the mint that the instruction names, and only `V` may move what it holds. -/
structure Bonds (x : Acc) (V : Dg) (data : List UInt8) : Prop where
  own : ∀ (j : Nat) (w : UInt64), tokenKey[j]? = some w → x.hw (aOwner + 8 * j) = some w
  size : x.hw aLen = some 165
  mint : ∀ j, j < 4 → x.w (8 * j) = some (wordIn data .b8 (iMint + 8 * j))
  holder : ∃ y : Nat → UInt64, (∀ j, j < 4 → x.w (32 + 8 * j) = some (y j)) ∧ dg4 y = V
  delegate : bytesAt x.g (.ofNat (x.a + (aData + 72))) 4 = [0, 0, 0, 0]
  state : bytesAt x.g (.ofNat (x.a + (aData + 108))) 1 = [1]
  closer : bytesAt x.g (.ofNat (x.a + (aData + 129))) 4 = [0, 0, 0, 0]

/-- A word of bytes that are known. -/
theorem word_in {D l o : Nat} {w : MemWidth} (F : Flat m) (e : bytesAt m (.ofNat D) l = data) (h : o + size w ≤ l) (r : Readable m (.ofNat (D + o)) (size w)) (low : D + l < 2 ^ 40) : m.load w (.ofNat (D + o)) = some (wordIn data w o) := by
  have full : Readable m (.ofNat (D + o)) (size w) := r
  rw [load_word F full]
  refine congrArg some ?_
  subst e
  have b : ∀ k, k < size w → (memOf m).byte (.ofNat (D + o) + .ofNat k) = (bytesAt m (.ofNat D) l).getD (UInt64.ofNat o + .ofNat k).toNat 0 := fun k hk => by
    rw [ofNat_add, ofNat_add, lit_toNat (by omega), List.getD_eq_getElem?_getD]
    simp only [bytesAt, List.getElem?_map, List.getElem?_range (show o + k < l by omega), Option.map_some, Option.getD_some]
    rw [ofNat_add, Nat.add_assoc]
  exact wordOf_two b

theorem zeros_b4 (F : Flat m) {p : Nat} (r : Readable m (.ofNat p) 4) (h : bytesAt m (.ofNat p) 4 = [0, 0, 0, 0]) : m.load .b4 (.ofNat p) = some 0 := by
  rw [load_word F (w := .b4) r]
  have := bytes_low m (.ofNat p)
  simp only [bytesAt, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [show UInt64.ofNat p + UInt64.ofNat 0 = .ofNat p by simp] at h0
  simp only [wordOf]
  rw [h0, show (memOf m).byte (.ofNat p + 1) = 0 from h1, show (memOf m).byte (.ofNat p + 2) = 0 from h2, show (memOf m).byte (.ofNat p + 3) = 0 from h3]
  rfl
theorem one_b1 (F : Flat m) {p : Nat} (r : Readable m (.ofNat p) 1) (h : bytesAt m (.ofNat p) 1 = [1]) : m.load .b1 (.ofNat p) = some 1 := by
  rw [load_word F (w := .b1) r]
  simp only [bytesAt, List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  rw [show UInt64.ofNat p + UInt64.ofNat 0 = .ofNat p by simp] at h
  simp only [wordOf]; rw [h]; rfl

/-- **A vault is opened by one transaction** of whoever signs it and has what the account costs: one more step of the program's life. Afterwards the vault is a port on its first day, which is the slot of that transaction, with the
lease and the slots past it that the instruction names, and no batch. Asked of the address are that nobody has an account there, whatever lamports somebody sent to it, and that it is no record's of a vault. -/
theorem anyone_opens {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) {Nt : Native Unit} {rs : List Past_} {clock now : Nat} (life : Life S₀ K Q I Vs out rs clock W)
    (st : Stands S₀ (WasTold K) K Q Nt I Vs rs.length clock W) (on : clock ≤ now) (host : Host S₀ S K I h now) (Sv : Serves S) (Py : Pays S I) {rate years : UInt64} (Rn : Rents S rate years) (cheap : (perByte rate years).toNat < 2 ^ 40)
    {who V bond : Dg} (vs : Vs V) (lone : ∀ U, Vs U → ∀ (t : Kind) (n : Nat), ¬ At S₀ Q I U t n V) (len : data.length = openLen) (op : data[0]? = some (.ofNat Life.opOpen)) (terms : termsFit data = true)
    (at_ : Derived S₀ I [tagB "SSQVAULT", dgB who, (data.drop iNamespace).take 32] V) (four : who ≠ V ∧ who ≠ bond ∧ who ≠ Dg.zero ∧ V ≠ bond ∧ V ≠ Dg.zero ∧ bond ≠ Dg.zero) (apart : Nowhere S₀ Q I Vs who) (sys : Nowhere S₀ Q I Vs Dg.zero)
    (payer : (W who).nobodys ∧ (W who).hw aLen = some 0) (free : (W V).nobodys ∧ (W V).hw aLen = some 0) (bonds : Bonds (W bond) V data) {x : UInt64} (hx : (W who).hw aLamports = some x) (has : (vaultCost (perByte rate years)).toNat ≤ x.toNat)
    (full : ∀ x, x = who ∨ x = V ∨ x = bond ∨ x = Dg.zero → Full (W x)) (few : ∀ x, x = who ∨ x = V → ∀ z, (W x).hw aLamports = some z → z.toNat < 2 ^ 62)
    (heard : Heard S Q (inputOf W I (openSlots who V bond) data)) {vm : VmState} (En : Entry vm) (hm : vm.mem = inputOf W I (openSlots who V bond) data) {k : Nat} (pays : Affords out.prog h k vm) :
    ∃ W' P rent more, Life S₀ K Q I Vs out (⟨W, W', now, S, inputOf W I (openSlots who V bond) data⟩ :: rs) now W' ∧ Stands S₀ (WasTold K) K Q Nt I Vs (rs.length + 1) now W' ∧ IsVault (W' V) I ∧ BooksOf S₀ K Q I W' V P [] rent more ∧
      Since turbo Q Nt V now (Settle.patient P more) ∧ Early (rs.length + 1) now P ∧ (∃ window gap, P = fresh_ (dg4 fun j => wordIn data .b8 (iState + 8 * j)) now (wordIn data .b8 iLease).toNat (wordIn data .b8 iWind).toNat window gap) ∧
      (∀ k, k ≠ who → k ≠ V → k ≠ bond → k ≠ Dg.zero → W' k = W k) ∧
      (∃ y y', (W V).hw aLamports = some y ∧ (W' V).hw aLamports = some y' ∧ y'.toNat ≤ y.toNat + (vaultCost (perByte rate years)).toNat) ∧ Full (W' V) ∧
      ∀ x, x = who ∨ x = bond ∨ x = Dg.zero → (W x).Like (W' x) ∧ Full (W' x) ∧ ∃ y y', (W x).hw aLamports = some y ∧ (W' x).hw aLamports = some y' ∧ y'.toNat ≤ y.toNat := by
  have T := host.tidy; have Y := host.system
  have ol : openLen = 370 := rfl
  have d : data.length < 2 ^ 20 := by omega
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four
  have s0 : (openSlots who V bond)[0]? = some (Passed.new who true true) := rfl
  have s1 : (openSlots who V bond)[1]? = some (Passed.new V false true) := rfl
  have s2 : (openSlots who V bond)[2]? = some (Passed.new bond false false) := rfl
  have s3 : (openSlots who V bond)[3]? = some (Passed.new Dg.zero false false) := rfl
  have only : ∀ {j : Nat} {x : Dg} {s w : Bool}, (openSlots who V bond)[j]? = some (Passed.new x s w) → j = 0 ∧ x = who ∨ (j = 1 ∧ x = V ∨ j = 2 ∧ x = bond ∨ j = 3 ∧ x = Dg.zero) ∧ s = false := fun {j x s w} e => by
    match j, e with
    | 0, e => cases e; exact .inl ⟨rfl, rfl⟩
    | 1, e => cases e; exact .inr ⟨.inl ⟨rfl, rfl⟩, rfl⟩
    | 2, e => cases e; exact .inr ⟨.inr (.inl ⟨rfl, rfl⟩), rfl⟩
    | 3, e => cases e; exact .inr ⟨.inr (.inr ⟨rfl, rfl⟩), rfl⟩
    | j + 4, e => simp [openSlots] at e
  have N : Allowed W (openSlots who V bond) := by
    refine ⟨by show 4 ≤ 32; decide, fun i j x _ _ _ _ a b => ?_, fun i j e => ?_, fun i x s w e => full x ?_⟩
    · rcases only a with ⟨rfl, ha⟩ | ⟨⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩, -⟩ <;> rcases only b with ⟨rfl, hb⟩ | ⟨⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩, -⟩ <;>
        first | rfl | (exfalso; rw [ha] at hb; first | exact n1 hb | exact n1 hb.symm | exact n2 hb | exact n2 hb.symm | exact n3 hb | exact n3 hb.symm | exact n4 hb | exact n4 hb.symm | exact n5 hb | exact n5 hb.symm | exact n6 hb | exact n6 hb.symm)
    · match i, e with
      | 0, e | 1, e | 2, e | 3, e => cases e
      | i + 4, e => simp [openSlots] at e
    · rcases only e with ⟨-, r⟩ | ⟨⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r⟩, -⟩
      · exact .inl r
      · exact .inr (.inl r)
      · exact .inr (.inr (.inl r))
      · exact .inr (.inr (.inr r))
  have nz := names.prog
  -- The handler goes through, wherever it begins.
  have run : ∀ {m : GuestMem}, Begins W I (openSlots who V bond) data m → Whole m (dataOf W (openSlots who V bond)) data.length → ∃ g', Thru S 1 Life.open_ m g' ∧ Ends m g' ∧
      dw g' (slotAt W (openSlots who V bond) 1) Life.vLease = some (wordIn data .b8 iLease) ∧ dw g' (slotAt W (openSlots who V bond) 1) vWindSlots = some (wordIn data .b8 iWind) ∧ (∃ s, dw g' (slotAt W (openSlots who V bond) 1) vSettled = some s ∧ s.toNat = now) ∧
        (∃ y y', (W V).hw aLamports = some y ∧ wd g' (slotAt W (openSlots who V bond) 1 + aLamports) = some y' ∧ y'.toNat ≤ y.toNat + (vaultCost (perByte rate years)).toNat) ∧
        (∀ j, j < 4 → dw g' (slotAt W (openSlots who V bond) 1) (vState + 8 * j) = some (wordIn data .b8 (iState + 8 * j))) ∧
        ∀ i, i < 4 → i ≠ 1 → ∃ y y', wd m (headOf W (openSlots who V bond) i + aLamports) = some y ∧ wd g' (headOf W (openSlots who V bond) i + aLamports) = some y' ∧ y'.toNat ≤ y.toNat := fun {m} B Wm => by
    have prog := began_prog N d B
    have bytes := began_data N d B
    obtain ⟨p0, k0, l0, b0⟩ := began_new N d B s0
    obtain ⟨p1, k1, l1, b1⟩ := began_new N d B s1
    obtain ⟨p2, k2, l2, b2⟩ := began_new N d B s2
    obtain ⟨p3, k3, l3, b3⟩ := began_new N d B s3
    have B' : Began (inputOf W I (openSlots who V bond) data) m 4 (headOf W (openSlots who V bond)) (lenOf W (openSlots who V bond)) (dataOf W (openSlots who V bond)) openLen := by have := B; unfold Begins at this; rwa [len] at this
    have W' : Whole m (dataOf W (openSlots who V bond)) openLen := by rwa [len] at Wm
    rw [len] at prog bytes
    have low := B'.walked.high
    have wdata : ∀ {o : Nat}, o + 8 ≤ openLen → wd m (dataOf W (openSlots who V bond) + o) = some (wordIn data .b8 o) := fun {o} ho => word_in B.flat bytes ho (began_reads B' W' ho) low
    have bl : (W bond).len = 165 := by unfold Acc.len; rw [bonds.size]; rfl
    have a5 : aData = 88 := rfl
    have gr : aData + growth = 10328 := rfl
    have part : ∀ {o n : Nat}, o + n ≤ 165 → bytesAt m (.ofNat (headOf W (openSlots who V bond) 2 + (aData + o))) n = bytesAt (W bond).g (.ofNat ((W bond).a + (aData + o))) n ∧ Readable m (.ofNat (headOf W (openSlots who V bond) 2 + (aData + o))) n := fun {o n} ho => by
      refine ⟨List.map_congr_left fun i hi => ?_, fun i hi => ?_⟩
      · have hi := List.mem_range.1 hi
        rw [ofNat_add, ofNat_add, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
        exact l2.byte (o + i) (by omega)
      · obtain ⟨y, hy⟩ := W'.there B' (i := 2) (by decide) (o := aData + o) (by omega)
        by_cases h8 : i < 8
        · exact (load_some B.flat hy).1 i h8
        · obtain ⟨y, hy⟩ := W'.there B' (i := 2) (by decide) (o := aData + o + i) (by omega)
          have := (load_some B.flat hy).1 0 (by decide)
          rwa [show UInt64.ofNat (headOf W (openSlots who V bond) 2 + (aData + o + i)) + UInt64.ofNat 0 = .ofNat (headOf W (openSlots who V bond) 2 + (aData + o)) + .ofNat i by rw [ofNat_add, ofNat_add, Nat.add_zero, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]] at this
    obtain ⟨yh, h1, h2⟩ := bonds.holder
    have name_ : bytesAt m (.ofNat (dataOf W (openSlots who V bond) + iNamespace)) 32 = (data.drop iNamespace).take 32 := by
      have h := data_part (a := data.take iNamespace) (b := (data.drop iNamespace).take 32) (c := (data.drop iNamespace).drop 32) (began_data N d B) (by simp only [List.take_append_drop])
      rwa [List.length_take, List.length_take, List.length_drop, len, show min iNamespace openLen = iNamespace from rfl, show min 32 (openLen - iNamespace) = 32 from rfl] at h
    obtain ⟨g', t, E, ⟨s, e1, e2⟩, ⟨z, z1, z2⟩, ⟨z', z3, z4⟩, ⟨y, y', y1, y2, y3⟩, sts, lams⟩ := open_accepted Sv (by rw [show progOf m _ openLen = I from prog]; exact Py) Rn T Y B' W' (by rw [bytes]; exact terms)
      { own := fun j w hw => (l2.owner j (by have := (List.getElem?_eq_some_iff.1 hw).1; exact this)).trans (bonds.own j w hw)
        size := l2.len.trans bonds.size
        mint := fun j hj => ⟨_, (l2.data (8 * j) (by omega)).trans (bonds.mint j hj), wdata (by have : iMint = 33 := rfl; omega)⟩
        holder := fun j hj => ⟨yh j, by rw [show aData + 32 + 8 * j = aData + (32 + 8 * j) by omega]; exact (l2.data (32 + 8 * j) (by omega)).trans (h1 j hj), key_words (i := 1) W' B' (by decide) (k1.trans h2.symm) hj⟩
        delegate := zeros_b4 B.flat (part (by decide)).2 ((part (by decide)).1.trans bonds.delegate)
        state := one_b1 B.flat (part (by decide)).2 ((part (by decide)).1.trans bonds.state)
        closer := zeros_b4 B.flat (part (by decide)).2 ((part (by decide)).1.trans bonds.closer) }
      (by
        rw [show progOf m _ openLen = I from prog, k0, k1]
        refine (host.derives _ _).2 ?_
        rw [name_]
        exact at_)
      (began_plain N d B s1 free.1 free.2) (began_plain N d B s0 payer.1 payer.2) (began_flags N d B s0).1 (fun j hj => key_words (i := 3) W' B' (by decide) (k3.trans dg4_zeros.symm) hj)
      (fun i j hi hj ne e => ne (by
        have ke : keyOf_ m (headOf W (openSlots who V bond)) i = keyOf_ m (headOf W (openSlots who V bond)) j := by unfold keyOf_; rw [e]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
          first | rfl | (exfalso; simp only [k0, k1, k2, k3] at ke; first | exact n1 ke | exact n1 ke.symm | exact n2 ke | exact n2 ke.symm | exact n3 ke | exact n3 ke.symm | exact n4 ke | exact n4 ke.symm | exact n5 ke | exact n5 ke.symm | exact n6 ke | exact n6 ke.symm)))
      cheap (b0.trans hx) has (fun i hi x hx => by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact few who (.inl rfl) x (b0.symm.trans hx)
        · exact few V (.inr rfl) x (b1.symm.trans hx))
    rw [p1] at e1 z1 z3 y2
    exact ⟨g', t, E, z1.trans (z2.symm.trans (wdata (by decide))), z3.trans (z4.symm.trans (wdata (by decide))), ⟨s, e1, host.clock _ e2⟩, ⟨y, y', b1.symm.trans y1, y2, y3⟩, fun j hj => by
      obtain ⟨z, h1, h2⟩ := sts j hj
      rw [p1] at h1
      exact h1.trans (h2.symm.trans (wdata (by have : iState = 65 := rfl; omega))), lams⟩
  obtain ⟨F, -⟩ := input_laid (I := I) N d
  obtain ⟨u, m, acc, Ed, wk, B, Wm, tag, r⟩ := one_run b host.answers N d (op := Life.opOpen) (s := Life.open_) (by decide) op (fun B Wm => by obtain ⟨g', t, E, -⟩ := run B Wm; exact ⟨g', t, E⟩) En hm pays
  rw [hm] at wk
  obtain ⟨p1, k1, l1, b1⟩ := began_new N d B s1
  have hl : (openSlots who V bond).length = 4 := rfl
  -- No new account but the vault's is there, and that is at no address of a record.
  have made : ∀ {m u : GuestMem}, Begins W I (openSlots who V bond) data m → Whole m (dataOf W (openSlots who V bond)) data.length → Walks S (inputOf W I (openSlots who V bond) data) m → Leaves_ S m u → ∀ i, i < (openSlots who V bond).length →
      (Acc.mk m (headOf W (openSlots who V bond) i)).nobodys → (Acc.mk u (headOf W (openSlots who V bond) i)).own I → ∀ U, Vs U → ∀ {t : Kind} {n : Nat}, At S₀ Q I U t n (keyOf_ m (headOf W (openSlots who V bond)) i) →
        (Acc.mk u (headOf W (openSlots who V bond) i)).w 0 = some (Kit.word t.tag) := fun {m u} B _ _ _ i hi no _ U hU t n a => by
    exfalso
    obtain ⟨j, x, s, w, h1, h2, h3, sh, fu⟩ := began_shows N d B hi
    rw [h3] at a
    have no' := (sh.like B.flat fu).1.nobodys_.1 no
    rcases only h1 with ⟨-, rfl⟩ | ⟨⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩, -⟩
    · exact (apart U hU).2 t n a
    · exact lone U hU t n a
    · have z := Option.some.inj ((no' 0 (by decide)).symm.trans (bonds.own 0 _ rfl))
      exact absurd z (by decide)
    · exact (sys U hU).2 t n a
  have tn : Turn S₀ S K I Vs Q W (afterOf W (openSlots who V bond) u.mem) m u.mem _ _ _ _ := sent_turn N d st.sound Ed.flat wk B (fun j k w e => by
      rcases only e with ⟨-, rfl⟩ | ⟨-, q⟩
      · exact apart
      · cases q) heard made (fun wk' B' t => by
        exfalso
        rw [at_val, show wd _ tagAt = wd m tagAt from (walks_same wk wk').all B.flat _ _] at t
        rw [at_val] at tag
        exact absurd (Option.some.inj (tag.symm.trans t)) (by decide)) wk B
  have turn : ∀ {m' : GuestMem} {c D l : Nat} {A L : Nat → Nat}, Walks S (inputOf W I (openSlots who V bond) data) m' → Began (inputOf W I (openSlots who V bond) data) m' c A L D l → Turn S₀ S K I Vs Q W (afterOf W (openSlots who V bond) u.mem) m' u.mem c A D l :=
    fun wk' B' => sent_turn N d st.sound Ed.flat wk B (fun j k w e => by
      rcases only e with ⟨-, rfl⟩ | ⟨-, q⟩
      · exact apart
      · cases q) heard made (fun wk' B' t => by
        exfalso
        rw [at_val, show wd _ tagAt = wd m tagAt from (walks_same wk wk').all B.flat _ _] at t
        rw [at_val] at tag
        exact absurd (Option.some.inj (tag.symm.trans t)) (by decide)) wk' B'
  have eI := tn.prog
  obtain ⟨n, hr⟩ := r
  have r1 : Life.open_.eval S statements (n + 1) 1 m = .ok u.mem := hr _ (Nat.le_succ _)
  have lv : Leaves_ S m u.mem := ⟨(Life.opOpen, Life.open_), by decide, tag, n, r1⟩
  obtain ⟨-, lt, no, iv, fund, rest_⟩ := open_does T Y B Wm r1
  obtain ⟨root, now', start, lease, wind, window, gap, rent, more, clk, le, small, held, seat⟩ := open_port T Y B Wm r1
  obtain rfl := host.clock _ clk
  rw [eI] at iv
  have we := tn.after 1 lt
  rw [k1] at we
  have iv' : IsVault (afterOf W (openSlots who V bond) u.mem V) I := by rw [we]; exact iv
  have dv := host.derives
  have key : ∀ {i}, headOf W (openSlots who V bond) i = headOf W (openSlots who V bond) 1 → keyOf_ m (headOf W (openSlots who V bond)) i = V := fun e => by unfold keyOf_ at k1 ⊢; rw [e]; exact k1
  have was : ¬ IsVault (W V) I := fun v => free.1.not_own nz v.own
  have foot : ∀ i, i < (openSlots who V bond).length → Did S Q (WasTold K) I V (keyOf_ m (headOf W (openSlots who V bond)) i) ⟨m, headOf W (openSlots who V bond) i⟩ ⟨u.mem, headOf W (openSlots who V bond) i⟩ := fun i hi => by
    rcases rest_ i hi with e | ⟨a, b⟩
    · rw [key e, e]; exact .made vaultTag_ no iv.own iv.tag AtName.vault_ others_apart.1 (unkind (by simp [otherNames]))
    · exact .left a b
  -- Every vault there is afterwards was one before, or is this one.
  have begun : ∀ k, IsVault (afterOf W (openSlots who V bond) u.mem k) I → Vs k := fun k iv2 => by
    by_cases q : ∃ i, i < (openSlots who V bond).length ∧ k = keyOf_ m (headOf W (openSlots who V bond)) i
    · obtain ⟨i, hi, rfl⟩ := q
      rcases rest_ i hi with e | ⟨a, -⟩
      · rw [key e]; exact vs
      · rw [tn.after i hi] at iv2
        exact st.begun _ ((iv2.like a.symm).like (tn.given_ i hi).1.symm)
    · rw [tn.rest k fun i hi e => q ⟨i, hi, e⟩] at iv2; exact st.begun k iv2
  have next : Life S₀ K Q I Vs out (⟨W, afterOf W (openSlots who V bond) u.mem, now', S, inputOf W I (openSlots who V bond) data⟩ :: rs) now' (afterOf W (openSlots who V bond) u.mem) := by
    have := Life.ran life on host En (by rw [hm]; exact F) acc (by rw [hm]; exact fun a b => turn a b) begun
    rwa [hm] at this
  have rich : 0 < rent := by
    obtain ⟨z, h1, h2⟩ := fund host.price
    obtain ⟨z', h3, h4⟩ := held.lamports
    cases (show some z = some z' from h1.symm.trans h3)
    have h4 : z.toNat = rent + 0 := h4
    have : z.toNat ≠ 0 := fun e => h2 (UInt64.toNat_inj.mp e)
    omega
  have since : Since turbo Q Nt V now' (Settle.patient (fresh_ root start lease wind window gap) more) := .opened root now' start lease wind (window + more) gap le
  have early : Early (rs.length + 1) now' (fresh_ root start lease wind window gap) := ⟨small, fun t (h : t ∈ ([] : List Nat)) => by cases h⟩
  have books : BooksOf S₀ K Q I (afterOf W (openSlots who V bond) u.mem) V (fresh_ root start lease wind window gap) [] rent more := by
    refine ⟨by rw [we]; exact held, by rw [we]; exact seat, fun k => ?_, ⟨(fun _ h => by cases h), fun _ h => by cases h⟩, rich⟩
    -- Nobody has an account at its addresses yet.
    have none_ : ∀ {t : Kind} {n : Nat}, At S₀ Q I V t n k → (afterOf W (openSlots who V bond) u.mem k).nobodys := fun {t n} a => by
      have old := st.free _ vs was t n k a
      by_cases h : ∃ i, i < (openSlots who V bond).length ∧ k = keyOf_ m (headOf W (openSlots who V bond)) i
      · obtain ⟨i, hi, rfl⟩ := h
        rw [tn.after i hi]
        rcases rest_ i hi with e | ⟨lk, -⟩
        · rw [key e] at a; exact absurd a (lone V vs t n)
        · exact lk.nobodys_.2 ((tn.given_ i hi).1.nobodys_.2 old)
      · rw [tn.rest k fun i hi e => h ⟨i, hi, e⟩]; exact old
    refine ⟨fun a o => absurd o ((none_ a).not_own nz), fun {t n} a _ => ⟨none_ a, ?_⟩⟩
    cases t with
    | entry => exact fun h => absurd h (Nat.not_lt_zero _)
    | batch => exact fun _ h => by cases h
    | places => exact fun q => by have := q.1; simp [placed, fresh_] at this
    | went => exact fun _ => ⟨rfl, fun _ => rfl⟩
  have still : Stands S₀ (WasTold K) K Q Nt I Vs (rs.length + 1) now' (afterOf W (openSlots who V bond) u.mem) := by
    refine st.next on tn.sound begun (· = V) (fun U hU ne k => tn.spares B lv nz st.sound hU (fun i hi => ⟨S, _, foot i hi, fun u a => ⟨fun t n e => ?_, fun e => ?_⟩⟩) k) (fun U e => ?_)
      (fun k => tn.told st checks_told.like nz (fun i hi => ⟨S, _, foot i hi⟩) k) (tn.paid lv st nz host.price fun i hi => ⟨_, foot i hi⟩)
    · obtain ⟨n', a'⟩ := a.record t e
      exact fun a2 => ne (names.two hU vs a2 ((at_iff dv).1 a')).1
    · exact fun e' => ne (e'.symm.trans (a.vault e))
    · subst e; exact ⟨iv', _, [], rent, more, now', Nat.le_refl _, since, early, books⟩
  -- Its terms are the instruction's.
  obtain ⟨g2, t2, -, e1, e2, ⟨s, e3, e4⟩, ⟨y, y', y1, y2, y3⟩, sts, lams⟩ := run B Wm
  obtain rfl := t2.one r1
  rw [p1] at held
  have hs : start = now' := by
    obtain ⟨z, z1, z2⟩ := held.settled
    cases z1.symm.trans e3; exact z2.symm.trans e4
  have hle : lease = (wordIn data .b8 iLease).toNat := by obtain ⟨z, z1, z2⟩ := held.lease; cases z1.symm.trans e1; exact z2.symm
  have hwi : wind = (wordIn data .b8 iWind).toNat := by obtain ⟨z, z1, z2⟩ := held.wind; cases z1.symm.trans e2; exact z2.symm
  have hro : root = dg4 fun j => wordIn data .b8 (iState + 8 * j) := by
    obtain ⟨z, z1, z2⟩ := held.root
    exact z2.symm.trans (dg4_congr fun j hj => Option.some.inj ((z1 j hj).symm.trans (sts j hj)))
  subst hs; subst hle; subst hwi; subst hro
  refine ⟨_, _, rent, more, next, still, iv', books, since, early, ⟨window, gap, rfl⟩, fun k h1 h2 h3 h4 => after_not fun j s w e => ?_, ⟨y, y', y1, by rw [after_at N s1]; exact y2, y3⟩, full_after N d B Ed s1 (by rw [iv'.len]; exact Nat.le_trans (by decide) (Nat.le_add_left _ _)) (by rw [iv'.len]; decide), fun x hx => ?_⟩
  · rcases only e with ⟨-, r⟩ | ⟨⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r⟩, -⟩
    · exact h1 r
    · exact h2 r
    · exact h3 r
    · exact h4 r
  · -- The others are as they were.
    have other : ∀ {j : Nat} {s w : Bool}, (openSlots who V bond)[j]? = some (Passed.new x s w) → j ≠ 1 → x ≠ V → (W x).Like (afterOf W (openSlots who V bond) u.mem x) ∧ Full (afterOf W (openSlots who V bond) u.mem x) ∧ ∃ y y', (W x).hw aLamports = some y ∧ (afterOf W (openSlots who V bond) u.mem x).hw aLamports = some y' ∧ y'.toNat ≤ y.toNat := fun {j s w} hj j1 ne => by
      have hjl : j < (openSlots who V bond).length := (List.getElem?_eq_some_iff.1 hj).1
      obtain ⟨pj, kj, lj, bj⟩ := began_new N d B hj
      have lk : (W x).Like (afterOf W (openSlots who V bond) u.mem x) := by
        rcases rest_ j hjl with e | ⟨a, -⟩
        · exact absurd (kj.symm.trans (key e)) ne
        · rw [after_at N hj, ← pj]; exact lj.trans a
      exact ⟨lk, full_after N d B Ed hj (by rw [lk.len_]; exact Nat.le_add_right _ _) (by rw [lk.len_]; exact (N.full _ _ _ _ hj).long), by
        obtain ⟨y, y', h1, h2, h3⟩ := lams j hjl j1
        exact ⟨y, y', bj.symm.trans h1, by rw [after_at N hj, ← pj]; exact h2, h3⟩⟩
    rcases hx with rfl | rfl | rfl
    · exact other s0 (by decide) n1
    · exact other s2 (by decide) (Ne.symm n4)
    · exact other s3 (by decide) (Ne.symm n5)

/-! ## An entry is sent -/

/-- The transaction: who sends it, signing, and pays; the vault; the entry's record; and the System program. -/
def depositSlots (who V E : Dg) : List Passed := [.new who true true, .new V false true, .new E false true, .new Dg.zero false false]
/-- The instruction: `n` lamports for the account `to` of the ledger, which `back` has back if no batch takes them. -/
def depositData (n : UInt64) (to back : Dg) : List UInt8 := [.ofNat Life.opDeposit] ++ (leB 8 n ++ (dgB to ++ (List.replicate 18 0 ++ dgB back)))
theorem depositData_length (n : UInt64) (to back : Dg) : (depositData n to back).length = 91 := by simp [depositData, leB_length, dgB_length]

/-- Four words that are there, as a digest. -/
theorem words_of {g : GuestMem} {p : Nat} (F : Flat g) (h : ∀ j, j < 4 → ∃ x, wd g (p + 8 * j) = some x) : ∃ y : Nat → UInt64, (∀ j, j < 4 → wd g (p + 8 * j) = some (y j)) ∧ dg4 y = dgOf g (.ofNat p) := by
  have w : ∀ j, j < 4 → wd g (p + 8 * j) = some (wAt g (.ofNat p + .ofNat (8 * j))) := fun j hj => by
    obtain ⟨x, hx⟩ := h j hj
    rw [hx, wAt_load F (by rw [ofNat_add]; exact hx)]
  exact ⟨_, w, rfl⟩

/-- Of the model's moves one alone makes the entries one longer. -/
theorem sends_only {Nt : Native Unit} {V : Dg} {now : Nat} {P P' : Port} {ps : List (Dg × Nat)} (act : Acts turbo Q Nt V now P ps P') (more : P'.v.deposits.length = P.v.deposits.length + 1) :
    ∃ back n, P' = ⟨{ P.v with deposits := P.v.deposits ++ [(back, n)], lamports := P.v.lamports + n }, P.sent ++ [P.counts now], P.window, P.gap⟩ := by
  cases act with
  | send back n _ => exact ⟨back, n, rfl⟩
  | settle => simp at more
  | rest _ v' _ e _ _ => rw [show ({ v := v', sent := P.sent, window := P.window, gap := P.gap } : Port).v.deposits = P.v.deposits from e] at more; omega

set_option maxHeartbeats 800000 in
/-- **An entry is sent by one transaction** of whoever signs it and has the lamports and what the entry's record costs: one more step of the program's life, after which the port has the entry, with who has it back. Whatever
lamports somebody sent to the record's address before do not stop it. -/
theorem anyone_deposits {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) {Nt : Native Unit} {rs : List Past_} {clock now : Nat} (life : Life S₀ K Q I Vs out rs clock W)
    (st : Stands S₀ (WasTold K) K Q Nt I Vs rs.length clock W) (hn : rs.length < 2 ^ 36) (ht : now < 2 ^ 62) (on : clock ≤ now) (host : Host S₀ S K I h now) (Sv : Serves S) (Py : Pays S I) {rate years : UInt64} (Rn : Rents S rate years)
    (cheap : (perByte rate years).toNat < 2 ^ 40) {V : Dg} (iv : IsVault (W V) I) {P : Port} {Bs : List (List Exit)} {rent more slot : Nat} (le : slot ≤ clock) (since : Since turbo Q Nt V slot (Settle.patient P more))
    (early : Early rs.length clock P) (bk : BooksOf S₀ K Q I W V P Bs rent more) (live : P.v.frozen = false) {who E to back : Dg} {n : UInt64} (some_ : n ≠ 0) (sum : amt P.v.deposits + n.toNat < 2 ^ 64)
    (at_ : At S₀ Q I V .entry P.v.deposits.length E) (free : (W E).nobodys ∧ (W E).hw aLen = some 0) (apart : Nowhere S₀ Q I Vs who) (sys : Nowhere S₀ Q I Vs Dg.zero) (three : who ≠ Dg.zero)
    (payer : (W who).nobodys ∧ (W who).hw aLen = some 0) {x : UInt64} (hx : (W who).hw aLamports = some x) (has : n.toNat + (Life.entryCost (perByte rate years)).toNat ≤ x.toNat)
    (full : ∀ x, x = who ∨ x = V ∨ x = E ∨ x = Dg.zero → Full (W x)) (few : ∀ x, x = who ∨ x = V ∨ x = E → ∀ z, (W x).hw aLamports = some z → z.toNat < 2 ^ 62)
    (heard : Heard S Q (inputOf W I (depositSlots who V E) (depositData n to back))) {vm : VmState} (En : Entry vm) (hm : vm.mem = inputOf W I (depositSlots who V E) (depositData n to back)) {k : Nat} (pays : Affords out.prog h k vm) :
    ∃ W' P' Bs' rent', Life S₀ K Q I Vs out (⟨W, W', now, S, inputOf W I (depositSlots who V E) (depositData n to back)⟩ :: rs) now W' ∧ Stands S₀ (WasTold K) K Q Nt I Vs (rs.length + 1) now W' ∧ IsVault (W' V) I ∧
      BooksOf S₀ K Q I W' V P' Bs' rent' more ∧ P' = P.sends back n.toNat now ∧ (∃ slot', slot' ≤ now ∧ Since turbo Q Nt V slot' (Settle.patient P' more) ∧ Early (rs.length + 1) now P') ∧
      (W' E).own I ∧ (W' E).w dKind = some (.ofNat kValue) ∧ (∃ y : Nat → UInt64, (∀ j, j < 4 → (W' E).w (dPayer + 8 * j) = some (y j)) ∧ dg4 y = who) ∧ (∀ k, k ≠ who → k ≠ V → k ≠ E → k ≠ Dg.zero → W' k = W k) ∧
      Full (W' V) ∧ Full (W' E) ∧ Full (W' who) ∧ (∃ y y', (W V).hw aLamports = some y ∧ (W' V).hw aLamports = some y' ∧ y'.toNat = y.toNat + n.toNat) ∧
      (∃ y y', (W E).hw aLamports = some y ∧ (W' E).hw aLamports = some y' ∧ y'.toNat ≤ y.toNat + (Life.entryCost (perByte rate years)).toNat) ∧ (∃ y', (W' who).hw aLamports = some y' ∧ y'.toNat ≤ x.toNat) ∧ Full (W' Dg.zero) ∧ (W' Dg.zero).hw aLamports = (W Dg.zero).hw aLamports := by
  have T := host.tidy; have Y := host.system
  have hV := st.begun V iv
  have nz := names.prog
  have ln := depositData_length n to back
  have d : (depositData n to back).length < 2 ^ 20 := by omega
  have n1 := (apart V hV).1
  have n2 : who ≠ E := fun e => (apart V hV).2 _ _ (e ▸ at_)
  have n3 := three
  have n4 : V ≠ E := fun e => absurd (e ▸ iv.own) (free.1.not_own nz)
  have n5 := (sys V hV).1.symm
  have n6 : E ≠ Dg.zero := fun e => (sys V hV).2 _ _ (e ▸ at_)
  have s0 : (depositSlots who V E)[0]? = some (Passed.new who true true) := rfl
  have s1 : (depositSlots who V E)[1]? = some (Passed.new V false true) := rfl
  have s2 : (depositSlots who V E)[2]? = some (Passed.new E false true) := rfl
  have s3 : (depositSlots who V E)[3]? = some (Passed.new Dg.zero false false) := rfl
  have only : ∀ {j : Nat} {x : Dg} {s w : Bool}, (depositSlots who V E)[j]? = some (Passed.new x s w) → j = 0 ∧ x = who ∨ (j = 1 ∧ x = V ∨ j = 2 ∧ x = E ∨ j = 3 ∧ x = Dg.zero) ∧ s = false := fun {j x s w} e => by
    match j, e with
    | 0, e => cases e; exact .inl ⟨rfl, rfl⟩
    | 1, e => cases e; exact .inr ⟨.inl ⟨rfl, rfl⟩, rfl⟩
    | 2, e => cases e; exact .inr ⟨.inr (.inl ⟨rfl, rfl⟩), rfl⟩
    | 3, e => cases e; exact .inr ⟨.inr (.inr ⟨rfl, rfl⟩), rfl⟩
    | j + 4, e => simp [depositSlots] at e
  have N : Allowed W (depositSlots who V E) := by
    refine ⟨by show 4 ≤ 32; decide, fun i j x _ _ _ _ a b => ?_, fun i j e => ?_, fun i x s w e => full x ?_⟩
    · rcases only a with ⟨rfl, ha⟩ | ⟨⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩, -⟩ <;> rcases only b with ⟨rfl, hb⟩ | ⟨⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩, -⟩ <;>
        first | rfl | (exfalso; rw [ha] at hb; first | exact n1 hb | exact n1 hb.symm | exact n2 hb | exact n2 hb.symm | exact n3 hb | exact n3 hb.symm | exact n4 hb | exact n4 hb.symm | exact n5 hb | exact n5 hb.symm | exact n6 hb | exact n6 hb.symm)
    · match i, e with
      | 0, e | 1, e | 2, e | 3, e => cases e
      | i + 4, e => simp [depositSlots] at e
    · rcases only e with ⟨-, r⟩ | ⟨⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r⟩, -⟩
      · exact .inl r
      · exact .inr (.inl r)
      · exact .inr (.inr (.inl r))
      · exact .inr (.inr (.inr r))
  have hop : (depositData n to back)[0]? = some (.ofNat Life.opDeposit) := rfl
  -- What every run of it begins with.
  have was : ∀ {m : GuestMem}, Begins W I (depositSlots who V E) (depositData n to back) m → Whole m (dataOf W (depositSlots who V E)) (depositData n to back).length →
      Began (inputOf W I (depositSlots who V E) (depositData n to back)) m 4 (headOf W (depositSlots who V E)) (lenOf W (depositSlots who V E)) (dataOf W (depositSlots who V E)) 91 ∧ Whole m (dataOf W (depositSlots who V E)) 91 ∧
      progOf m (dataOf W (depositSlots who V E)) 91 = I ∧ (∃ r1, Held P r1 m (headOf W (depositSlots who V E) 1)) ∧ (∀ i j, i < 4 → j < 4 → i ≠ j → headOf W (depositSlots who V E) i ≠ headOf W (depositSlots who V E) j) ∧
      wd m (dataOf W (depositSlots who V E) + 1) = some n ∧ dgOf m (.ofNat (dataOf W (depositSlots who V E) + 59)) = back ∧ bytesAt m (.ofNat (dataOf W (depositSlots who V E) + 41)) 18 = List.replicate 18 0 := fun {m} B Wm => by
    have prog := began_prog N d B
    obtain ⟨p0, k0, l0, b0⟩ := began_new N d B s0
    obtain ⟨p1, k1, l1, b1⟩ := began_new N d B s1
    obtain ⟨p2, k2, l2, b2⟩ := began_new N d B s2
    obtain ⟨p3, k3, l3, b3⟩ := began_new N d B s3
    have B' : Began (inputOf W I (depositSlots who V E) (depositData n to back)) m 4 (headOf W (depositSlots who V E)) (lenOf W (depositSlots who V E)) (dataOf W (depositSlots who V E)) 91 := by have := B; unfold Begins at this; rwa [ln] at this
    rw [ln] at Wm prog
    have bytes := began_data N d B
    obtain ⟨z, hz, -⟩ := bk.held.lamports
    obtain ⟨r1, -, held⟩ := bk.held.like (st.sound _) (began_sound B' (i := 1) (by decide)) l1 iv.len ⟨z, z, hz, b1.trans hz, Nat.le_refl _⟩
    refine ⟨B', Wm, prog, ⟨r1, held⟩, fun i j hi hj ne e => ne ?_, ?_, ?_, ?_⟩
    · have ke : keyOf_ m (headOf W (depositSlots who V E)) i = keyOf_ m (headOf W (depositSlots who V E)) j := by unfold keyOf_; rw [e]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; simp only [k0, k1, k2, k3] at ke; first | exact n1 ke | exact n1 ke.symm | exact n2 ke | exact n2 ke.symm | exact n3 ke | exact n3 ke.symm | exact n4 ke | exact n4 ke.symm | exact n5 ke | exact n5 ke.symm | exact n6 ke | exact n6 ke.symm)
    · have h := data_part (a := [.ofNat Life.opDeposit]) (b := leB 8 n) (c := dgB to ++ (List.replicate 18 0 ++ dgB back)) bytes rfl
      rw [leB_length] at h
      exact word_of B.flat h (began_reads B' Wm (o := 1) (n := 8) (by decide))
    · have h := data_part (a := [.ofNat Life.opDeposit] ++ (leB 8 n ++ (dgB to ++ List.replicate 18 0))) (b := dgB back) (c := []) bytes (by simp only [depositData, List.append_assoc, List.append_nil])
      simp only [List.length_append, leB_length, dgB_length, List.length_replicate, List.length_singleton] at h
      rw [bytes_dg] at h; exact dgB_inj h
    · have h := data_part (a := [.ofNat Life.opDeposit] ++ (leB 8 n ++ dgB to)) (b := List.replicate 18 0) (c := dgB back) bytes (by simp only [depositData, List.append_assoc])
      simp only [List.length_append, leB_length, dgB_length, List.length_replicate, List.length_singleton] at h
      exact h
  have run : ∀ {m : GuestMem}, Begins W I (depositSlots who V E) (depositData n to back) m → Whole m (dataOf W (depositSlots who V E)) (depositData n to back).length → ∃ g', Thru S 1 Life.deposit m g' ∧ Ends m g' ∧
      wd g' (headOf W (depositSlots who V E) 2 + aData) = some (Kit.word "SSQDEPST") ∧ wd g' (headOf W (depositSlots who V E) 2 + aLen) = some (.ofNat depositLen) ∧
        ∃ y y', wd m (headOf W (depositSlots who V E) 2 + aLamports) = some y ∧ wd g' (headOf W (depositSlots who V E) 2 + aLamports) = some y' ∧ y'.toNat ≤ y.toNat + (Life.entryCost (perByte rate years)).toNat := fun {m} B Wm => by
    obtain ⟨B', W', prog, ⟨r1, held⟩, four, wn, -, z18⟩ := was B Wm
    obtain ⟨p0, k0, l0, b0⟩ := began_new N d B s0
    obtain ⟨p1, k1, l1, b1⟩ := began_new N d B s1
    obtain ⟨p2, k2, l2, b2⟩ := began_new N d B s2
    obtain ⟨p3, k3, l3, b3⟩ := began_new N d B s3
    have lowD := B'.walked.high
    have wz : ∀ {a c : List UInt8}, List.replicate 18 (0 : UInt8) = a ++ (List.replicate 8 0 ++ c) → a.length ≤ 10 → wd m (dataOf W (depositSlots who V E) + 41 + a.length) = some 0 := fun {a c} e ho => by
      refine word_of B.flat ?_ (by have := began_reads B' W' (o := 41 + a.length) (n := 8) (by omega); rwa [← Nat.add_assoc] at this)
      have h := data_part (data := List.replicate 18 0) (D := dataOf W (depositSlots who V E) + 41) (by rw [List.length_replicate]; exact z18) e
      rw [List.length_replicate] at h
      exact h.trans rfl
    refine Life.deposit_accepted Sv (by rw [show progOf m _ 91 = I from prog]; exact Py) Rn T Y B' W' (.inr rfl) (by rw [show progOf m _ 91 = I from prog]; exact IsVault.ours W' B' (by decide) (iv.like l1)) held live host.clock
      (by rw [show progOf m _ 91 = I from prog, k1, k2]; exact (at_iff host.derives).2 at_) (began_plain N d B s2 free.1 free.2) (began_plain N d B s0 payer.1 payer.2) (began_flags N d B s0).1 (began_flags N d B s1).2
      (fun j hj => key_words (i := 3) W' B' (by decide) (k3.trans dg4_zeros.symm) hj) four wn some_ ⟨wz (a := []) (c := List.replicate 10 0) rfl (by decide), wz (a := List.replicate 8 0) (c := [0, 0]) rfl (by decide), ?_⟩ sum cheap (b0.trans hx) has (fun i hi x hx => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact few who (.inl rfl) x (b0.symm.trans hx)
        · exact few V (.inr (.inl rfl)) x (b1.symm.trans hx)
        · exact few E (.inr (.inr rfl)) x (b2.symm.trans hx))
    -- The last two of the 18 bytes.
    have e : List.replicate 18 (0 : UInt8) = List.replicate 16 0 ++ (List.replicate 2 0 ++ []) := rfl
    have h := data_part (data := List.replicate 18 0) (D := dataOf W (depositSlots who V E) + 41) (by rw [List.length_replicate]; exact z18) e
    rw [List.length_replicate, List.length_replicate, show dataOf W (depositSlots who V E) + 41 + 16 = dataOf W (depositSlots who V E) + 57 by omega] at h
    rw [load_word B.flat (w := .b2) (began_reads B' W' (o := 57) (n := 2) (by decide))]
    simp only [bytesAt, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.replicate, List.cons.injEq, and_true] at h
    obtain ⟨h0, h1⟩ := h
    rw [show UInt64.ofNat (dataOf W (depositSlots who V E) + 57) + UInt64.ofNat 0 = .ofNat (dataOf W (depositSlots who V E) + 57) by simp] at h0
    simp only [wordOf]
    rw [h0, show (memOf m).byte (.ofNat (dataOf W (depositSlots who V E) + 57) + 1) = 0 from h1]; rfl
  have made : ∀ {m u : GuestMem}, Begins W I (depositSlots who V E) (depositData n to back) m → Whole m (dataOf W (depositSlots who V E)) (depositData n to back).length → Walks S (inputOf W I (depositSlots who V E) (depositData n to back)) m → Leaves_ S m u →
      ∀ i, i < (depositSlots who V E).length → (Acc.mk m (headOf W (depositSlots who V E) i)).nobodys → (Acc.mk u (headOf W (depositSlots who V E) i)).own I → ∀ U, Vs U → ∀ {t : Kind} {n' : Nat}, At S₀ Q I U t n' (keyOf_ m (headOf W (depositSlots who V E)) i) →
        (Acc.mk u (headOf W (depositSlots who V E) i)).w 0 = some (Kit.word t.tag) := fun {m u} B Wm wk lv i hi no _ U hU t n' a => by
    obtain ⟨j, x, s, w, h1, h2, h3, sh, fu⟩ := began_shows N d B hi
    rw [h3] at a
    have no' := (sh.like B.flat fu).1.nobodys_.1 no
    rcases only h1 with ⟨-, rfl⟩ | ⟨⟨-, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl⟩, -⟩
    · exact absurd a ((apart U hU).2 t n')
    · exact absurd iv.own (no'.not_own nz)
    · obtain ⟨-, rfl, -⟩ := names.two hU hV a at_
      obtain ⟨g', t', -, tag, -⟩ := run B Wm
      obtain rfl := left_by N d (op := Life.opDeposit) (s := Life.deposit) (by decide) hop B wk t' lv
      rw [show headOf W (depositSlots who V x) 2 = slotAt W (depositSlots who V x) 2 from rfl] at tag
      rw [h2]; exact tag
    · exact absurd a ((sys U hU).2 t n')
  obtain ⟨g', m, B, Wm, t, Ed, c | ⟨next, still, stays, P', Bs', rent', ps, step, bk', on'⟩⟩ := one_more b names life st hn ht on host N d (op := Life.opDeposit) (v := 1) (s := Life.deposit)
    (by decide) (fun e => absurd e (by decide)) hop (here := s1) iv (Sure.or (deposit_sure T Y)) (fun j x w e => by
      rcases only e with ⟨-, rfl⟩ | ⟨-, q⟩
      · exact apart
      · cases q) heard made (fun B Wm => by obtain ⟨g', t, E, -⟩ := run B Wm; exact ⟨g', t, E⟩) En hm pays le since early bk
  · exact c.elim
  obtain ⟨B', W', prog, ⟨r1, held⟩, four, wn, hback, -⟩ := was B Wm
  obtain ⟨u, hu⟩ := t.ok
  obtain ⟨-, -, back0, n0, now0, sent, ⟨w, w1, w2⟩, ⟨xa, xb, x1, x2, x3⟩, alone, -⟩ := deposit_acts (H := turbo) (Q := Q) (N := Nt) (vault := V) T Y B' W' (Stm.eval_le (Nat.le_succ u) hu) four held (by have := reached_kept (port_reached since); exact this) bk.mine.1
    (early.slots on host.clock hn ht)
  cases wn.symm.trans w1
  subst w2
  obtain rfl := host.clock _ sent.clock
  have rc := sent.recorded
  rw [ite_eq_left rfl] at rc
  have e1 : afterOf W (depositSlots who V E) g' V = ⟨g', headOf W (depositSlots who V E) 1⟩ := after_at N s1
  have e2 : afterOf W (depositSlots who V E) g' E = ⟨g', headOf W (depositSlots who V E) 2⟩ := after_at N s2
  -- Its owner is this program.
  have own : (afterOf W (depositSlots who V E) g' E).own I := by
    rw [e2]
    obtain ⟨y, y1, y2⟩ := words_of (p := headOf W (depositSlots who V E) 2 + aOwner) Ed.flat fun j hj => by obtain ⟨x, h1, -⟩ := rc.owner j hj; exact ⟨x, by rw [Nat.add_assoc]; exact h1⟩
    refine ⟨y, fun j hj => by have := y1 j hj; rwa [Nat.add_assoc] at this, y2.trans (Eq.trans ?_ prog)⟩
    exact dg_same Ed.flat B.flat fun j hj => by obtain ⟨x, h1, h2⟩ := rc.owner j hj; exact ⟨x, by rw [Nat.add_assoc]; exact h1, h2⟩
  have longer : P'.v.deposits.length = P.v.deposits.length + 1 := by
    obtain ⟨a, a1, a2⟩ := bk'.held.made
    obtain ⟨c, c1, c2⟩ := sent.held.made
    rw [e1] at a1
    cases a1.symm.trans c1
    rw [← a2, c2]; simp [PanZk.Zkvm.SolanaSquared.Book.Port.sends]
  have port : P' = P.sends back n.toNat now0 := by
    rcases step with rfl | act
    · omega
    obtain ⟨b1, n1', e⟩ := sends_only (P := Settle.patient P more) (P' := Settle.patient P' more) act longer
    obtain ⟨v', sent', window', gap'⟩ := P'
    simp only [Settle.patient, Port.mk.injEq] at e
    obtain ⟨rfl, rfl, ew, rfl⟩ := e
    obtain rfl : window' = P.window := by omega
    -- Who has it back, and how much it is, stand in its record.
    have er : EntryRec _ _ P.v.deposits.length := ((bk'.recs E).says at_ own).2
    obtain ⟨yb, n2', is, hb, ya, a1, a2⟩ := er.back
    rw [e2] at hb a1
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at is
    obtain ⟨rfl, rfl⟩ := is
    obtain ⟨xa, x1, x2, x3⟩ := rc.amount
    cases (show some ya = some xa from a1.symm.trans x1)
    have hb' : dg4 yb = back := by
      rw [← hback]
      refine (dgOf_load B.flat fun j hj => ?_).symm
      obtain ⟨z, z1, z2⟩ := rc.back j hj
      cases (show some (yb j) = some z from (hb j hj).symm.trans z1)
      rw [ofNat_add, Nat.add_assoc]; exact z2
    show (⟨{ P.v with deposits := P.v.deposits ++ [(dg4 yb, _)], lamports := _ }, _, _, _⟩ : Port) = _
    rw [hb', ← a2, x3]; rfl
  obtain ⟨p0, k0, l0, b0⟩ := began_new N d B s0
  refine ⟨_, P', Bs', rent', next, still, stays, bk', port, on', own, by rw [e2]; exact rc.kind, ?_, fun k h1 h2 h3 h4 => after_not fun j s w e => ?_, full_after N d B Ed s1 (by rw [stays.len, iv.len]; exact Nat.le_add_right _ _) (by rw [stays.len]; decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, y1, y2⟩ := words_of (p := headOf W (depositSlots who V E) 2 + (aData + dPayer)) Ed.flat fun j hj => by obtain ⟨x, h1, -⟩ := rc.payer j hj; exact ⟨x, by rw [Nat.add_assoc, Nat.add_assoc]; exact h1⟩
    refine ⟨y, fun j hj => by rw [e2]; have := y1 j hj; rwa [Nat.add_assoc, Nat.add_assoc] at this, y2.trans (Eq.trans ?_ k0)⟩
    exact dg_same Ed.flat B.flat fun j hj => by obtain ⟨x, h1, h2⟩ := rc.payer j hj; exact ⟨x, by rw [Nat.add_assoc, Nat.add_assoc]; exact h1, by rw [Nat.add_assoc]; exact h2⟩
  · rcases only e with ⟨-, r⟩ | ⟨⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r⟩, -⟩
    · exact h1 r
    · exact h2 r
    · exact h3 r
    · exact h4 r
  · have ll : (afterOf W (depositSlots who V E) g' E).len = depositLen := by rw [e2]; unfold Acc.len; rw [show (Acc.mk g' (headOf W (depositSlots who V E) 2)).hw aLen = some (.ofNat depositLen) from rc.len]; rfl
    exact full_after N d B Ed s2 (by rw [ll]; exact Nat.le_trans (by decide) (Nat.le_add_left _ _)) (by rw [ll]; decide)
  · -- Nothing but lamports was written of who sent it.
    have e0 : afterOf W (depositSlots who V E) g' who = ⟨g', headOf W (depositSlots who V E) 0⟩ := after_at N s0
    have sm := B'.small (i := 0) (by decide)
    have lw : wd g' (headOf W (depositSlots who V E) 0 + aLen) = wd m (headOf W (depositSlots who V E) 0 + aLen) := by
      have r := (load_some B.flat (show m.load .b8 (.ofNat (headOf W (depositSlots who V E) 0 + aLen)) = some 0 from l0.len.trans payer.2)).1
      refine (load_word Ed.flat (by unfold Readable; rw [Ed.rd]; exact r)).trans (Eq.trans (congrArg some (wordOf_congr fun k hk => ?_)) (load_word B.flat r).symm)
      have a4 : aLen = 80 := rfl
      simp only [size] at hk
      refine alone _ (by rw [ofNat_add, lit_toNat (by omega)]; omega) fun w hw => ?_
      rw [ofNat_add, lit_toNat (by omega)]
      have s1' := B'.small (i := 1) (by decide); have s2' := B'.small (i := 2) (by decide)
      have p01 := B'.walked.walk.apart 0 1 (by decide) (by decide); have p02 := B'.walked.walk.apart 0 2 (by decide) (by decide)
      have f1 := four 0 1 (by decide) (by decide) (by decide); have f2 := four 0 2 (by decide) (by decide) (by decide)
      have a3 : aLamports = 72 := rfl
      have a5 : aData = 88 := rfl
      have a1 : aOwner = 40 := rfl
      have gr : growth = 10240 := rfl
      have d1 : aData + vDeposits + 48 ≤ 10240 ∧ aData + vResolved + 8 ≤ 10240 ∧ aData + vNext + 8 ≤ 10240 := by decide
      have d2 : depositLen = 226 := rfl
      simp only [span] at p01 p02
      simp only [depositWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.add_one_sub_one, Nat.reduceSub] <;> omega
    have z : (afterOf W (depositSlots who V E) g' who).len = 0 := by rw [e0]; unfold Acc.len; rw [show (Acc.mk g' (headOf W (depositSlots who V E) 0)).hw aLen = some 0 from lw.trans (l0.len.trans payer.2)]; rfl
    exact full_after N d B Ed s0 (by rw [z]; exact Nat.zero_le _) (by rw [z]; exact Nat.zero_le _)
  · obtain ⟨-, -, -, bV⟩ := began_new N d B s1
    obtain ⟨y, y', y1, y2, y3⟩ := sent.lamports
    exact ⟨y, y', bV.symm.trans y1, by rw [e1]; exact y2, y3⟩
  · obtain ⟨-, -, -, bE⟩ := began_new N d B s2
    obtain ⟨g2, t2, -, -, -, y, y', y1, y2, y3⟩ := run B Wm
    obtain rfl := t2.one hu
    exact ⟨y, y', bE.symm.trans y1, by rw [e2]; exact y2, y3⟩
  · have e0 : afterOf W (depositSlots who V E) g' who = ⟨g', headOf W (depositSlots who V E) 0⟩ := after_at N s0
    cases (b0.trans hx).symm.trans x1
    exact ⟨xb, by rw [e0]; exact x2, by omega⟩
  · -- Nothing was written of the System program's account.
    obtain ⟨p3, k3, l3, b3⟩ := began_new N d B s3
    have e3 : afterOf W (depositSlots who V E) g' Dg.zero = ⟨g', headOf W (depositSlots who V E) 3⟩ := after_at N s3
    have sm := B'.small (i := 3) (by decide)
    have a4 : aLen = 80 := rfl
    have a3 : aLamports = 72 := rfl
    have a5 : aData = 88 := rfl
    have same : ∀ {o : Nat}, o = 72 ∨ o = 80 → wd g' (headOf W (depositSlots who V E) 3 + o) = wd m (headOf W (depositSlots who V E) 3 + o) := fun {o} ho => by
      obtain ⟨z, hz⟩ := W'.there B' (i := 3) (by decide) (o := o) (by omega)
      have r := (load_some B.flat hz).1
      refine (load_word Ed.flat (by unfold Readable; rw [Ed.rd]; exact r)).trans (Eq.trans (congrArg some (wordOf_congr fun k hk => ?_)) (load_word B.flat r).symm)
      simp only [size] at hk
      refine alone _ (by rw [ofNat_add, lit_toNat (by omega)]; omega) fun w hw => ?_
      rw [ofNat_add, lit_toNat (by omega)]
      have s0' := B'.small (i := 0) (by decide); have s1' := B'.small (i := 1) (by decide); have s2' := B'.small (i := 2) (by decide)
      have p0 := B'.walked.walk.apart 3 0 (by decide) (by decide); have p1 := B'.walked.walk.apart 3 1 (by decide) (by decide); have p2 := B'.walked.walk.apart 3 2 (by decide) (by decide)
      have f0 := four 3 0 (by decide) (by decide) (by decide); have f1 := four 3 1 (by decide) (by decide) (by decide); have f2 := four 3 2 (by decide) (by decide) (by decide)
      have a1 : aOwner = 40 := rfl
      have gr : growth = 10240 := rfl
      have d1 : aData + vDeposits + 48 ≤ 10240 ∧ aData + vResolved + 8 ≤ 10240 ∧ aData + vNext + 8 ≤ 10240 := by decide
      have d2 : depositLen = 226 := rfl
      simp only [span] at p0 p1 p2
      simp only [depositWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.add_one_sub_one, Nat.reduceSub] <;> omega
    have z : (afterOf W (depositSlots who V E) g' Dg.zero).len = (W Dg.zero).len := by rw [e3]; unfold Acc.len; rw [show (Acc.mk g' (headOf W (depositSlots who V E) 3)).hw aLen = (W Dg.zero).hw aLen from (same (.inr rfl)).trans l3.len]
    exact ⟨full_after N d B Ed s3 (by rw [z]; exact Nat.le_add_right _ _) (by rw [z]; exact (full _ (.inr (.inr (.inr rfl)))).long), by rw [e3]; exact (same (.inl rfl)).trans b3⟩
end
#assert_std_axioms anyone_opens anyone_deposits
end SolanaLift.Vault
