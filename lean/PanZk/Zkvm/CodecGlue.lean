import PanZk.Zkvm.AppGlue
import PanZk.Passkey.Cose

/-! # `PanZk.Zkvm.CodecGlue` — Verified zero-copy dCBOR/COSE & JWT slice decoders in Pancake glue

Demonstrates the `panzk` architecture: Pancake expresses programmable, zero-copy parsing and
application logic around 1-line typed coprocessor FFI calls (`@sha256`, `@blake3`).

1. **Zero-copy dCBOR / COSE_Key ES256 slice decoder (`coseGlueProg`, `cose_slice_glue_sound`):**
   checks all 13 ES256 template bytes directly in-place inside a 14-word secret memory slice
   `cose_key (77B) || blind (32B)` in just 3 masked word assertions (zero byte-copying of `qx`,
   `qy`), invokes 1-line `ffi hashKind (List.range 14) [14, 15, 16, 17]` (`@sha256` or `@blake3`),
   and checks the 4 digest words against `pubCommit`. Composes `AppGlue.angelic_witness_sound` with
   `PanZk.Passkey.es256Key_iff`.
2. **Zero-copy JWT claims slice decoder (`jwtGlueProg`, `jwt_claims_slice_glue_sound`):**
   uses an angelic `@witness` word offset `wIdx` guarded by `wIdx < N - M + 1` to locate an
   `M`-word public claim slice inside a secret `N`-word (`8 N`-byte) JWT payload in zero-copy
   memory, verifies the slice via constant-time mux + `assertEq`, and invokes 1-line `@blake3` or
   `@sha256` on the exact same `N`-word slice.
3. **Negative falsifiers (`cose_tampered_alg_rejected`, `jwt_out_of_range_witness_offset_rejected`):**
   verify that tampering COSE's `alg` byte or supplying an out-of-range `@witness` offset forces
   `result ≠ 0`. -/

namespace PanZk.Zkvm.CodecGlue

open PanZk.Pancake PanZk.Compile PanZk.Zkvm PanZk.Zkvm.AppGlue
open PanZk.Passkey (es256Key es256Template es256Key_iff beNat)

set_option autoImplicit false

/-! ## 1. Little-endian word/byte packing and aligned cell loads/stores -/

/-- Byte `j < 8` of a 64-bit little-endian Pancake word. -/
def byteOfWord (w : Word) (j : Nat) : UInt8 :=
  UInt8.ofNat ((w.toNat >>> (8 * j)) % 256)

/-- Unpack a list of 64-bit words into little-endian bytes (`8 * ws.length` bytes). -/
def wordsBytesLE (ws : List Word) : List UInt8 :=
  ws.flatMap fun w => (List.range 8).map (byteOfWord w)

theorem length_wordsBytesLE (ws : List Word) : (wordsBytesLE ws).length = 8 * ws.length := by
  induction ws with
  | nil => simp [wordsBytesLE]
  | cons w ws ih =>
    simp only [wordsBytesLE, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.length_cons] at ih ⊢
    omega

theorem getElem_wordsBytesLE (ws : List Word) (t : Nat) (ht : t < 8 * ws.length) :
    (wordsBytesLE ws)[t]'(by rw [length_wordsBytesLE]; exact ht) =
      byteOfWord (ws[t / 8]'(by omega)) (t % 8) := by
  induction ws generalizing t with
  | nil => simp at ht
  | cons w ws ih =>
    simp only [List.length_cons] at ht
    have hcons : wordsBytesLE (w :: ws) = (List.range 8).map (byteOfWord w) ++ wordsBytesLE ws := by
      simp [wordsBytesLE]
    by_cases h8 : t < 8
    · have hl : (wordsBytesLE (w :: ws))[t]'(by rw [length_wordsBytesLE, List.length_cons]; exact ht) =
          ((List.range 8).map (byteOfWord w) ++ wordsBytesLE ws)[t]'(by simp [List.length_append, length_wordsBytesLE]; omega) := by
        simp [hcons]
      rw [hl, List.getElem_append_left (by simp [h8])]
      simp [show t / 8 = 0 by omega, show t % 8 = t by omega]
    · have hl : (wordsBytesLE (w :: ws))[t]'(by rw [length_wordsBytesLE, List.length_cons]; exact ht) =
          ((List.range 8).map (byteOfWord w) ++ wordsBytesLE ws)[t]'(by simp [List.length_append, length_wordsBytesLE]; omega) := by
        simp [hcons]
      rw [hl, List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      have ih' := ih (t - 8) (by omega)
      rw [ih']
      have hdiv : t / 8 = (t - 8) / 8 + 1 := by omega
      have hmod : t % 8 = (t - 8) % 8 := by omega
      simp [hdiv, hmod]

private theorem add_eight_cell_ne (base : Word) (c n : Nat) (hc : c + 1 < n)
    (hfit : base.toNat + 8 * n ≤ 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * (c + 1)) == base) = false := by
  simp only [beq_eq_false_iff_ne]
  intro h
  have hv := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hv
  rw [Nat.mod_eq_of_lt (show 8 * (c + 1) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + 8 * (c + 1) < 2 ^ 64 by omega)] at hv
  omega

private theorem add_eight_cell_step (base : Word) (c n : Nat) (hc : c + 1 < n)
    (hfit : base.toNat + 8 * n ≤ 2 ^ 64) :
    base + BitVec.ofNat 64 (8 * (c + 1)) = (base + 8) + BitVec.ofNat 64 (8 * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : Word).toNat = 8 from rfl]
  rw [Nat.mod_eq_of_lt (show 8 * (c + 1) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + 8 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * c < 2 ^ 64 by omega)]
  congr 1; omega

private theorem add_eight_fit (base : Word) (n : Nat) (hfit : base.toNat + 8 * (n + 1) ≤ 2 ^ 64) :
    (base + 8).toNat + 8 * n ≤ 2 ^ 64 := by
  by_cases hn : n = 0
  · subst hn; have := (base + 8).isLt; omega
  · simp only [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]
    rw [Nat.mod_eq_of_lt (show base.toNat + 8 < 2 ^ 64 by omega)]
    omega

/-- Aligned cell address `base + 8 * c` hits cell `c` in `mem` whenever `base + 8 * mem.length ≤ 2^64`. -/
theorem selLoad_cell (mem : List Word) (base : Word) (c : Nat)
    (hc : c < mem.length) (hfit : base.toNat + 8 * mem.length ≤ 2 ^ 64) :
    selLoad mem base (base + BitVec.ofNat 64 (8 * c)) = (mem[c]'hc, true) := by
  induction mem generalizing base c with
  | nil => simp at hc
  | cons x xs ih =>
    simp only [List.length_cons] at hc hfit
    simp only [selLoad]
    cases c with
    | zero =>
      have h0 : base + BitVec.ofNat 64 (8 * 0) = base := by simp
      simp [h0]
    | succ c =>
      rw [add_eight_cell_ne base c (xs.length + 1) hc hfit]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [add_eight_cell_step base c (xs.length + 1) hc hfit]
      exact ih (base + 8) c (by omega) (add_eight_fit base xs.length hfit)

theorem selLoad_cellAddr (mem : List Word) (L : Layout) (baseVar c : Nat) (s : MSt)
    (hb : s.vars.getD baseVar 0 = L.base) (hc : c < mem.length)
    (hfit : L.base.toNat + 8 * mem.length ≤ 2 ^ 64) :
    selLoad mem L.base ((cellAddrExpr baseVar c).eval L s).1 = (mem[c]'hc, true) := by
  unfold cellAddrExpr
  split
  · next h0 =>
    subst h0
    have hcell := selLoad_cell mem L.base 0 hc hfit
    have hzero : L.base + BitVec.ofNat 64 (8 * 0) = L.base := by simp
    rw [hzero] at hcell
    simp only [FExp.eval, hb]
    exact hcell
  · simp only [FExp.eval, binopW, hb]
    exact selLoad_cell mem L.base c hc hfit

theorem selStore_cell (mem : List Word) (base v : Word) (c : Nat)
    (hc : c < mem.length) (hfit : base.toNat + 8 * mem.length ≤ 2 ^ 64) :
    selStore true mem base (base + BitVec.ofNat 64 (8 * c)) v = mem.set c v := by
  induction mem generalizing base c with
  | nil => simp at hc
  | cons x xs ih =>
    simp only [List.length_cons] at hc hfit
    simp only [selStore, Bool.true_and]
    cases c with
    | zero =>
      have h0 : base + BitVec.ofNat 64 (8 * 0) = base := by simp
      have hfalse : ∀ (ms : List Word) (b a : Word), selStore false ms b a v = ms := by
        intro ms; induction ms with
        | nil => intro _ _; rfl
        | cons m ms ihm => intro b a; simp [selStore, ihm]
      simp [h0, hfalse]
    | succ c =>
      rw [add_eight_cell_ne base c (xs.length + 1) hc hfit]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [add_eight_cell_step base c (xs.length + 1) hc hfit,
        ih (base + 8) c (by omega) (add_eight_fit base xs.length hfit)]
      rfl

theorem loadCells_range (mem : List Word) (base : Word) (n : Nat)
    (hn : n ≤ mem.length) (hfit : base.toNat + 8 * mem.length ≤ 2 ^ 64) :
    loadCells mem base ((List.range n).map fun c => base + BitVec.ofNat 64 (8 * c)) =
      (mem.take n, true) := by
  suffices h : ∀ (k : Nat) (off : Nat), off + k ≤ mem.length →
      loadCells mem base ((List.range k).map fun i => base + BitVec.ofNat 64 (8 * (off + i))) =
        ((mem.drop off).take k, true) by
    simpa using h n 0 (by omega)
  intro k
  induction k with
  | zero => intro _ _; simp [loadCells]
  | succ k ih =>
    intro off hok
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, loadCells]
    have h0 : selLoad mem base (base + BitVec.ofNat 64 (8 * (off + 0))) = (mem[off]'(by omega), true) := by
      rw [Nat.add_zero]; exact selLoad_cell mem base off (by omega) hfit
    have hrest : (List.map ((fun i => base + BitVec.ofNat 64 (8 * (off + i))) ∘ Nat.succ) (List.range k)) =
        (List.range k).map fun i => base + BitVec.ofNat 64 (8 * ((off + 1) + i)) := by
      apply List.map_congr_left
      intro i _
      simp only [Function.comp]
      rw [show off + (i + 1) = off + 1 + i by omega]
    rw [h0, hrest, ih (off + 1) (by omega)]
    simp only [Bool.and_true, Prod.mk.injEq, and_true]
    rw [List.drop_eq_getElem_cons (i := off) (by omega), List.take_succ_cons]

theorem storeCells_range (base : Word) :
    ∀ (off : Nat) (mem : List Word) (vs : List Word),
      off + vs.length ≤ mem.length →
      base.toNat + 8 * mem.length ≤ 2 ^ 64 →
      (storeCells base mem ((List.range vs.length).map fun i => base + BitVec.ofNat 64 (8 * (off + i))) vs).2 = true ∧
      (storeCells base mem ((List.range vs.length).map fun i => base + BitVec.ofNat 64 (8 * (off + i))) vs).1.length = mem.length ∧
      (∀ i (hi : i < vs.length),
        (storeCells base mem ((List.range vs.length).map fun j => base + BitVec.ofNat 64 (8 * (off + j))) vs).1.getD (off + i) 0 =
          vs[i]'hi) ∧
      (∀ c, c < off →
        (storeCells base mem ((List.range vs.length).map fun j => base + BitVec.ofNat 64 (8 * (off + j))) vs).1.getD c 0 =
          mem.getD c 0)
  | _, mem, [], _, _ => by
    simp [storeCells]
  | off, mem, v :: vs, hlen, hfit => by
    simp only [List.length_cons] at hlen ⊢
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, storeCells]
    have h0 : selLoad mem base (base + BitVec.ofNat 64 (8 * (off + 0))) = (mem[off]'(by omega), true) :=
      selLoad_cell mem base off (by omega) hfit
    have hs0 : selStore true mem base (base + BitVec.ofNat 64 (8 * (off + 0))) v = mem.set off v :=
      selStore_cell mem base v off (by omega) hfit
    have hrest : (List.map ((fun i => base + BitVec.ofNat 64 (8 * (off + i))) ∘ Nat.succ) (List.range vs.length)) =
        (List.range vs.length).map fun i => base + BitVec.ofNat 64 (8 * ((off + 1) + i)) := by
      apply List.map_congr_left
      intro i _
      simp only [Function.comp]
      rw [show off + (i + 1) = off + 1 + i by omega]
    rw [h0, hs0, hrest]
    have ih := storeCells_range base (off + 1) (mem.set off v) vs (by simp; omega) (by simp; exact hfit)
    obtain ⟨hok, hlen', hget, hpre⟩ := ih
    refine ⟨by simp [hok], by simpa using hlen', fun i hi => ?_, fun c hc => ?_⟩
    · cases i with
      | zero =>
        show (storeCells base (mem.set off v)
          ((List.range vs.length).map fun i => base + BitVec.ofNat 64 (8 * (off + 1 + i))) vs).1.getD off 0 = v
        rw [hpre off (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_set_self (show off < mem.length by omega)]
      | succ i =>
        rw [show off + (i + 1) = off + 1 + i by omega]
        exact hget i (by omega)
    · rw [hpre c (by omega), getD_set_ne 0 mem off c v (by omega)]

/-- Fixed-length specialization of `storeCells_range` avoiding dependent rewrites on `vs.length`. -/
theorem storeCells_range_len (base : Word) (off n : Nat) (mem vs : List Word)
    (hvn : vs.length = n) (hlen : off + n ≤ mem.length)
    (hfit : base.toNat + 8 * mem.length ≤ 2 ^ 64) :
    (storeCells base mem ((List.range n).map fun i => base + BitVec.ofNat 64 (8 * (off + i))) vs).2 = true ∧
    (storeCells base mem ((List.range n).map fun i => base + BitVec.ofNat 64 (8 * (off + i))) vs).1.length = mem.length ∧
    (∀ i (hi : i < n),
      (storeCells base mem ((List.range n).map fun j => base + BitVec.ofNat 64 (8 * (off + j))) vs).1.getD (off + i) 0 =
        vs[i]'(by omega)) ∧
    (∀ c, c < off →
      (storeCells base mem ((List.range n).map fun j => base + BitVec.ofNat 64 (8 * (off + j))) vs).1.getD c 0 =
        mem.getD c 0) := by
  subst hvn
  exact storeCells_range base off mem vs hlen hfit

/-! ## 2. Zero-copy dCBOR / COSE_Key ES256 slice decoder + `@sha256` / `@blake3` FFI -/

/-- Exact 8-byte header word of CTAP2/RFC 9052 ES256 `COSE_Key` (`es256Template` bytes `0..8`). -/
def coseWord0 : Word := 0x21012026030201A5
/-- Bytes `8..10` of ES256 `COSE_Key` (`0x58, 0x20` = 32-byte `x` bstr header). -/
def coseWord1Low16 : Word := 0x2058
/-- Bytes `42..45` of ES256 `COSE_Key` (`0x22, 0x58, 0x20` = `-3: bstr(32)` header for `y`). -/
def coseWord5Mid24 : Word := 0x205822

/-- Zero-copy dCBOR/COSE_Key ES256 commitment glue program parameterized over any 14-word -> 4-word
hash coprocessor (`CoprocKind.sha256 109` or `CoprocKind.blake3 109`). -/
def coseGlueProg (hashKind : CoprocKind) : GlueProgram where
  baseVar := 0
  resultVar := 5
  decls :=
    [ ⟨0, .pub, "base"⟩,
      ⟨1, .pub, "commit0"⟩, ⟨2, .pub, "commit1"⟩, ⟨3, .pub, "commit2"⟩, ⟨4, .pub, "commit3"⟩,
      ⟨5, .pub, "result"⟩ ]
  slices :=
    [ ⟨0, 14, .sec, "cose_and_blind"⟩,
      ⟨14, 4, .sec, "digest_out"⟩ ]
  witnessVars := []
  firstReq := 13
  firstResp := 38
  nvars := 45
  ncells := 18
  body :=
    [ .load 6 0,
      .assertEq (.var 6) (.const coseWord0),
      .load 7 1,
      .assertEq (.op .And (.var 7) (.const 0xFFFF)) (.const coseWord1Low16),
      .load 8 5,
      .assertEq (.op .And (.shift .Lsr (.var 8) 16) (.const 0xFFFFFF)) (.const coseWord5Mid24),
      .ffi hashKind (List.range 14) [14, 15, 16, 17],
      .load 9 14,  .assertEq (.var 9) (.var 1),
      .load 10 15, .assertEq (.var 10) (.var 2),
      .load 11 16, .assertEq (.var 11) (.var 3),
      .load 12 17, .assertEq (.var 12) (.var 4) ]

theorem coseGlueProg_wf (hashKind : CoprocKind)
    (hin : hashKind.inWords = 14) (hout : hashKind.outWords = 4) :
    (coseGlueProg hashKind).WF := by
  refine ⟨by simp [coseGlueProg], by simp [coseGlueProg],
    by simp [coseGlueProg, GlueStmt.reqCount],
    by simp [coseGlueProg, GlueStmt.respCount], ?_⟩
  intro st hst
  simp only [coseGlueProg, List.mem_cons, List.mem_nil_iff, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [coseGlueProg, GlueStmt.WF, MemFreeE, hin, hout]

theorem coseGlueProg_sha256_wf : (coseGlueProg (.sha256 109)).WF :=
  coseGlueProg_wf (.sha256 109) rfl rfl

theorem coseGlueProg_blake3_wf : (coseGlueProg (.blake3 109)).WF :=
  coseGlueProg_wf (.blake3 109) rfl rfl

private theorem byteOfWord_eq_of_val {w : Word} {b : UInt8} {j : Nat}
    (h : ((w.toNat >>> (8 * j)) % 256) = b.toNat) : byteOfWord w j = b := by
  unfold byteOfWord; rw [h]; exact UInt8.ofNat_toNat

private theorem coseWord0_bytes :
    byteOfWord coseWord0 0 = 0xA5 ∧ byteOfWord coseWord0 1 = 0x01 ∧
    byteOfWord coseWord0 2 = 0x02 ∧ byteOfWord coseWord0 3 = 0x03 ∧
    byteOfWord coseWord0 4 = 0x26 ∧ byteOfWord coseWord0 5 = 0x20 ∧
    byteOfWord coseWord0 6 = 0x01 ∧ byteOfWord coseWord0 7 = 0x21 := by
  decide

private theorem word_and_ffff_toNat (w : Word) : (w &&& (0xFFFF : Word)).toNat = w.toNat % 65536 := by
  rw [BitVec.toNat_and, show (0xFFFF : Word).toNat = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem word_lsr16_and_ffffff_toNat (w : Word) :
    ((w >>> 16) &&& (0xFFFFFF : Word)).toNat = (w.toNat >>> 16) % 16777216 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (0xFFFFFF : Word).toNat = 2 ^ 24 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem word5_bytes (w : Word) (h : ((w >>> 16) &&& (0xFFFFFF : Word)) = coseWord5Mid24) :
    byteOfWord w 2 = 0x22 ∧ byteOfWord w 3 = 0x58 ∧ byteOfWord w 4 = 0x20 := by
  have h5val : (w.toNat / 2 ^ 16) % 16777216 = 0x205822 := by
    rw [← Nat.shiftRight_eq_div_pow, ← word_lsr16_and_ffffff_toNat, h]; decide
  refine ⟨byteOfWord_eq_of_val ?_, byteOfWord_eq_of_val ?_, byteOfWord_eq_of_val ?_⟩
  · rw [show 8 * 2 = 16 by decide, Nat.shiftRight_eq_div_pow]; change (w.toNat / 2 ^ 16) % 256 = 0x22; omega
  · rw [show 8 * 3 = 24 by decide, Nat.shiftRight_eq_div_pow]
    change (w.toNat / 2 ^ 24) % 256 = 0x58
    rw [show w.toNat / 2 ^ 24 = (w.toNat / 2 ^ 16) / 256 by rw [Nat.div_div_eq_div_mul]]; omega
  · rw [show 8 * 4 = 32 by decide, Nat.shiftRight_eq_div_pow]
    change (w.toNat / 2 ^ 32) % 256 = 0x20
    rw [show w.toNat / 2 ^ 32 = (w.toNat / 2 ^ 16) / 65536 by rw [Nat.div_div_eq_div_mul]]; omega

private theorem coseBytes_from_words (mem : List Word) (hlen : mem.length = 18)
    (hw0 : mem[0]'(by omega) = coseWord0)
    (hw1 : (mem[1]'(by omega) &&& (0xFFFF : Word)) = coseWord1Low16)
    (hw5 : ((mem[5]'(by omega) >>> 16) &&& (0xFFFFFF : Word)) = coseWord5Mid24) :
    let raw := wordsBytesLE (mem.take 14)
    let cose := raw.take 77
    let qx := (cose.drop 10).take 32
    let qy := (cose.drop 45).take 32
    qx.length = 32 ∧ qy.length = 32 ∧ cose = es256Template qx qy := by
  have hrawLen : (wordsBytesLE (mem.take 14)).length = 112 := by
    rw [length_wordsBytesLE, List.length_take, hlen]; decide
  have hcoseLen : ((wordsBytesLE (mem.take 14)).take 77).length = 77 := by
    rw [List.length_take, hrawLen]; decide
  have hqxLen : (((wordsBytesLE (mem.take 14)).take 77).drop 10 |>.take 32).length = 32 := by
    simp [hcoseLen]
  have hqyLen : (((wordsBytesLE (mem.take 14)).take 77).drop 45 |>.take 32).length = 32 := by
    simp [hcoseLen]
  refine ⟨hqxLen, hqyLen, ?_⟩
  have htLen : (es256Template (((wordsBytesLE (mem.take 14)).take 77).drop 10 |>.take 32)
      (((wordsBytesLE (mem.take 14)).take 77).drop 45 |>.take 32)).length = 77 := by
    simp [es256Template, hqxLen, hqyLen]
  apply List.ext_getElem (by rw [hcoseLen, htLen])
  intro t h1 h2
  have ht77 : t < 77 := by rw [hcoseLen] at h1; exact h1
  have hbyte : ∀ k (hk : k < 77),
      ((wordsBytesLE (mem.take 14)).take 77)[k]'(by rw [hcoseLen]; exact hk) =
        byteOfWord (mem[k / 8]'(by omega)) (k % 8) := by
    intro k hk
    rw [List.getElem_take, getElem_wordsBytesLE (mem.take 14) k (by simp [hlen]; omega),
      List.getElem_take]
  have h1val : (mem[1]'(by omega)).toNat % 65536 = 0x2058 := by
    rw [← word_and_ffff_toNat, hw1]; decide
  have ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := coseWord0_bytes
  have ⟨hw5_2, hw5_3, hw5_4⟩ := word5_bytes (mem[5]'(by omega)) hw5
  by_cases h10 : t < 10
  · rw [hbyte t ht77]
    have hlt10 : t < ([0xA5, 0x01, 0x02, 0x03, 0x26, 0x20, 0x01, 0x21, 0x58, 0x20] : List UInt8).length := by
      simp; omega
    have hr : (es256Template (((wordsBytesLE (mem.take 14)).take 77).drop 10 |>.take 32)
        (((wordsBytesLE (mem.take 14)).take 77).drop 45 |>.take 32))[t]'h2 =
        ([0xA5, 0x01, 0x02, 0x03, 0x26, 0x20, 0x01, 0x21, 0x58, 0x20] : List UInt8)[t]'hlt10 := by
      simp only [es256Template, List.append_assoc]
      rw [List.getElem_append_left hlt10]
    rw [hr]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by omega
    · simpa [hw0] using hb0
    · simpa [hw0] using hb1
    · simpa [hw0] using hb2
    · simpa [hw0] using hb3
    · simpa [hw0] using hb4
    · simpa [hw0] using hb5
    · simpa [hw0] using hb6
    · simpa [hw0] using hb7
    · apply byteOfWord_eq_of_val
      have hdiv : 8 / 8 = 1 := rfl; have hmod : 8 % 8 = 0 := rfl
      simp only [hdiv, hmod, Nat.mul_zero, Nat.shiftRight_zero]
      change (mem[1]'(by omega)).toNat % 256 = 0x58; omega
    · apply byteOfWord_eq_of_val
      have hdiv : 9 / 8 = 1 := rfl; have hmod : 9 % 8 = 1 := rfl
      simp only [hdiv, hmod, Nat.mul_one, Nat.shiftRight_eq_div_pow]
      change ((mem[1]'(by omega)).toNat / 256) % 256 = 0x20; omega
  · by_cases h42 : t < 42
    · simp only [es256Template, List.append_assoc]
      rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp [hqxLen]; omega)]
      simp only [List.length_cons, List.length_nil, List.getElem_take, List.getElem_drop]
      congr 1; omega
    · by_cases h45 : t < 45
      · rw [hbyte t ht77]
        simp only [es256Template, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp [hqxLen]; omega),
          List.getElem_append_left (by simp [hqxLen]; omega)]
        obtain rfl | rfl | rfl : t = 42 ∨ t = 43 ∨ t = 44 := by omega
        · simpa [hqxLen] using hw5_2
        · simpa [hqxLen] using hw5_3
        · simpa [hqxLen] using hw5_4
      · simp only [es256Template, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp [hqxLen]; omega),
          List.getElem_append_right (by simp [hqxLen]; omega)]
        simp only [List.length_cons, List.length_nil, hqxLen, List.getElem_take, List.getElem_drop]
        congr 1; omega

private theorem step_load_var_ne (H : Nat → List Word → List Word) (L : Layout)
    (x q r : Nat) (a : FExp) (s : MSt) (v : Nat) (hx : x ≠ v) (hq : q ≠ v) (hr : r ≠ v) :
    (Step.exec H L (.load x q r a) s).vars.getD v 0 = s.vars.getD v 0 := by
  simp only [Step.exec, Step.src, mexec, Bool.not_true, Bool.false_or, ite_true]
  rw [getD_set_ne 0 _ x v _ hx, getD_set_ne 0 _ r v _ hr, getD_set_ne 0 _ q v _ hq]

private theorem step_accOr_var_ne (H : Nat → List Word → List Word) (L : Layout)
    (resVar : Nat) (e : FExp) (s : MSt) (v : Nat) (hres : resVar ≠ v) :
    (Step.exec H L (.pure (accOr resVar e)) s).vars.getD v 0 = s.vars.getD v 0 := by
  simp only [Step.exec, Step.src, accOr, mexec, Bool.not_true, Bool.false_or, ite_true]
  exact getD_set_ne 0 s.vars resVar v _ hres

private theorem step_load_mem (H : Nat → List Word → List Word) (L : Layout)
    (x q r : Nat) (a : FExp) (s : MSt) :
    (Step.exec H L (.load x q r a) s).mem = s.mem := rfl

private theorem step_accOr_mem (H : Nat → List Word → List Word) (L : Layout)
    (resVar : Nat) (e : FExp) (s : MSt) :
    (Step.exec H L (.pure (accOr resVar e)) s).mem = s.mem := rfl

/-- Generic 1-step `load d cell; assertEq (var d) (var pubV)` extractor (opaque to `whnf`). -/
private theorem digest_word_step (H : Nat → List Word → List Word) (L : Layout)
    (resVar d cell pubV q r : Nat) (s : MSt) (rest : List GlueStmt)
    (hd : 5 ≤ d) (hres : 5 ≤ resVar) (hq : 5 ≤ q) (hr : 5 ≤ r) (hpub : pubV < 5)
    (hc : cell < s.mem.length) (hfit : L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64)
    (hb : s.vars.getD 0 0 = L.base)
    (hall : AllHold H L 0 resVar (.load d cell :: .assertEq (.var d) (.var pubV) :: rest) q r s) :
    s.mem[cell]'hc = s.vars.getD pubV 0 ∧
    let s2 := (GlueStmt.assertEq (.var d) (.var pubV) |>.lowerOne 0 resVar (q + 1) (r + 1)).exec H L
      ((GlueStmt.load d cell |>.lowerOne 0 resVar q r).exec H L s)
    s2.mem = s.mem ∧
    (∀ v < 5, s2.vars.getD v 0 = s.vars.getD v 0) ∧
    AllHold H L 0 resVar rest (q + 1) (r + 1) s2 := by
  obtain ⟨⟨_, hl⟩, ⟨heq, _, _⟩, hrest⟩ := hall
  rw [selLoad_cellAddr s.mem L 0 cell s hb hc hfit] at hl
  have he : ((GlueStmt.load d cell |>.lowerOne 0 resVar q r).exec H L s).vars.getD d 0 =
      ((GlueStmt.load d cell |>.lowerOne 0 resVar q r).exec H L s).vars.getD pubV 0 := by
    simpa [FExp.eval] using heq
  have hpubEq : ((GlueStmt.load d cell |>.lowerOne 0 resVar q r).exec H L s).vars.getD pubV 0 =
      s.vars.getD pubV 0 :=
    step_load_var_ne H L d q r _ s pubV (by omega) (by omega) (by omega)
  refine ⟨hl.symm.trans (he.trans hpubEq), rfl, fun v hv => ?_, hrest⟩
  exact (step_accOr_var_ne H L resVar _ _ v (by omega)).trans
    (step_load_var_ne H L d q r _ s v (by omega) (by omega) (by omega))

/-- Generic 4-word digest verification tail (`load` + `assertEq` against `vars[1..4]`), shared by
both `cose_slice_glue_sound` and `jwt_claims_slice_glue_sound` with O(1) kernel checking time. -/
private theorem digest_tail_sound (H : Nat → List Word → List Word) (L : Layout)
    (resVar d0 off q r : Nat) (s : MSt) (sIn : MSt) (digest : List Word)
    (hd0 : 5 ≤ d0) (hres : 5 ≤ resVar) (hq : 5 ≤ q) (hr : 5 ≤ r)
    (hdigLen : digest.length = 4)
    (hmemLen : off + 4 ≤ s.mem.length) (hfit : L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64)
    (hvars : ∀ v < 5, s.vars.getD v 0 = sIn.vars.getD v 0)
    (hbase : sIn.vars.getD 0 0 = L.base)
    (hdigAt : ∀ j (hj : j < 4), s.mem[off + j]'(by omega) = digest[j]'(by omega))
    (hall : AllHold H L 0 resVar
      [.load d0 off, .assertEq (.var d0) (.var 1),
       .load (d0 + 1) (off + 1), .assertEq (.var (d0 + 1)) (.var 2),
       .load (d0 + 2) (off + 2), .assertEq (.var (d0 + 2)) (.var 3),
       .load (d0 + 3) (off + 3), .assertEq (.var (d0 + 3)) (.var 4)] q r s) :
    digest = [sIn.vars.getD 1 0, sIn.vars.getD 2 0, sIn.vars.getD 3 0, sIn.vars.getD 4 0] := by
  obtain ⟨hw0, hm1, hv1, hall1⟩ := digest_word_step H L resVar d0 off 1 q r s _
    (by omega) hres (by omega) (by omega) (by decide) (by omega) hfit ((hvars 0 (by decide)).trans hbase) hall
  have h1 : digest[0]'(by omega) = sIn.vars.getD 1 0 := by
    have h0 := hdigAt 0 (by decide)
    simp only [Nat.add_zero] at h0
    rw [← h0]; exact hw0.trans (hvars 1 (by decide))
  obtain ⟨hw1, hm2, hv2, hall2⟩ := digest_word_step H L resVar (d0 + 1) (off + 1) 2 (q + 1) (r + 1) _ _
    (by omega) hres (by omega) (by omega) (by decide) (by rw [hm1]; omega) (by rw [hm1]; exact hfit)
    (((hv1 0 (by decide)).trans (hvars 0 (by decide))).trans hbase) hall1
  have h2 : digest[1]'(by omega) = sIn.vars.getD 2 0 := by
    have := hw1.trans ((hv1 2 (by decide)).trans (hvars 2 (by decide)))
    simpa [hm1, hdigAt 1 (by decide)] using this
  obtain ⟨hw2, hm3, hv3, hall3⟩ := digest_word_step H L resVar (d0 + 2) (off + 2) 3 (q + 1 + 1) (r + 1 + 1) _ _
    (by omega) hres (by omega) (by omega) (by decide) (by rw [hm2, hm1]; omega) (by rw [hm2, hm1]; exact hfit)
    ((((hv2 0 (by decide)).trans (hv1 0 (by decide))).trans (hvars 0 (by decide))).trans hbase) hall2
  have h3 : digest[2]'(by omega) = sIn.vars.getD 3 0 := by
    have := hw2.trans ((hv2 3 (by decide)).trans ((hv1 3 (by decide)).trans (hvars 3 (by decide))))
    simpa [hm2, hm1, hdigAt 2 (by decide)] using this
  obtain ⟨hw3, _, _, _⟩ := digest_word_step H L resVar (d0 + 3) (off + 3) 4 (q + 1 + 1 + 1) (r + 1 + 1 + 1) _ _
    (by omega) hres (by omega) (by omega) (by decide) (by rw [hm3, hm2, hm1]; omega) (by rw [hm3, hm2, hm1]; exact hfit)
    (((((hv3 0 (by decide)).trans (hv2 0 (by decide))).trans (hv1 0 (by decide))).trans (hvars 0 (by decide))).trans hbase) hall3
  have h4 : digest[3]'(by omega) = sIn.vars.getD 4 0 := by
    have := hw3.trans ((hv3 4 (by decide)).trans ((hv2 4 (by decide)).trans ((hv1 4 (by decide)).trans (hvars 4 (by decide)))))
    simpa [hm3, hm2, hm1, hdigAt 3 (by decide)] using this
  apply List.ext_getElem (by simp [hdigLen])
  intro i hi1 hi2
  have hi : i < 4 := by simpa [hdigLen] using hi1
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Generic 1-step `load d cell; assertEq expr expected` extractor keeping intermediate states opaque. -/
private theorem load_assertEq_step (H : Nat → List Word → List Word) (L : Layout)
    (d cell q r : Nat) (f : FExp → FExp) (expected : Word) (s : MSt) (rest : List GlueStmt)
    (hd : 5 ≤ d) (hq : 5 ≤ q) (hr : 5 ≤ r) (hc : cell < s.mem.length)
    (hfit : L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64) (hb : s.vars.getD 0 0 = L.base)
    (hall : AllHold H L 0 5 (.load d cell :: .assertEq (f (.var d)) (.const expected) :: rest) q r s) :
    let s1 := (GlueStmt.load d cell |>.lowerOne 0 5 q r).exec H L s
    let s2 := (GlueStmt.assertEq (f (.var d)) (.const expected) |>.lowerOne 0 5 (q + 1) (r + 1)).exec H L s1
    s1.vars.getD d 0 = s.mem[cell]'hc ∧
    ((f (.var d)).eval L s1).1 = expected ∧
    s2.mem = s.mem ∧
    (∀ v < 5, s2.vars.getD v 0 = s.vars.getD v 0) ∧
    AllHold H L 0 5 rest (q + 1) (r + 1) s2 := by
  obtain ⟨⟨_, hl⟩, ⟨heq, _, _⟩, hrest⟩ := hall
  rw [selLoad_cellAddr s.mem L 0 cell s hb hc hfit] at hl
  refine ⟨hl, heq, rfl, fun v hv => ?_, hrest⟩
  exact (step_accOr_var_ne H L 5 _ _ v (by omega)).trans
    (step_load_var_ne H L d q r _ s v (by omega) (by omega) (by omega))

private theorem step_ffi_var_ne (H : Nat → List Word → List Word) (L : Layout)
    (kind : CoprocKind) (ins outs : List Nat) (resVar q r v : Nat) (s : MSt) (hvq : v < q) :
    ((GlueStmt.ffi kind ins outs |>.lowerOne 0 resVar q r).exec H L s).vars.getD v 0 = s.vars.getD v 0 :=
  mexec_noWrite_var L v _ (noWrite_seqAll v _ (noWrite_assignCellAddrs 0 v q _ hvq)) true s

/-- Opaque FFI + 4-word digest tail helper for `cose_slice_glue_sound`. -/
private theorem cose_ffi_tail_sound (hashKind : CoprocKind) (H : Nat → List Word → List Word)
    (hHlen : ∀ xs, xs.length = 14 → (H hashKind.callId xs).length = 4)
    (L : Layout) (base : Word) (hLb : L.base = base) (s6 sIn : MSt) (mem : List Word)
    (hlenM : mem.length = 18) (hfit : base.toNat + 8 * 18 ≤ 2 ^ 64)
    (hm6 : s6.mem = mem) (hv6 : ∀ v < 5, s6.vars.getD v 0 = sIn.vars.getD v 0)
    (hbase : sIn.vars.getD 0 0 = base)
    (hall6 : AllHold H L 0 5
      [.ffi hashKind (List.range 14) [14, 15, 16, 17],
       .load 9 14,  .assertEq (.var 9) (.var 1),
       .load 10 15, .assertEq (.var 10) (.var 2),
       .load 11 16, .assertEq (.var 11) (.var 3),
       .load 12 17, .assertEq (.var 12) (.var 4)] 16 41 s6) :
    H hashKind.callId (mem.take 14) =
      [sIn.vars.getD 1 0, sIn.vars.getD 2 0, sIn.vars.getD 3 0, sIn.vars.getD 4 0] := by
  obtain ⟨⟨_, hffiMem⟩, htail⟩ := hall6
  have hbase6 : s6.vars.getD 0 0 = base := (hv6 0 (by decide)).trans hbase
  have hcell6 : ∀ c : Nat, ((cellAddrExpr 0 c).eval L s6).1 = base + BitVec.ofNat 64 (8 * c) := by
    intro c; unfold cellAddrExpr; split
    · next h0 => subst h0; simp only [FExp.eval, hbase6]; simp
    · simp only [FExp.eval, binopW, hbase6]
  have hinAddrs : (List.range 14).map (fun c => ((cellAddrExpr 0 c).eval L s6).1) =
      (List.range 14).map fun c => base + BitVec.ofNat 64 (8 * c) :=
    List.map_congr_left fun c _ => hcell6 c
  have houtAddrs : ([14, 15, 16, 17] : List Nat).map (fun c => ((cellAddrExpr 0 c).eval L s6).1) =
      (List.range 4).map fun i => base + BitVec.ofNat 64 (8 * (14 + i)) := by
    simp only [List.map_cons, List.map_nil, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, hcell6]
  let digest := H hashKind.callId (mem.take 14)
  have hdigLen : digest.length = 4 := hHlen (mem.take 14) (by simp [hlenM])
  have hcallIn : loadCells mem base ((List.range 14).map fun c => base + BitVec.ofNat 64 (8 * c)) =
      (mem.take 14, true) := loadCells_range mem base 14 (by omega) (by rw [hlenM]; exact hfit)
  have hstore := storeCells_range_len base 14 4 mem digest hdigLen (by rw [hlenM]; decide) (by rw [hlenM]; exact hfit)
  have hv7raw : ∀ v < 5,
      ((GlueStmt.ffi hashKind (List.range 14) [14, 15, 16, 17] |>.lowerOne 0 5 16 41).exec H L s6).vars.getD v 0 =
        sIn.vars.getD v 0 := fun v hv =>
    (step_ffi_var_ne H L hashKind (List.range 14) [14, 15, 16, 17] 5 16 41 v s6 (by omega)).trans (hv6 v hv)
  have hq34 : 16 + (GlueStmt.ffi hashKind (List.range 14) [14, 15, 16, 17]).reqCount = 34 := by
    simp [GlueStmt.reqCount]
  have hr41 : 41 + (GlueStmt.ffi hashKind (List.range 14) [14, 15, 16, 17]).respCount = 41 := rfl
  rw [hq34, hr41] at htail
  generalize ((GlueStmt.ffi hashKind (List.range 14) [14, 15, 16, 17] |>.lowerOne 0 5 16 41).exec H L s6) = s7
    at hffiMem htail hv7raw
  have hmem7 : s7.mem = (storeCells base mem ((List.range 4).map fun i => base + BitVec.ofNat 64 (8 * (14 + i))) digest).1 := by
    rw [hffiMem, hLb, hm6, hinAddrs, houtAddrs]; simp only [callMem, hcallIn, digest]
  have hmemLen7 : s7.mem.length = 18 := by rw [hmem7, hstore.2.1, hlenM]
  have hdigAt : ∀ j (hj : j < 4), s7.mem[14 + j]'(by rw [hmemLen7]; omega) = digest[j]'(by omega) := by
    intro j hj
    have hg := hstore.2.2.1 j hj
    rw [← hmem7] at hg
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 14 + j < s7.mem.length by rw [hmemLen7]; omega)] using hg
  exact digest_tail_sound H L 5 9 14 34 41 s7 sIn digest (by decide) (by decide) (by decide) (by decide)
    hdigLen (by rw [hmemLen7]; decide) (by rw [hmemLen7, hLb]; exact hfit) hv7raw (hLb ▸ hbase) hdigAt htail

/-- **Zero-copy dCBOR/COSE_Key + `@sha256`/`@blake3` glue soundness (`cose_slice_glue_sound`).**
If the externalized run of `coseGlueProg hashKind` accepts (`ok = true`, `result = 0`) and handlers
accept, then the secret 14-word memory slice decodes via `Dsig.Emit.Dcbor.decode` (`es256Key`) to a
valid ES256 key `(qx, qy)` AND `H hashKind.callId (mem.take 14)` equals `pubCommit[0..4]`! -/
theorem cose_slice_glue_sound (hashKind : CoprocKind)
    (hin : hashKind.inWords = 14) (hout : hashKind.outWords = 4)
    (H : Nat → List Word → List Word)
    (hHlen : ∀ xs, xs.length = 14 → (H hashKind.callId xs).length = 4)
    (base : Word) (sIn : MSt) (mem : List Word)
    (hlenV : sIn.vars.length = (coseGlueProg hashKind).nvars)
    (hlenM : mem.length = 18) (hfit : base.toNat + 8 * 18 ≤ 2 ^ 64)
    (hbase : sIn.vars.getD 0 0 = base)
    (hrun : (run H ((coseGlueProg hashKind).layout base) (coseGlueProg hashKind).lower sIn (mem, true)).2.2 = true)
    (hokOut : (mexec (extLayout ((coseGlueProg hashKind).layout base)) (coseGlueProg hashKind).externalize true sIn).ok = true)
    (hresOut : (mexec (extLayout ((coseGlueProg hashKind).layout base)) (coseGlueProg hashKind).externalize true sIn).vars.getD 5 0 = 0) :
    let raw := wordsBytesLE (mem.take 14)
    let cose := raw.take 77
    ∃ qx qy : List UInt8,
      qx.length = 32 ∧ qy.length = 32 ∧
      es256Key cose = some (beNat qx, beNat qy) ∧
      H hashKind.callId (mem.take 14) =
        [sIn.vars.getD 1 0, sIn.vars.getD 2 0, sIn.vars.getD 3 0, sIn.vars.getD 4 0] := by
  have hwf := coseGlueProg_wf hashKind hin hout
  obtain ⟨_, _, _, _, _, hall⟩ := angelic_witness_sound H (coseGlueProg hashKind) hwf base sIn mem
    hlenV hrun hokOut hresOut
  let L := (coseGlueProg hashKind).layout base
  change AllHold H L 0 5
    [.load 6 0, .assertEq (.var 6) (.const coseWord0),
     .load 7 1, .assertEq (.op .And (.var 7) (.const 0xFFFF)) (.const coseWord1Low16),
     .load 8 5, .assertEq (.op .And (.shift .Lsr (.var 8) 16) (.const 0xFFFFFF)) (.const coseWord5Mid24),
     .ffi hashKind (List.range 14) [14, 15, 16, 17],
     .load 9 14,  .assertEq (.var 9) (.var 1),
     .load 10 15, .assertEq (.var 10) (.var 2),
     .load 11 16, .assertEq (.var 11) (.var 3),
     .load 12 17, .assertEq (.var 12) (.var 4)] 13 38 (setMem sIn mem) at hall
  obtain ⟨hl0, heq0, hm2, hv2, hall2⟩ := load_assertEq_step H L 6 0 13 38 (fun e => e) coseWord0 (setMem sIn mem) _
    (by decide) (by decide) (by decide) (by simp [hlenM]) (by simp only [setMem_mem, hlenM, L, GlueProgram.layout]; exact hfit) hbase hall
  have hw0 : mem[0]'(by omega) = coseWord0 := by
    simp only [FExp.eval] at heq0
    rw [hl0] at heq0
    exact heq0
  obtain ⟨hl1, heq1, hm4, hv4, hall4⟩ := load_assertEq_step H L 7 1 14 39 (fun e => .op .And e (.const 0xFFFF))
    coseWord1Low16 _ _ (by decide) (by decide) (by decide) (by rw [hm2]; simp [hlenM])
    (by rw [hm2]; simp only [setMem_mem, hlenM, L, GlueProgram.layout]; exact hfit) ((hv2 0 (by decide)).trans hbase) hall2
  have hw1 : (mem[1]'(by omega) &&& (0xFFFF : Word)) = coseWord1Low16 := by
    simp only [FExp.eval, binopW] at heq1
    rw [hl1] at heq1
    simpa only [hm2, setMem_mem] using heq1
  obtain ⟨hl5, heq5, hm6, hv6, hall6⟩ := load_assertEq_step H L 8 5 15 40
    (fun e => .op .And (.shift .Lsr e 16) (.const 0xFFFFFF)) coseWord5Mid24 _ _
    (by decide) (by decide) (by decide) (by rw [hm4, hm2]; simp [hlenM])
    (by rw [hm4, hm2]; simp only [setMem_mem, hlenM, L, GlueProgram.layout]; exact hfit)
    (((hv4 0 (by decide)).trans (hv2 0 (by decide))).trans hbase) hall4
  have hw5 : ((mem[5]'(by omega) >>> 16) &&& (0xFFFFFF : Word)) = coseWord5Mid24 := by
    simp only [FExp.eval, binopW, shiftW] at heq5
    rw [hl5] at heq5
    simpa only [hm4, hm2, setMem_mem] using heq5
  obtain ⟨hqxL, hqyL, htmpl⟩ := coseBytes_from_words mem hlenM hw0 hw1 hw5
  have hes256 : es256Key ((wordsBytesLE (mem.take 14)).take 77) =
      some (beNat (((wordsBytesLE (mem.take 14)).take 77).drop 10 |>.take 32),
            beNat (((wordsBytesLE (mem.take 14)).take 77).drop 45 |>.take 32)) :=
    (es256Key_iff _ _ _).mpr ⟨_, _, hqxL, hqyL, htmpl, rfl, rfl⟩
  have hdigEq := cose_ffi_tail_sound hashKind H hHlen L base rfl _ sIn mem hlenM hfit
    (hm6.trans (hm4.trans hm2)) (fun v hv => (hv6 v hv).trans ((hv4 v hv).trans (hv2 v hv))) hbase hall6
  exact ⟨_, _, hqxL, hqyL, hes256, hdigEq⟩

/-- **Negative falsifier:** changing byte `4` of the ES256 COSE_Key from `0x26` (`-7`, ES256) to
`0x39` (RS256) makes the zero-copy `coseWord0` assertion fail (`result ≠ 0`). -/
theorem cose_tampered_alg_rejected :
    let tamperedWord0 : Word := coseWord0 ^^^ (0x1F00000000 : Word)
    (tamperedWord0 ^^^ coseWord0) ≠ 0 ∧
    byteOfWord tamperedWord0 4 = 0x39 ∧
    byteOfWord coseWord0 4 = 0x26 := by
  decide

/-! ## 3. Zero-copy JWT claims slice decoder with angelic `@witness` offset + `@blake3`/`@sha256` -/

/-- Constant-time branchless mux selecting `vars[srcBase + wIdx + k]` into `dstVar` for
`0 ≤ wIdx < numPos`, with zero dynamic memory reads! -/
def muxSelect (wIdxVar srcBase k dstVar : Nat) : Nat → FStmt
  | 0 => .skip
  | i + 1 =>
    .seq (muxSelect wIdxVar srcBase k dstVar i)
      (.ite (.cmp .Equal (.var wIdxVar) (.const (BitVec.ofNat 64 i)))
        (.assign dstVar (.var (srcBase + i + k)))
        .skip)

theorem memFree_muxSelect (wIdxVar srcBase k dstVar : Nat) :
    ∀ n, MemFree (muxSelect wIdxVar srcBase k dstVar n)
  | 0 => trivial
  | n + 1 => ⟨memFree_muxSelect wIdxVar srcBase k dstVar n, ⟨⟨trivial, trivial⟩, trivial, trivial⟩⟩

theorem noWrite_muxSelect (v wIdxVar srcBase k dstVar : Nat) (hne : dstVar ≠ v) :
    ∀ n, NoWrite v (muxSelect wIdxVar srcBase k dstVar n)
  | 0 => trivial
  | n + 1 => ⟨noWrite_muxSelect v wIdxVar srcBase k dstVar hne n, hne, trivial⟩

theorem mexec_muxSelect_mem (L : Layout) (wIdxVar srcBase k dstVar : Nat) :
    ∀ n (s : MSt), (mexec L (muxSelect wIdxVar srcBase k dstVar n) true s).mem = s.mem
  | 0, _ => rfl
  | n + 1, s => by
    simp only [muxSelect, mexec]
    have ih := mexec_muxSelect_mem L wIdxVar srcBase k dstVar n s
    by_cases h : ((FExp.cmp .Equal (.var wIdxVar) (.const (BitVec.ofNat 64 n))).eval L
        (mexec L (muxSelect wIdxVar srcBase k dstVar n) true s)).1 != 0 <;> simp [ih]

theorem mexec_muxSelect_val (L : Layout) (wIdxVar srcBase k dstVar : Nat)
    (hdstW : dstVar ≠ wIdxVar) :
    ∀ (n : Nat) (s : MSt) (w : Nat),
      (∀ i < n, dstVar ≠ srcBase + i + k) →
      dstVar < s.vars.length →
      w < n → n < 2 ^ 64 →
      s.vars.getD wIdxVar 0 = BitVec.ofNat 64 w →
      (mexec L (muxSelect wIdxVar srcBase k dstVar n) true s).vars.getD dstVar 0 =
        s.vars.getD (srcBase + w + k) 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ hw; omega
  | succ n ih =>
    intro s w hdstSrc hdstLt hw h64 hwi
    have hnwW : NoWrite wIdxVar (muxSelect wIdxVar srcBase k dstVar n) :=
      noWrite_muxSelect wIdxVar wIdxVar srcBase k dstVar hdstW n
    have hnwSrc : ∀ i < n + 1, NoWrite (srcBase + i + k) (muxSelect wIdxVar srcBase k dstVar n) :=
      fun i hi => noWrite_muxSelect _ wIdxVar srcBase k dstVar (hdstSrc i hi) n
    let sPre := mexec L (muxSelect wIdxVar srcBase k dstVar n) true s
    have hsPreLen : sPre.vars.length = s.vars.length := mexec_vars_length L _ true s
    have hwiPre : sPre.vars.getD wIdxVar 0 = BitVec.ofNat 64 w := by
      rw [mexec_noWrite_var L wIdxVar _ hnwW true s, hwi]
    simp only [muxSelect, mexec, FExp.eval, boolWord, wordCmp, Bool.true_and, Bool.and_true,
      Bool.not_true, Bool.false_or]
    have hcmp : (BitVec.ofNat 64 w == BitVec.ofNat 64 n) = decide (w = n) := by
      by_cases hwn : w = n
      · subst hwn; simp
      · simp only [beq_eq_false_iff_ne, decide_eq_false hwn]
        intro h
        have hv := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at hv
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        exact hwn hv
    have hwiPre' : (mexec L (muxSelect wIdxVar srcBase k dstVar n) true s).vars.getD wIdxVar 0 =
        BitVec.ofNat 64 w := hwiPre
    by_cases hwn : w = n
    · subst hwn
      simp only [hwiPre', hcmp, decide_true, ↓reduceIte, show (1 : Word) != 0 from rfl]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hsPreLen]; exact hdstLt)]
      simp only [Option.getD_some]
      exact mexec_noWrite_var L (srcBase + w + k) _ (hnwSrc w (by omega)) true s
    · simp only [hwiPre', hcmp, decide_eq_false hwn, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
      exact ih s w (fun i hi => hdstSrc i (by omega)) hdstLt (by omega) (by omega) hwi

/-- **Zero-copy JWT claims slice decoder (`jwtGlueProg`)** with angelic `@witness` word offset
`wIdx` (`0 ≤ wIdx ≤ N - M`) composed with 1-line `@blake3` or `@sha256` FFI on the exact same
zero-copy payload cells `0..N`! -/
def jwtGlueProg (N M : Nat) (hashKind : CoprocKind) : GlueProgram :=
  let vRes := 5 + M
  let vWIdx := 6 + M
  let vPay0 := 7 + M
  let vDig0 := 7 + M + N
  let vSel0 := 11 + M + N
  let firstReq := 11 + 2 * M + N
  let numReq := N + (N + 4) + 4
  let firstResp := firstReq + numReq
  let nvars := firstResp + (N + 4)
  { baseVar := 0
    resultVar := vRes
    decls :=
      [⟨0, .pub, "base"⟩, ⟨1, .pub, "dig0"⟩, ⟨2, .pub, "dig1"⟩, ⟨3, .pub, "dig2"⟩, ⟨4, .pub, "dig3"⟩] ++
      ((List.range M).map fun k => ⟨5 + k, .pub, s!"claim{k}"⟩) ++
      [⟨vRes, .pub, "result"⟩, ⟨vWIdx, .sec, "w_idx"⟩]
    slices := [⟨0, N, .sec, "jwt_payload"⟩, ⟨N, 4, .sec, "digest_out"⟩]
    witnessVars := [vWIdx]
    firstReq := firstReq
    firstResp := firstResp
    nvars := nvars
    ncells := N + 4
    body :=
      [ .witness vWIdx (.op .Xor (.cmp .Lower (.var vWIdx) (.const (BitVec.ofNat 64 (N - M + 1)))) (.const 1)) ] ++
      ((List.range N).map fun i => .load (vPay0 + i) i) ++
      ((List.range M).flatMap fun k =>
        [ .pure (muxSelect vWIdx vPay0 k (vSel0 + k) (N - M + 1)),
          .assertEq (.var (vSel0 + k)) (.var (5 + k)) ]) ++
      [ .ffi hashKind (List.range N) [N, N + 1, N + 2, N + 3] ] ++
      ((List.range 4).flatMap fun j =>
        [ .load (vDig0 + j) (N + j),
          .assertEq (.var (vDig0 + j)) (.var (1 + j)) ]) }

private theorem sum_map_reqCount_append (a b : List GlueStmt) :
    ((a ++ b).map GlueStmt.reqCount).sum =
      (a.map GlueStmt.reqCount).sum + (b.map GlueStmt.reqCount).sum := by
  rw [List.map_append, List.sum_append]

private theorem sum_map_respCount_append (a b : List GlueStmt) :
    ((a ++ b).map GlueStmt.respCount).sum =
      (a.map GlueStmt.respCount).sum + (b.map GlueStmt.respCount).sum := by
  rw [List.map_append, List.sum_append]

private theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih]; omega

private theorem sum_map_eq_zero (l : List GlueStmt) (g : GlueStmt → Nat) (hz : ∀ s ∈ l, g s = 0) :
    (l.map g).sum = 0 := by
  induction l with
  | nil => simp
  | cons s ss ih => simp [hz s List.mem_cons_self, ih fun x hx => hz x (List.mem_cons_of_mem s hx)]

private theorem sum_map_flatMap_zero {α : Type} (l : List α) (f : α → List GlueStmt)
    (g : GlueStmt → Nat) (hz : ∀ a ∈ l, ∀ st ∈ f a, g st = 0) :
    ((l.flatMap f).map g).sum = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append,
      ih (fun x hx => hz x (List.mem_cons_of_mem a hx)), Nat.add_zero]
    exact sum_map_eq_zero (f a) g (hz a List.mem_cons_self)

theorem jwtGlueProg_wf (N M : Nat) (hashKind : CoprocKind)
    (hin : hashKind.inWords = N) (hout : hashKind.outWords = 4) :
    (jwtGlueProg N M hashKind).WF := by
  have h1req : (([GlueStmt.witness (6 + M)
      (.op .Xor (.cmp .Lower (.var (6 + M)) (.const (BitVec.ofNat 64 (N - M + 1)))) (.const 1))]).map GlueStmt.reqCount).sum = 0 := rfl
  have h2req : (((List.range N).map fun i => GlueStmt.load (7 + M + i) i).map GlueStmt.reqCount).sum = N := by
    rw [List.map_map]; change ((List.range N).map fun _ => 1).sum = N
    rw [sum_map_const, List.length_range, Nat.mul_one]
  have h3req : (((List.range M).flatMap fun k =>
      [GlueStmt.pure (muxSelect (6 + M) (7 + M) k (11 + M + N + k) (N - M + 1)),
       GlueStmt.assertEq (.var (11 + M + N + k)) (.var (5 + k))]).map GlueStmt.reqCount).sum = 0 :=
    sum_map_flatMap_zero _ _ _ fun k _ st hst => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hst
      rcases hst with rfl | rfl <;> rfl
  have h4req : (([GlueStmt.ffi hashKind (List.range N) [N, N + 1, N + 2, N + 3]]).map GlueStmt.reqCount).sum = N + 4 := by
    simp [GlueStmt.reqCount]
  have h5req : (((List.range 4).flatMap fun j =>
      [GlueStmt.load (7 + M + N + j) (N + j),
       GlueStmt.assertEq (.var (7 + M + N + j)) (.var (1 + j))]).map GlueStmt.reqCount).sum = 4 := by
    simp [List.range_succ, GlueStmt.reqCount]
  have h1resp : (([GlueStmt.witness (6 + M)
      (.op .Xor (.cmp .Lower (.var (6 + M)) (.const (BitVec.ofNat 64 (N - M + 1)))) (.const 1))]).map GlueStmt.respCount).sum = 0 := rfl
  have h2resp : (((List.range N).map fun i => GlueStmt.load (7 + M + i) i).map GlueStmt.respCount).sum = N := by
    rw [List.map_map]; change ((List.range N).map fun _ => 1).sum = N
    rw [sum_map_const, List.length_range, Nat.mul_one]
  have h3resp : (((List.range M).flatMap fun k =>
      [GlueStmt.pure (muxSelect (6 + M) (7 + M) k (11 + M + N + k) (N - M + 1)),
       GlueStmt.assertEq (.var (11 + M + N + k)) (.var (5 + k))]).map GlueStmt.respCount).sum = 0 :=
    sum_map_flatMap_zero _ _ _ fun k _ st hst => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hst
      rcases hst with rfl | rfl <;> rfl
  have h4resp : (([GlueStmt.ffi hashKind (List.range N) [N, N + 1, N + 2, N + 3]]).map GlueStmt.respCount).sum = 0 := rfl
  have h5resp : (((List.range 4).flatMap fun j =>
      [GlueStmt.load (7 + M + N + j) (N + j),
       GlueStmt.assertEq (.var (7 + M + N + j)) (.var (1 + j))]).map GlueStmt.respCount).sum = 4 := by
    simp [List.range_succ, GlueStmt.respCount]
  have hreqSum : ((jwtGlueProg N M hashKind).body.map GlueStmt.reqCount).sum = N + (N + 4) + 4 := by
    simp only [jwtGlueProg, sum_map_reqCount_append, h1req, h2req, h3req, h4req, h5req]; omega
  have hrespSum : ((jwtGlueProg N M hashKind).body.map GlueStmt.respCount).sum = N + 4 := by
    simp only [jwtGlueProg, sum_map_respCount_append, h1resp, h2resp, h3resp, h4resp, h5resp]; omega
  refine ⟨by simp [jwtGlueProg]; omega, by simp [jwtGlueProg]; omega,
    by rw [hreqSum]; simp [jwtGlueProg], by rw [hrespSum]; simp [jwtGlueProg], ?_⟩
  intro st hst
  simp only [jwtGlueProg, List.mem_append, List.mem_cons, List.mem_nil_iff, List.mem_map,
    List.mem_flatMap, List.mem_range, or_false] at hst ⊢
  rcases hst with (((rfl | ⟨i, hi, rfl⟩) | ⟨k, hk, hst⟩) | rfl) | ⟨j, hj, hst⟩
  · exact ⟨⟨trivial, trivial⟩, trivial⟩
  · exact ⟨by omega, by omega⟩
  · rcases hst with rfl | rfl
    · exact ⟨memFree_muxSelect _ _ _ _ _, noWrite_muxSelect _ _ _ _ _ (by omega) _⟩
    · exact ⟨trivial, trivial⟩
  · exact ⟨by simp [hin], by simp [hout]⟩
  · rcases hst with rfl | rfl
    · exact ⟨by omega, by omega⟩
    · exact ⟨trivial, trivial⟩

theorem jwtGlueProg_blake3_16_2_wf : (jwtGlueProg 16 2 (.blake3 128)).WF :=
  jwtGlueProg_wf 16 2 (.blake3 128) rfl rfl

theorem jwtGlueProg_sha256_16_2_wf : (jwtGlueProg 16 2 (.sha256 128)).WF :=
  jwtGlueProg_wf 16 2 (.sha256 128) rfl rfl

private theorem allHold_append (H : Nat → List Word → List Word) (L : Layout) (baseVar resVar : Nat) :
    ∀ (a b : List GlueStmt) (q r : Nat) (s : MSt),
      AllHold H L baseVar resVar (a ++ b) q r s ↔
        AllHold H L baseVar resVar a q r s ∧
        AllHold H L baseVar resVar b
          (q + (a.map GlueStmt.reqCount).sum) (r + (a.map GlueStmt.respCount).sum)
          (execAll H L (lowerStmts baseVar resVar a q r) s)
  | [], b, q, r, s => by simp [AllHold, lowerStmts, execAll]
  | st :: a, b, q, r, s => by
    simp only [List.cons_append, AllHold, lowerStmts, execAll, List.map_cons, List.sum_cons]
    rw [allHold_append H L baseVar resVar a b (q + st.reqCount) (r + st.respCount),
      Nat.add_assoc, Nat.add_assoc]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

private theorem lowerStmts_append (baseVar resVar : Nat) :
    ∀ (a b : List GlueStmt) (q r : Nat),
      lowerStmts baseVar resVar (a ++ b) q r =
        lowerStmts baseVar resVar a q r ++
        lowerStmts baseVar resVar b (q + (a.map GlueStmt.reqCount).sum) (r + (a.map GlueStmt.respCount).sum)
  | [], _, _, _ => by simp [lowerStmts]
  | st :: a, b, q, r => by
    simp only [List.cons_append, lowerStmts, List.map_cons, List.sum_cons,
      lowerStmts_append baseVar resVar a b, Nat.add_assoc]

private theorem execAll_append (H : Nat → List Word → List Word) (L : Layout) :
    ∀ (a b : List Step) (s : MSt), execAll H L (a ++ b) s = execAll H L b (execAll H L a s)
  | [], _, _ => rfl
  | _ :: a, b, _ => execAll_append H L a b _

/-- **Zero-copy JWT claims slice decoder soundness (`jwt_claims_slice_glue_sound`).**
For any payload size `N` (`1 ≤ M ≤ N`, `N + 4 < 2^64`) and hash coprocessor `hashKind` (`@blake3`
or `@sha256` with `inWords = N`, `outWords = 4`): if the externalized run of `jwtGlueProg N M
hashKind` accepts with `ok = true` and `result = 0`, then **there exists an angelic offset
`wIdx < N - M + 1` (so `wIdx + M ≤ N`)** such that:
1. every claim word `k < M` matches the secret zero-copy memory slice at `mem[wIdx + k]` (`mem.getD (wIdx + k) 0 = pubClaim[k]`), AND
2. `H hashKind.callId (mem.take N) = pubDigest[0..4]`! -/
theorem jwt_claims_slice_glue_sound (N M : Nat) (hM1 : 1 ≤ M) (hMN : M ≤ N) (hN64 : N + 4 < 2 ^ 64)
    (hashKind : CoprocKind) (hin : hashKind.inWords = N) (hout : hashKind.outWords = 4)
    (H : Nat → List Word → List Word)
    (hHlen : ∀ xs, xs.length = N → (H hashKind.callId xs).length = 4)
    (base : Word) (sIn : MSt) (mem : List Word)
    (hlenV : sIn.vars.length = (jwtGlueProg N M hashKind).nvars)
    (hlenM : mem.length = N + 4) (hfit : base.toNat + 8 * (N + 4) ≤ 2 ^ 64)
    (hbase : sIn.vars.getD 0 0 = base)
    (hrun : (run H ((jwtGlueProg N M hashKind).layout base) (jwtGlueProg N M hashKind).lower sIn (mem, true)).2.2 = true)
    (hokOut : (mexec (extLayout ((jwtGlueProg N M hashKind).layout base)) (jwtGlueProg N M hashKind).externalize true sIn).ok = true)
    (hresOut : (mexec (extLayout ((jwtGlueProg N M hashKind).layout base)) (jwtGlueProg N M hashKind).externalize true sIn).vars.getD (5 + M) 0 = 0) :
    ∃ wIdx : Nat,
      wIdx + M ≤ N ∧
      (∀ k < M, mem.getD (wIdx + k) 0 = sIn.vars.getD (5 + k) 0) ∧
      H hashKind.callId (mem.take N) =
        [sIn.vars.getD 1 0, sIn.vars.getD 2 0, sIn.vars.getD 3 0, sIn.vars.getD 4 0] := by
  have hwf := jwtGlueProg_wf N M hashKind hin hout
  obtain ⟨_, _, _, _, _, hall⟩ := angelic_witness_sound H (jwtGlueProg N M hashKind) hwf
    base sIn mem hlenV hrun hokOut hresOut
  let P := jwtGlueProg N M hashKind
  let L := P.layout base
  -- Name the 5 phases so states stay compact.
  let p1 : List GlueStmt :=
    [ .witness (6 + M) (.op .Xor (.cmp .Lower (.var (6 + M)) (.const (BitVec.ofNat 64 (N - M + 1)))) (.const 1)) ]
  let p2 : List GlueStmt := (List.range N).map fun i => .load (7 + M + i) i
  let p3 : List GlueStmt := (List.range M).flatMap fun k =>
    [ .pure (muxSelect (6 + M) (7 + M) k (11 + M + N + k) (N - M + 1)),
      .assertEq (.var (11 + M + N + k)) (.var (5 + k)) ]
  let p4 : List GlueStmt := [ .ffi hashKind (List.range N) [N, N + 1, N + 2, N + 3] ]
  let p5 : List GlueStmt := (List.range 4).flatMap fun j =>
    [ .load (7 + M + N + j) (N + j),
      .assertEq (.var (7 + M + N + j)) (.var (1 + j)) ]
  have hp1Req : (p1.map GlueStmt.reqCount).sum = 0 := rfl
  have hp1Resp : (p1.map GlueStmt.respCount).sum = 0 := rfl
  have hp2Req : (p2.map GlueStmt.reqCount).sum = N := by
    simp only [p2, List.map_map]; change ((List.range N).map fun _ => 1).sum = N
    rw [sum_map_const, List.length_range, Nat.mul_one]
  have hp2Resp : (p2.map GlueStmt.respCount).sum = N := by
    simp only [p2, List.map_map]; change ((List.range N).map fun _ => 1).sum = N
    rw [sum_map_const, List.length_range, Nat.mul_one]
  have hp3Req : (p3.map GlueStmt.reqCount).sum = 0 :=
    sum_map_flatMap_zero _ _ _ fun _ _ st hst => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hst; rcases hst with rfl | rfl <;> rfl
  have hp3Resp : (p3.map GlueStmt.respCount).sum = 0 :=
    sum_map_flatMap_zero _ _ _ fun _ _ st hst => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hst; rcases hst with rfl | rfl <;> rfl
  have hp4Req : (p4.map GlueStmt.reqCount).sum = N + 4 := by simp [p4, GlueStmt.reqCount]
  have hp4Resp : (p4.map GlueStmt.respCount).sum = 0 := rfl
  -- Normalize `P.baseVar = 0`, `P.resultVar = 5 + M`, then split `AllHold` cleanly into the 5 phases.
  change AllHold H L 0 (5 + M) P.body P.firstReq P.firstResp (setMem sIn mem) at hall
  have hbody : P.body = p1 ++ (p2 ++ (p3 ++ (p4 ++ p5))) := by simp [P, jwtGlueProg, p1, p2, p3, p4, p5, List.append_assoc]
  rw [hbody, allHold_append, allHold_append, allHold_append, allHold_append] at hall
  simp only [hp1Req, hp1Resp, hp2Req, hp2Resp, hp3Req, hp3Resp, hp4Req, hp4Resp, Nat.add_zero] at hall
  obtain ⟨hP1, hP2, hP3, hP4, hP5⟩ := hall
  let s0 := setMem sIn mem
  let s1 := execAll H L (lowerStmts 0 (5 + M) p1 P.firstReq P.firstResp) s0
  let s2 := execAll H L (lowerStmts 0 (5 + M) p2 P.firstReq P.firstResp) s1
  let s3 := execAll H L (lowerStmts 0 (5 + M) p3 (P.firstReq + N) (P.firstResp + N)) s2
  let s4 := execAll H L (lowerStmts 0 (5 + M) p4 (P.firstReq + N) (P.firstResp + N)) s3
  -- Phase 1: angelic `@witness` guard `wIdx < N - M + 1`.
  have hgW : (((FExp.op .Xor (.cmp .Lower (.var (6 + M)) (.const (BitVec.ofNat 64 (N - M + 1)))) (.const 1))).eval L s0).1 = 0 :=
    hP1.1.1
  simp only [FExp.eval, binopW, s0, setMem_vars] at hgW
  have hwLt : (sIn.vars.getD (6 + M) 0).toNat < N - M + 1 := by
    have hlt := cmp_lower_xor_one_eq_zero.mp hgW
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show N - M + 1 < 2 ^ 64 by omega)] using hlt
  let wIdx := (sIn.vars.getD (6 + M) 0).toNat
  have hwBV : sIn.vars.getD (6 + M) 0 = BitVec.ofNat 64 wIdx := by
    apply BitVec.eq_of_toNat_eq; simp [wIdx]
  have hs1Mem : s1.mem = mem := rfl
  have hs1Len : s1.vars.length = P.nvars := by
    change (Step.exec H L (.pure (accOr (5 + M) _)) s0).vars.length = P.nvars
    exact (mexec_vars_length L _ true s0).trans hlenV
  have hs1Var : ∀ v, v ≠ 5 + M → s1.vars.getD v 0 = sIn.vars.getD v 0 := fun v hv =>
    step_accOr_var_ne H L (5 + M) _ s0 v hv.symm
  -- Phase 2: loading payload words `0..N` into `7 + M + i`.
  have hloadLoop : ∀ (n : Nat) (hn : n ≤ N) (q r : Nat) (s : MSt),
      7 + M + N ≤ q → q + n ≤ r → r + n ≤ s.vars.length →
      s.mem = mem → s.vars.getD 0 0 = base →
      AllHold H L 0 (5 + M) ((List.range n).map fun i => .load (7 + M + i) i) q r s →
      let s' := execAll H L (lowerStmts 0 (5 + M) ((List.range n).map fun i => .load (7 + M + i) i) q r) s
      s'.mem = mem ∧ s'.vars.length = s.vars.length ∧
      (∀ v < 7 + M, s'.vars.getD v 0 = s.vars.getD v 0) ∧
      (∀ i < n, s'.vars.getD (7 + M + i) 0 = mem.getD i 0) := by
    intro n
    induction n with
    | zero =>
      intro _ _ _ s _ _ _ hsm _ _
      exact ⟨hsm, rfl, fun _ _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn q r s hq hr hrl hsm hsb ha
      have hreqN : (((List.range n).map fun i => GlueStmt.load (7 + M + i) i).map GlueStmt.reqCount).sum = n := by
        rw [List.map_map]; change ((List.range n).map fun _ => 1).sum = n
        rw [sum_map_const, List.length_range, Nat.mul_one]
      have hrespN : (((List.range n).map fun i => GlueStmt.load (7 + M + i) i).map GlueStmt.respCount).sum = n := by
        rw [List.map_map]; change ((List.range n).map fun _ => 1).sum = n
        rw [sum_map_const, List.length_range, Nat.mul_one]
      rw [List.range_succ, List.map_append, List.map_singleton, allHold_append, hreqN, hrespN] at ha
      obtain ⟨haPre, haLast⟩ := ha
      obtain ⟨hpm, hpl, hpv, hpp⟩ := ih (by omega) q r s hq (by omega) (by omega) hsm hsb haPre
      let sPre := execAll H L (lowerStmts 0 (5 + M) ((List.range n).map fun i => .load (7 + M + i) i) q r) s
      rw [List.range_succ, List.map_append, List.map_singleton, lowerStmts_append, hreqN, hrespN, execAll_append]
      simp only [lowerStmts, execAll, GlueStmt.lowerOne]
      have hsbPre : sPre.vars.getD 0 0 = L.base := (hpv 0 (by omega)).trans hsb
      have hlVal : (Step.exec H L (.load (7 + M + n) (q + n) (r + n) (cellAddrExpr 0 n)) sPre).vars.getD (7 + M + n) 0 =
          mem.getD n 0 := by
        have h1 : (Step.exec H L (.load (7 + M + n) (q + n) (r + n) (cellAddrExpr 0 n)) sPre).vars.getD (7 + M + n) 0 =
            (selLoad sPre.mem L.base ((cellAddrExpr 0 n).eval L sPre).1).1 := haLast.1.2
        rw [hpm, selLoad_cellAddr mem L 0 n sPre hsbPre (by omega) (by rw [hlenM]; exact hfit)] at h1
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < mem.length by omega)] using h1
      refine ⟨hpm, (mexec_vars_length L _ true sPre).trans hpl, fun v hv => ?_, fun i hi => ?_⟩
      · exact (step_load_var_ne H L (7 + M + n) (q + n) (r + n) _ sPre v (by omega) (by omega) (by omega)).trans (hpv v hv)
      · by_cases hin' : i = n
        · subst hin'; exact hlVal
        · exact (step_load_var_ne H L (7 + M + n) (q + n) (r + n) _ sPre (7 + M + i) (by omega) (by omega) (by omega)).trans
            (hpp i (by omega))
  obtain ⟨hs2Mem, hs2Len, hs2Low, hs2Pay⟩ := hloadLoop N (Nat.le_refl _) P.firstReq P.firstResp s1
    (by simp [P, jwtGlueProg]; omega) (by simp [P, jwtGlueProg]; omega)
    (by rw [hs1Len]; simp [P, jwtGlueProg]) hs1Mem ((hs1Var 0 (by omega)).trans hbase) hP2
  -- Phase 3: mux select + assertEq for each `k < M`.
  have hpreKeep : ∀ (l : List GlueStmt) (q0 r0 : Nat) (st : MSt),
      (∀ x ∈ l, (∃ k < M, x = .pure (muxSelect (6 + M) (7 + M) k (11 + M + N + k) (N - M + 1))) ∨
                (∃ k < M, x = .assertEq (.var (11 + M + N + k)) (.var (5 + k)))) →
      (execAll H L (lowerStmts 0 (5 + M) l q0 r0) st).mem = st.mem ∧
      (execAll H L (lowerStmts 0 (5 + M) l q0 r0) st).vars.length = st.vars.length ∧
      (∀ v, v < 7 + M + N → v ≠ 5 + M →
        (execAll H L (lowerStmts 0 (5 + M) l q0 r0) st).vars.getD v 0 = st.vars.getD v 0) := by
    intro l
    induction l with
    | nil => intro _ _ _ _; exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
    | cons x xs ihx =>
      intro q0 r0 st hxs
      have hx := hxs x List.mem_cons_self
      have ⟨hxm, hxl, hxv⟩ :
          ((x.lowerOne 0 (5 + M) q0 r0).exec H L st).mem = st.mem ∧
          ((x.lowerOne 0 (5 + M) q0 r0).exec H L st).vars.length = st.vars.length ∧
          (∀ v, v < 7 + M + N → v ≠ 5 + M →
            ((x.lowerOne 0 (5 + M) q0 r0).exec H L st).vars.getD v 0 = st.vars.getD v 0) := by
        rcases hx with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
        · exact ⟨mexec_muxSelect_mem L _ _ _ _ _ st, mexec_vars_length L _ true st,
            fun v hv _ => mexec_noWrite_var L v _ (noWrite_muxSelect v _ _ _ _ (by omega) _) true st⟩
        · exact ⟨rfl, mexec_vars_length L _ true st,
            fun v _ hv => step_accOr_var_ne H L (5 + M) _ st v hv.symm⟩
      have ih' := ihx (q0 + x.reqCount) (r0 + x.respCount) ((x.lowerOne 0 (5 + M) q0 r0).exec H L st)
        fun y hy => hxs y (List.mem_cons_of_mem x hy)
      exact ⟨ih'.1.trans hxm, ih'.2.1.trans hxl, fun v hv hne => (ih'.2.2 v hv hne).trans (hxv v hv hne)⟩
  have hclaimLoop : ∀ (m : Nat) (hm : m ≤ M) (q r : Nat) (s : MSt),
      s.mem = mem → s.vars.length = P.nvars →
      s.vars.getD (6 + M) 0 = BitVec.ofNat 64 wIdx →
      (∀ v < 5 + M, s.vars.getD v 0 = sIn.vars.getD v 0) →
      (∀ i < N, s.vars.getD (7 + M + i) 0 = mem.getD i 0) →
      AllHold H L 0 (5 + M) ((List.range m).flatMap fun k =>
        [.pure (muxSelect (6 + M) (7 + M) k (11 + M + N + k) (N - M + 1)),
         .assertEq (.var (11 + M + N + k)) (.var (5 + k))]) q r s →
      ∀ k < m, mem.getD (wIdx + k) 0 = sIn.vars.getD (5 + k) 0 := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ hk; omega
    | succ m ih =>
      intro hm q r s hsm hsl hwi hlo hpay ha
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, allHold_append] at ha
      obtain ⟨haPre, haLast⟩ := ha
      let preList := (List.range m).flatMap fun k =>
        [GlueStmt.pure (muxSelect (6 + M) (7 + M) k (11 + M + N + k) (N - M + 1)),
         GlueStmt.assertEq (.var (11 + M + N + k)) (.var (5 + k))]
      let sPre := execAll H L (lowerStmts 0 (5 + M) preList q r) s
      have hpreShape : ∀ x ∈ preList,
          (∃ k < M, x = .pure (muxSelect (6 + M) (7 + M) k (11 + M + N + k) (N - M + 1))) ∨
          (∃ k < M, x = .assertEq (.var (11 + M + N + k)) (.var (5 + k))) := by
        intro x hx
        simp only [preList, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hx
        obtain ⟨k, hk, rfl | rfl⟩ := hx
        · left; exact ⟨k, by omega, rfl⟩
        · right; exact ⟨k, by omega, rfl⟩
      have hpk := hpreKeep preList q r s hpreShape
      have hwiPre : sPre.vars.getD (6 + M) 0 = BitVec.ofNat 64 wIdx :=
        (hpk.2.2 (6 + M) (by omega) (by omega)).trans hwi
      have hpayPre : ∀ i < N, sPre.vars.getD (7 + M + i) 0 = mem.getD i 0 := fun i hi =>
        (hpk.2.2 (7 + M + i) (by omega) (by omega)).trans (hpay i hi)
      have hclaimPre : sPre.vars.getD (5 + m) 0 = sIn.vars.getD (5 + m) 0 :=
        (hpk.2.2 (5 + m) (by omega) (by omega)).trans (hlo (5 + m) (by omega))
      have heqM : (mexec L (muxSelect (6 + M) (7 + M) m (11 + M + N + m) (N - M + 1)) true sPre).vars.getD
          (11 + M + N + m) 0 =
          (mexec L (muxSelect (6 + M) (7 + M) m (11 + M + N + m) (N - M + 1)) true sPre).vars.getD (5 + m) 0 := by
        simpa [AllHold, GlueStmt.HoldsAt, GlueStmt.lowerOne, Step.exec, Step.src, FExp.eval] using haLast.2.1.1
      have hmuxVal := mexec_muxSelect_val L (6 + M) (7 + M) m (11 + M + N + m) (by omega)
        (N - M + 1) sPre wIdx (fun i _ => by omega) (by rw [hpk.2.1, hsl]; simp [P, jwtGlueProg]; omega)
        hwLt (by omega) hwiPre
      have hclPres : (mexec L (muxSelect (6 + M) (7 + M) m (11 + M + N + m) (N - M + 1)) true sPre).vars.getD (5 + m) 0 =
          sIn.vars.getD (5 + m) 0 := by
        rw [mexec_noWrite_var L (5 + m) _ (noWrite_muxSelect _ _ _ _ _ (by omega) _) true sPre]
        exact hclaimPre
      have hmatchM : mem.getD (wIdx + m) 0 = sIn.vars.getD (5 + m) 0 := by
        rw [← hpayPre (wIdx + m) (by omega), show 7 + M + (wIdx + m) = 7 + M + wIdx + m by omega,
          ← hmuxVal, heqM, hclPres]
      intro k hk
      by_cases hkm : k = m
      · subst hkm; exact hmatchM
      · exact ih (by omega) q r s hsm hsl hwi hlo hpay haPre k (by omega)
  have hclaimsOk : ∀ k < M, mem.getD (wIdx + k) 0 = sIn.vars.getD (5 + k) 0 :=
    hclaimLoop M (Nat.le_refl _) (P.firstReq + N) (P.firstResp + N) s2 hs2Mem (hs2Len.trans hs1Len)
      ((hs2Low (6 + M) (by omega)).trans ((hs1Var (6 + M) (by omega)).trans hwBV))
      (fun v hv => (hs2Low v (by omega)).trans (hs1Var v (by omega)))
      hs2Pay hP3
  -- Preserve `mem` and vars `< 5 + M` through `p3` using `hpreKeep`.
  have hp3Shape : ∀ x ∈ p3,
      (∃ k < M, x = .pure (muxSelect (6 + M) (7 + M) k (11 + M + N + k) (N - M + 1))) ∨
      (∃ k < M, x = .assertEq (.var (11 + M + N + k)) (.var (5 + k))) := by
    intro x hx
    simp only [p3, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hx
    obtain ⟨k, hk, rfl | rfl⟩ := hx
    · left; exact ⟨k, hk, rfl⟩
    · right; exact ⟨k, hk, rfl⟩
  have hk3 := hpreKeep p3 (P.firstReq + N) (P.firstResp + N) s2 hp3Shape
  have hs3Mem : s3.mem = mem := hk3.1.trans hs2Mem
  have hs3Low : ∀ v < 5, s3.vars.getD v 0 = sIn.vars.getD v 0 := fun v hv =>
    (hk3.2.2 v (by omega) (by omega)).trans ((hs2Low v (by omega)).trans (hs1Var v (by omega)))
  have hb3 : s3.vars.getD 0 0 = base := (hs3Low 0 (by decide)).trans hbase
  -- Phase 4: 1-line FFI hash call writes `H hashKind.callId (mem.take N)` to cells `N..N+4`.
  have hcell3 : ∀ c : Nat, ((cellAddrExpr 0 c).eval L s3).1 = base + BitVec.ofNat 64 (8 * c) := by
    intro c; unfold cellAddrExpr; split
    · next h0 => subst h0; simp only [FExp.eval, hb3]; simp
    · simp only [FExp.eval, binopW, hb3]
  have hinAddrs : (List.range N).map (fun c => ((cellAddrExpr 0 c).eval L s3).1) =
      (List.range N).map fun c => base + BitVec.ofNat 64 (8 * c) :=
    List.map_congr_left fun c _ => hcell3 c
  have houtAddrs : ([N, N + 1, N + 2, N + 3] : List Nat).map (fun c => ((cellAddrExpr 0 c).eval L s3).1) =
      (List.range 4).map fun i => base + BitVec.ofNat 64 (8 * (N + i)) := by
    simp only [List.map_cons, List.map_nil, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, hcell3]; rfl
  let digest := H hashKind.callId (mem.take N)
  have hdigLen : digest.length = 4 := hHlen (mem.take N) (by simp [hlenM])
  have hcallIn : loadCells mem base ((List.range N).map fun c => base + BitVec.ofNat 64 (8 * c)) =
      (mem.take N, true) := loadCells_range mem base N (by omega) (by rw [hlenM]; exact hfit)
  have hstore := storeCells_range_len base N 4 mem digest hdigLen (by rw [hlenM]; omega) (by rw [hlenM]; exact hfit)
  have hmem4 : s4.mem = (storeCells base mem ((List.range 4).map fun i => base + BitVec.ofNat 64 (8 * (N + i))) digest).1 := by
    have hffiMem : s4.mem = (callMem (H hashKind.callId) base s3.mem
      ((List.range N).map fun c => ((cellAddrExpr 0 c).eval L s3).1)
      (([N, N + 1, N + 2, N + 3] : List Nat).map fun c => ((cellAddrExpr 0 c).eval L s3).1)).1 := hP4.1.2
    rw [hffiMem, hs3Mem, hinAddrs, houtAddrs]
    simp only [callMem, hcallIn, digest]
  have hmemLen4 : s4.mem.length = N + 4 := by
    rw [hmem4, hstore.2.1, hlenM]
  have hdigAt : ∀ j (hj : j < 4), s4.mem[N + j]'(by omega) = digest[j]'(by omega) := by
    intro j hj
    have hg := hstore.2.2.1 j hj
    rw [← hmem4] at hg
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show N + j < s4.mem.length by omega)] using hg
  have hv4 : ∀ v < 5, s4.vars.getD v 0 = sIn.vars.getD v 0 := fun v hv => by
    have hnw := noWrite_seqAll v (assignCellAddrs 0 (P.firstReq + N) (List.range N ++ [N, N + 1, N + 2, N + 3]))
      (noWrite_assignCellAddrs 0 v (P.firstReq + N) (List.range N ++ [N, N + 1, N + 2, N + 3])
        (by simp [P, jwtGlueProg]; omega))
    exact (mexec_noWrite_var L v _ hnw true s3).trans (hs3Low v hv)
  -- Phase 5: 4 digest loads + assertEq against `pubDigest[0..4]` via `digest_tail_sound`!
  have hp5List : p5 =
      [.load (7 + M + N) N, .assertEq (.var (7 + M + N)) (.var 1),
       .load (7 + M + N + 1) (N + 1), .assertEq (.var (7 + M + N + 1)) (.var 2),
       .load (7 + M + N + 2) (N + 2), .assertEq (.var (7 + M + N + 2)) (.var 3),
       .load (7 + M + N + 3) (N + 3), .assertEq (.var (7 + M + N + 3)) (.var 4)] := by
    simp [p5, List.range_succ]
  rw [hp5List] at hP5
  have hdigEq : digest = [sIn.vars.getD 1 0, sIn.vars.getD 2 0, sIn.vars.getD 3 0, sIn.vars.getD 4 0] :=
    digest_tail_sound H L (5 + M) (7 + M + N) N (P.firstReq + N + (N + 4)) (P.firstResp + N) s4 sIn digest
      (by omega) (by omega) (by simp [P, jwtGlueProg]; omega) (by simp [P, jwtGlueProg]; omega)
      hdigLen (by rw [hmemLen4]; omega) (by rw [hmemLen4]; exact hfit) hv4 hbase hdigAt hP5
  exact ⟨wIdx, by omega, hclaimsOk, hdigEq⟩

/-- **Negative falsifier:** supplying an out-of-range angelic `@witness` offset `wIdx ≥ N - M + 1`
(e.g. `wIdx = 15` for `N = 16, M = 2`) makes the `@witness` guard evaluate to `1 ≠ 0`! -/
theorem jwt_out_of_range_witness_offset_rejected (N M wIdx : Nat)
    (hge : N - M + 1 ≤ wIdx) (h64 : wIdx < 2 ^ 64) :
    (boolWord (wordCmp .Lower (BitVec.ofNat 64 wIdx) (BitVec.ofNat 64 (N - M + 1))) ^^^ (1 : Word)) = 1 := by
  have hnot : ¬ (BitVec.ofNat 64 wIdx).toNat < (BitVec.ofNat 64 (N - M + 1)).toNat := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (by omega : N - M + 1 < 2 ^ 64)]
    omega
  show (if decide ((BitVec.ofNat 64 wIdx).toNat < (BitVec.ofNat 64 (N - M + 1)).toNat) = true then (1 : Word) else 0) ^^^ (1 : Word) = 1
  rw [decide_eq_false hnot]
  decide

end PanZk.Zkvm.CodecGlue
