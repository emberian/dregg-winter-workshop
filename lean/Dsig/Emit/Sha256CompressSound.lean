import Dsig.Emit.Sha256CompressRows

/-!
# Soundness of the `sha256_compress` descriptor

`sha256Compress_sound`: if an assignment satisfies `sha256CompressDescriptor` and its public
columns hold the words of `hin` and `hout` on the feed-forward row `64`, then there is a message
block `m` with `sha256Compress hin m = hout`, for the FIPS 180-4 §6.2.2 compression function
`Dsig.Emit.RealCrypto.sha256Compress`.

The block is read off the witness: `m[i]` is the word of the `w` bit columns on row `i < 16`.
`sched_rec` shows the `w` words of rows `16 .. 63` follow the message schedule, `round_step` shows
the working variables of row `t + 1` are `roundStep` of those of row `t`, and the feed-forward
gates give `hout = hin + (working variables of row 64)`.
-/

namespace Dsig.Emit.RealCrypto.Sound

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.Emit.RealCrypto Dsig.Emit.RealCrypto.Words

set_option autoImplicit false

section
variable {pub wit : TableAssignment}

/-- A field-valued column of row `r` as a word. -/
def fieldWord (pub wit : TableAssignment) (r : Nat) (c : String) : UInt32 :=
  UInt32.ofNat (env pub wit r c).toNat

theorem fieldWord_eq {r : Nat} {c : String} {x : UInt32}
    (h : env pub wit r c = (((x.toNat : Nat)) : Int)) : fieldWord pub wit r c = x := by
  simp only [fieldWord, h, Int.toNat_natCast, UInt32.ofNat_toNat]

theorem word_eq_of_wz {x y : UInt32} (h : (((x.toNat : Nat)) : Int) = ((y.toNat : Nat) : Int)) :
    x = y :=
  UInt32.toNat_inj.mp (Int.ofNat_inj.mp h)

/-- The schedule word of row `t`. -/
def ws (pub wit : TableAssignment) (t : Nat) : UInt32 := wordAt pub wit t "w"

/-- The working variables entering row `t`. -/
def st (pub wit : TableAssignment) (t : Nat) : Vector UInt32 8 :=
  #v[wordAt pub wit t "a", wordAt pub wit t "b", wordAt pub wit t "c", fieldWord pub wit t "d",
    wordAt pub wit t "e", wordAt pub wit t "f", wordAt pub wit t "g", fieldWord pub wit t "h"]

/-! ## The public columns -/

theorem colOf_hin (i : Nat) (hi : i < 8) : colOf s!"hin{i}" = some (.pubCol s!"hin{i}") := by
  have h := List.all_eq_true.mp pub_lookup i (List.mem_range.mpr hi)
  exact eq_of_beq (Bool.and_eq_true_iff.mp h).1

theorem colOf_hout (i : Nat) (hi : i < 8) : colOf s!"hout{i}" = some (.pubCol s!"hout{i}") := by
  have h := List.all_eq_true.mp pub_lookup i (List.mem_range.mpr hi)
  exact eq_of_beq (Bool.and_eq_true_iff.mp h).2

theorem u32_lt_p61 (x : UInt32) : x.toNat < p61 := by
  have := toNat_lt x; unfold p61; omega

theorem env_hin {hin : Vector UInt32 8}
    (hpub : ∀ (i : Nat) (hi : i < 8), pub "round" s!"hin{i}" 64 = Fp61.ofNat (hin[i]).toNat)
    (i : Nat) (hi : i < 8) : env pub wit 64 s!"hin{i}" = (((hin[i]).toNat : Nat) : Int) :=
  rowZ_of_ofNat (by rw [evalCol_pub pub wit 64 (colOf_hin i hi), hpub i hi]) (u32_lt_p61 _)

theorem env_hout {hout : Vector UInt32 8}
    (hpub : ∀ (i : Nat) (hi : i < 8), pub "round" s!"hout{i}" 64 = Fp61.ofNat (hout[i]).toNat)
    (i : Nat) (hi : i < 8) : env pub wit 64 s!"hout{i}" = (((hout[i]).toNat : Nat) : Int) :=
  rowZ_of_ofNat (by rw [evalCol_pub pub wit 64 (colOf_hout i hi), hpub i hi]) (u32_lt_p61 _)

/-! ## Row 0 and the chain -/

variable {hin : Vector UInt32 8}

theorem st_zero (hsat : Sat desc pub wit)
    (hpub : ∀ (i : Nat) (hi : i < 8), pub "round" s!"hin{i}" 64 = Fp61.ofNat (hin[i]).toNat) :
    st pub wit 0 = hin := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := state_seed hsat
  have e0 : env pub wit 64 "hin0" = _ := env_hin (wit := wit) hpub 0 (by decide)
  have e1 : env pub wit 64 "hin1" = _ := env_hin (wit := wit) hpub 1 (by decide)
  have e2 : env pub wit 64 "hin2" = _ := env_hin (wit := wit) hpub 2 (by decide)
  have e3 : env pub wit 64 "hin3" = _ := env_hin (wit := wit) hpub 3 (by decide)
  have e4 : env pub wit 64 "hin4" = _ := env_hin (wit := wit) hpub 4 (by decide)
  have e5 : env pub wit 64 "hin5" = _ := env_hin (wit := wit) hpub 5 (by decide)
  have e6 : env pub wit 64 "hin6" = _ := env_hin (wit := wit) hpub 6 (by decide)
  have e7 : env pub wit 64 "hin7" = _ := env_hin (wit := wit) hpub 7 (by decide)
  apply Vector.ext
  intro i hi
  match i, hi with
  | 0, _ => exact word_eq_of_wz (h0.trans e0)
  | 1, _ => exact word_eq_of_wz (h1.trans e1)
  | 2, _ => exact word_eq_of_wz (h2.trans e2)
  | 3, _ => exact fieldWord_eq (h3.trans e3)
  | 4, _ => exact word_eq_of_wz (h4.trans e4)
  | 5, _ => exact word_eq_of_wz (h5.trans e5)
  | 6, _ => exact word_eq_of_wz (h6.trans e6)
  | 7, _ => exact fieldWord_eq (h7.trans e7)
  | n + 8, h => exact absurd h (by omega)

/-- The field-valued working variables are words on every live row. -/
theorem dh_word (hsat : Sat desc pub wit)
    (hpub : ∀ (i : Nat) (hi : i < 8), pub "round" s!"hin{i}" 64 = Fp61.ofNat (hin[i]).toNat) :
    ∀ t : Nat, t ≤ 64 →
      env pub wit t "d" = (((fieldWord pub wit t "d").toNat : Nat) : Int) ∧
      env pub wit t "h" = (((fieldWord pub wit t "h").toNat : Nat) : Int)
  | 0, _ => by
    obtain ⟨_, _, _, h3, _, _, _, h7⟩ := state_seed hsat
    have e3 : env pub wit 64 "hin3" = _ := env_hin (wit := wit) hpub 3 (by decide)
    have e7 : env pub wit 64 "hin7" = _ := env_hin (wit := wit) hpub 7 (by decide)
    rw [fieldWord_eq (h3.trans e3), fieldWord_eq (h7.trans e7)]
    exact ⟨h3.trans e3, h7.trans e7⟩
  | t + 1, ht => by
    obtain ⟨_, _, _, h3, _, _, _, h7⟩ := state_chain hsat t (by omega)
    rw [fieldWord_eq h3, fieldWord_eq h7]
    exact ⟨h3, h7⟩

/-! ## One round -/

theorem roundStep_mk (a b c d e f g h k w : UInt32) :
    roundStep #v[a, b, c, d, e, f, g, h] k w =
      #v[(h + bigSigma1 e + chF e f g + k + w) + (bigSigma0 a + majF a b c), a, b, c,
        d + (h + bigSigma1 e + chF e f g + k + w), e, f, g] := rfl

/-- **A round row computes `roundStep`.** -/
theorem round_step (hsat : Sat desc pub wit)
    (hpub : ∀ (i : Nat) (hi : i < 8), pub "round" s!"hin{i}" 64 = Fp61.ofNat (hin[i]).toNat)
    (t : Nat) (ht : t < 64) :
    roundStep (st pub wit t) (UInt32.ofNat (shaK.getD t 0)) (ws pub wit t) = st pub wit (t + 1) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := state_chain hsat t ht
  obtain ⟨hd, hh⟩ := dh_word hsat hpub t (by omega)
  have hdlt : env pub wit t "d" < 4294967296 := by rw [hd]; exact u32z_lt _
  have hhlt : env pub wit t "h" < 4294967296 := by rw [hh]; exact u32z_lt _
  have helt : env pub wit t "enew" < 4294967296 := by rw [← c5]; exact wz_lt _ _
  have halt : env pub wit t "anew" < 4294967296 := by rw [← c1]; exact wz_lt _ _
  obtain ⟨ce, ca, ce0, ce1, ca0, ca1, hE, hA⟩ := round_row hsat t ht hdlt hhlt helt halt
  rw [hd, hh, ← c5] at hE
  rw [hd, ← c5, ← c1] at hA
  simp only [wz] at hE hA
  have hk := shaK_lt t ht
  have l1 := toNat_lt (fieldWord pub wit t "d")
  have l2 := toNat_lt (fieldWord pub wit t "h")
  have l3 := toNat_lt (bigSigma1 (wordAt pub wit t "e"))
  have l4 := toNat_lt (chF (wordAt pub wit t "e") (wordAt pub wit t "f") (wordAt pub wit t "g"))
  have l5 := toNat_lt (wordAt pub wit t "w")
  have l6 := toNat_lt (wordAt pub wit (t + 1) "e")
  have l7 := toNat_lt (bigSigma0 (wordAt pub wit t "a"))
  have l8 := toNat_lt (majF (wordAt pub wit t "a") (wordAt pub wit t "b") (wordAt pub wit t "c"))
  have l9 := toNat_lt (wordAt pub wit (t + 1) "a")
  have hEw : wordAt pub wit (t + 1) "e" = fieldWord pub wit t "d" +
      (fieldWord pub wit t "h" + bigSigma1 (wordAt pub wit t "e") +
        chF (wordAt pub wit t "e") (wordAt pub wit t "f") (wordAt pub wit t "g") +
        UInt32.ofNat (shaK.getD t 0) + ws pub wit t) := by
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat', ws]
    omega
  have hAw : wordAt pub wit (t + 1) "a" =
      (fieldWord pub wit t "h" + bigSigma1 (wordAt pub wit t "e") +
        chF (wordAt pub wit t "e") (wordAt pub wit t "f") (wordAt pub wit t "g") +
        UInt32.ofNat (shaK.getD t 0) + ws pub wit t) +
      (bigSigma0 (wordAt pub wit t "a") +
        majF (wordAt pub wit t "a") (wordAt pub wit t "b") (wordAt pub wit t "c")) := by
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat', ws]
    omega
  rw [show st pub wit t = #v[wordAt pub wit t "a", wordAt pub wit t "b", wordAt pub wit t "c",
      fieldWord pub wit t "d", wordAt pub wit t "e", wordAt pub wit t "f", wordAt pub wit t "g",
      fieldWord pub wit t "h"] from rfl,
    show st pub wit (t + 1) = #v[wordAt pub wit (t + 1) "a", wordAt pub wit (t + 1) "b",
      wordAt pub wit (t + 1) "c", fieldWord pub wit (t + 1) "d", wordAt pub wit (t + 1) "e",
      wordAt pub wit (t + 1) "f", wordAt pub wit (t + 1) "g", fieldWord pub wit (t + 1) "h"] from rfl,
    roundStep_mk, hAw, word_eq_of_wz c2, word_eq_of_wz c3, fieldWord_eq c4, hEw, word_eq_of_wz c6,
    word_eq_of_wz c7, fieldWord_eq c8]

/-! ## The schedule -/

/-- **A schedule row computes the message-schedule recurrence.** -/
theorem sched_rec (hsat : Sat desc pub wit) (t : Nat) (h16 : 16 ≤ t) (ht : t < 64) :
    ws pub wit t = smallSigma1 (ws pub wit (t - 2)) + ws pub wit (t - 7) +
      smallSigma0 (ws pub wit (t - 15)) + ws pub wit (t - 16) := by
  have hr : t < 128 := by omega
  have wl := fun r w => wz_lt (pub := pub) (wit := wit) r w
  have wn := fun r w => wz_nonneg (pub := pub) (wit := wit) r w
  have big : ∀ r w, wz pub wit r w < 2287828610704211969 := fun r w =>
    Int.lt_trans (wl r w) (by decide)
  have p2 := sched_pop hsat t h16 ht 2 (packE "wm2")
    (by rw [schedBus_terms]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (by decide)
  have p7 := sched_pop hsat t h16 ht 7 (.col "wm7")
    (by rw [schedBus_terms]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))))) (by decide)
  have p15 := sched_pop hsat t h16 ht 15 (packE "wm15")
    (by rw [schedBus_terms]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))) (by decide)
  have p16 := sched_pop hsat t h16 ht 16 (.col "wm16")
    (by rw [schedBus_terms]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))) (by decide)
  rw [evalZ_pack hsat mem_bitWords_wm2 t hr] at p2
  rw [evalZ_pack hsat mem_bitWords_wm15 t hr] at p15
  have q7 : env pub wit t "wm7" % (p61 : Int) = wz pub wit (t - 7) "w" % (p61 : Int) := p7
  have q16 : env pub wit t "wm16" % (p61 : Int) = wz pub wit (t - 16) "w" % (p61 : Int) := p16
  have e2 : wordAt pub wit t "wm2" = wordAt pub wit (t - 2) "w" :=
    word_eq_of_wz (emod_inj p2 (wn _ _) (big _ _) (wn _ _) (big _ _))
  have e15 : wordAt pub wit t "wm15" = wordAt pub wit (t - 15) "w" :=
    word_eq_of_wz (emod_inj p15 (wn _ _) (big _ _) (wn _ _) (big _ _))
  have e7 : env pub wit t "wm7" = wz pub wit (t - 7) "w" :=
    emod_inj q7 (env_nonneg _ _) (env_lt _ _) (wn _ _) (big _ _)
  have e16 : env pub wit t "wm16" = wz pub wit (t - 16) "w" :=
    emod_inj q16 (env_nonneg _ _) (env_lt _ _) (wn _ _) (big _ _)
  obtain ⟨cw, cw0, cw1, hS⟩ := sched_row hsat t h16 ht (by rw [e7]; exact wl _ _)
    (by rw [e16]; exact wl _ _)
  rw [e2, e15, e7, e16] at hS
  simp only [wz] at hS
  have l1 := toNat_lt (smallSigma1 (wordAt pub wit (t - 2) "w"))
  have l2 := toNat_lt (smallSigma0 (wordAt pub wit (t - 15) "w"))
  have l3 := toNat_lt (wordAt pub wit (t - 7) "w")
  have l4 := toNat_lt (wordAt pub wit (t - 16) "w")
  have l5 := toNat_lt (wordAt pub wit t "w")
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_add, ws]
  omega

/-- The message block: the `w` words of rows `0 .. 15`. -/
def block (pub wit : TableAssignment) : Vector UInt32 16 :=
  Vector.ofFn fun i : Fin 16 => ws pub wit i.val

theorem getD_map_range (f : Nat → UInt32) (N i : Nat) (h : i < N) :
    ((List.range N).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem block_toList : (block pub wit).toList = (List.range 16).map (ws pub wit) := by
  simp [block, Vector.toList_ofFn, List.ofFn_succ, List.range_succ]

/-- The schedule of the block is the `w` words of the rows. -/
theorem schedPrefix_eq (hsat : Sat desc pub wit) : ∀ n : Nat, n ≤ 48 →
    schedPrefix (block pub wit) n = (List.range (16 + n)).map (ws pub wit)
  | 0, _ => block_toList
  | n + 1, h => by
    have ih := schedPrefix_eq hsat n (by omega)
    have hrec := sched_rec hsat (16 + n) (by omega) (by omega)
    have i1 : 16 + n - 2 = n + 14 := by omega
    have i2 : 16 + n - 7 = n + 9 := by omega
    have i3 : 16 + n - 15 = n + 1 := by omega
    have i4 : 16 + n - 16 = n := by omega
    rw [i1, i2, i3, i4] at hrec
    show schedPrefix (block pub wit) n ++ _ = _
    rw [ih, show 16 + (n + 1) = (16 + n) + 1 from rfl, List.range_succ, List.map_append,
      getD_map_range _ _ _ (by omega : n + 14 < 16 + n),
      getD_map_range _ _ _ (by omega : n + 9 < 16 + n),
      getD_map_range _ _ _ (by omega : n + 1 < 16 + n),
      getD_map_range _ _ _ (by omega : n < 16 + n), ← hrec]
    rfl

theorem schedule_get (hsat : Sat desc pub wit) (t : Nat) (ht : t < 64) :
    (scheduleList (block pub wit)).getD t 0 = ws pub wit t := by
  rw [scheduleList, schedPrefix_eq hsat 48 (Nat.le_refl _)]
  exact getD_map_range _ _ _ ht

/-! ## The rounds and the feed-forward -/

theorem roundState_eq (hsat : Sat desc pub wit)
    (hpub : ∀ (i : Nat) (hi : i < 8), pub "round" s!"hin{i}" 64 = Fp61.ofNat (hin[i]).toNat) :
    ∀ t : Nat, t ≤ 64 →
      roundState hin (fun t => (scheduleList (block pub wit)).getD t 0) t = st pub wit t
  | 0, _ => (st_zero hsat hpub).symm
  | t + 1, h => by
    rw [roundState, roundState_eq hsat hpub t (by omega), schedule_get hsat t (by omega)]
    exact round_step hsat hpub t (by omega)

theorem stateVal_st (hsat : Sat desc pub wit)
    (hpub : ∀ (i : Nat) (hi : i < 8), pub "round" s!"hin{i}" 64 = Fp61.ofNat (hin[i]).toNat)
    (t : Nat) (ht : t ≤ 64) (i : Nat) (hi : i < 8) :
    stateVal pub wit t i = ((((st pub wit t)[i]).toNat : Nat) : Int) := by
  obtain ⟨hd, hh⟩ := dh_word hsat hpub t ht
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => exact hd
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => exact hh
  | n + 8, h => exact absurd h (by omega)

/-- **Soundness of `sha256_compress`, with the extracted block.** A satisfying assignment whose
public columns hold `hin` and `hout` on row `64` compresses `hin` to `hout` on the block
`block pub wit` that its schedule rows `0..15` carry. This is the form an extractor composes
with: the existential `sha256Compress_sound` below holds for almost every `(hin, hout)` and so
says little on its own. -/
theorem sha256Compress_sound_block (pub wit : TableAssignment) (hin hout : Vector UInt32 8)
    (hpubIn : ∀ (i : Nat) (hi : i < 8), pub "round" s!"hin{i}" 64 = Fp61.ofNat (hin[i]).toNat)
    (hpubOut : ∀ (i : Nat) (hi : i < 8), pub "round" s!"hout{i}" 64 = Fp61.ofNat (hout[i]).toNat)
    (hsat : Sat sha256CompressDescriptor pub wit) :
    sha256Compress hin (block pub wit) = hout := by
  have hv := roundState_eq (hin := hin) hsat hpubIn 64 (Nat.le_refl _)
  apply Vector.ext
  intro i hi
  have hget : (sha256Compress hin (block pub wit))[i] = hin[i] + (st pub wit 64)[i] := by
    simp only [sha256Compress, hv, Vector.getElem_ofFn]
    rfl
  rw [hget]
  have hsv := stateVal_st hsat hpubIn 64 (Nat.le_refl _) i hi
  have l1 := toNat_lt (hin[i])
  have l2 := toNat_lt (hout[i])
  have l3 := toNat_lt ((st pub wit 64)[i])
  obtain ⟨cf, cf0, cf1, hF⟩ := fin_row hsat i hi
    (by rw [env_hin hpubIn i hi]; exact u32z_lt _) (by rw [env_hout hpubOut i hi]; exact u32z_lt _)
    (by rw [hsv]; exact u32z_lt _) (by rw [hsv]; exact u32z_nonneg _)
  rw [env_hin hpubIn i hi, env_hout hpubOut i hi, hsv] at hF
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add]
  omega

/-- **Soundness of `sha256_compress`.** A satisfying assignment whose public columns hold `hin`
and `hout` on row `64` certifies a message block that compresses `hin` to `hout`. -/
theorem sha256Compress_sound (pub wit : TableAssignment) (hin hout : Vector UInt32 8)
    (hpubIn : ∀ (i : Nat) (hi : i < 8), pub "round" s!"hin{i}" 64 = Fp61.ofNat (hin[i]).toNat)
    (hpubOut : ∀ (i : Nat) (hi : i < 8), pub "round" s!"hout{i}" 64 = Fp61.ofNat (hout[i]).toNat)
    (hsat : Sat sha256CompressDescriptor pub wit) :
    ∃ m : Vector UInt32 16, sha256Compress hin m = hout :=
  ⟨block pub wit, sha256Compress_sound_block pub wit hin hout hpubIn hpubOut hsat⟩

end

end Dsig.Emit.RealCrypto.Sound
