import Dsig.Verifier.FlatCModel

/-! # The flat verifier's transcript absorbs the statement

`Dsig.Verifier.FlatC.verify` starts by absorbing the binding words (flat words `3 .. 3 + nB`),
which the Rust caller lays out (`dsig-slab` `flat_lean::transparent_binding`,
`zk::uniform_statement_words`): the format word, the transcript tag, the opening's and the
layout's descriptor words, the statement, the commitment root. Here: whatever words the caller
lays at an offset of the binding words are absorbed, in order, at that offset of the log, before
any challenge is drawn.

* `StmtAt E o ws`: the binding words `o .. o + ws.length` are `ws`. This is the caller's layout: a
  condition on the flat statement's words alone, decidable from them.
* `bindLog_slice`: under `StmtAt E o ws`, `bindLog E = pre ++ ws.map absorb ++ post` with `pre` of
  length `o`.
* `stmtWords digest pub ctx`: the statement as whole words: the key's digest words, the count of
  public words, the public words, the count of context words, the context words. `stmtWords_pub`,
  `stmtWords_digest`: public word `i` is word `digest.length + 1 + i`, the digest is the first
  words. `bindLog_statement` is `bindLog_slice` at it, and `bindLog_pub` reads public word `i` at
  log position `o + digest.length + 1 + i`.
* `verify_log_bind`, `verify_absorbs`: the log of the whole run starts with `bindLog E`, so the
  run's transcript absorbs `ws` at offset `o` before its first draw.

Who discharges `StmtAt`: the Rust that builds the flat words. For ANY word list it lays down the
slice theorem applies as is, to today's layout too: `LoadedSlabCircuit::statement_bytes` is a byte
string (a 35-byte tag, the 50-byte digest, a four-byte count, the public words, a four-byte
length, the context), absorbed as a length word and little-endian words, so today a public word
straddles two absorbed words and `StmtAt` holds of those packed words, not of `stmtWords`.
`stmtWords` is the layout a verified leaf reads (public word `i` one absorbed word); the Rust
statement moves to it with its parsers (`dsig-solana-wire` `row_prefix.rs`, `row_vault.rs`,
`Dsig.Spine.UniformZkByteVerify` and its vectors) in one change. -/

namespace Dsig.Verifier.FlatCModel

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.FlatFS

set_option autoImplicit false

variable {F : Type} [LawfulField F]

/-- The loop indices `i .. n` as numbers. -/
theorem idx_eq (i n : UInt64) :
    idx i n = (List.range' i.toNat (n.toNat - i.toNat)).map UInt64.ofNat := by
  rw [idx]
  by_cases h : i < n
  · have hlt := UInt64.lt_iff_toNat_lt.1 h
    have hn := n.toNat_lt
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    simp only [h, ↓reduceDIte]
    rw [idx_eq (i + 1) n, hi1]
    have hk : n.toNat - i.toNat = (n.toNat - (i.toNat + 1)) + 1 := by omega
    rw [hk, List.range'_succ, List.map_cons, UInt64.ofNat_toNat]
  · have hge : n.toNat - i.toNat = 0 := by
      have h' : ¬ i.toNat < n.toNat := fun hh => h (UInt64.lt_iff_toNat_lt.2 hh)
      omega
    simp only [h, ↓reduceDIte, hge, List.range'_zero, List.map_nil]
termination_by (n - i).toNat
decreasing_by exact FlatC.sub_succ_lt h

/-- The binding words' log, entry by entry. -/
theorem bindLog_eq (E : FlatEnv F) :
    bindLog E = (List.range (E.w 1).toNat).map fun i => (.absorb (E.w (3 + UInt64.ofNat i)) : TOp F) := by
  rw [bindLog, idx_eq, List.map_map, List.range_eq_range']
  rfl

/-- **The caller's layout**: the binding words `o .. o + ws.length` are `ws`. -/
def StmtAt (E : FlatEnv F) (o : Nat) (ws : List UInt64) : Prop :=
  o + ws.length ≤ (E.w 1).toNat ∧ ∀ i, i < ws.length → E.w (3 + UInt64.ofNat (o + i)) = ws.getD i 0

/-- **The binding absorbs what the caller lays down.** If the binding words `o .. o + ws.length`
are `ws` (`StmtAt`, the Rust caller's layout of the flat words), the binding's log is `o` entries,
then `ws` absorbed word by word in order, then the rest. About the definition that runs (the
`absorbFrom` loop of `FlatC.verify`), at its model. -/
theorem bindLog_slice (E : FlatEnv F) (o : Nat) (ws : List UInt64) (h : StmtAt E o ws) :
    ∃ pre post : List (TOp F), bindLog E = pre ++ ws.map TOp.absorb ++ post ∧ pre.length = o := by
  obtain ⟨hlen, hw⟩ := h
  refine ⟨(bindLog E).take o, (bindLog E).drop (o + ws.length), ?_, ?_⟩
  · have hmid : ((bindLog E).drop o).take ws.length = ws.map TOp.absorb := by
      apply List.ext_getElem
      · simp [bindLog_eq]; omega
      · intro i h1 h2
        have hi : i < ws.length := by simpa using h2
        simp only [bindLog_eq, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
        rw [hw i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        rfl
    rw [← hmid]
    have h1 : (bindLog E).drop (o + ws.length) = ((bindLog E).drop o).drop ws.length := by
      rw [List.drop_drop]
    rw [h1, List.append_assoc, List.take_append_drop, List.take_append_drop]
  · simp [bindLog_eq]; omega

/-- **The statement as whole words**: the key's digest words, the number of public words, the
public words, the number of context words, the context words. -/
def stmtWords (digest pub ctx : List UInt64) : List UInt64 :=
  digest ++ [UInt64.ofNat pub.length] ++ pub ++ [UInt64.ofNat ctx.length] ++ ctx

theorem stmtWords_length (digest pub ctx : List UInt64) :
    (stmtWords digest pub ctx).length = digest.length + 1 + pub.length + 1 + ctx.length := by
  simp [stmtWords]; omega

/-- The digest is the statement's first words. -/
theorem stmtWords_digest (digest pub ctx : List UInt64) :
    (stmtWords digest pub ctx).take digest.length = digest := by
  simp [stmtWords, List.append_assoc]

/-- Public word `i` is statement word `digest.length + 1 + i`. -/
theorem stmtWords_pub (digest pub ctx : List UInt64) (i : Nat) (hi : i < pub.length) :
    (stmtWords digest pub ctx)[digest.length + 1 + i]? = some pub[i] := by
  simp only [stmtWords, List.append_assoc]
  rw [List.getElem?_append_right (by omega)]
  rw [show digest.length + 1 + i - digest.length = i + 1 by omega]
  simp [List.getElem?_append_left, hi]

/-- **The binding absorbs the statement.** If the binding words carry `stmtWords digest pub ctx`
at offset `o` (`StmtAt`: the caller's layout; see the module doc for what today's Rust lays
down), the binding's log is `o` entries, then the statement's words absorbed in order, then the
rest. About the definition that runs, at its model. -/
theorem bindLog_statement (E : FlatEnv F) (digest pub ctx : List UInt64) (o : Nat)
    (h : StmtAt E o (stmtWords digest pub ctx)) :
    ∃ pre post : List (TOp F),
      bindLog E = pre ++ (stmtWords digest pub ctx).map TOp.absorb ++ post ∧ pre.length = o :=
  bindLog_slice E o _ h

/-- Under the same layout, log entry `o + digest.length + 1 + i` of the binding is public word
`i` absorbed. -/
theorem bindLog_pub (E : FlatEnv F) (digest pub ctx : List UInt64) (o : Nat)
    (h : StmtAt E o (stmtWords digest pub ctx)) (i : Nat) (hi : i < pub.length) :
    (bindLog E)[o + (digest.length + 1 + i)]? = some (.absorb pub[i]) := by
  obtain ⟨pre, post, he, hp⟩ := bindLog_statement E digest pub ctx o h
  rw [he, List.append_assoc, List.getElem?_append_right (by omega), hp,
    show o + (digest.length + 1 + i) - o = digest.length + 1 + i by omega]
  have hl : digest.length + 1 + i < ((stmtWords digest pub ctx).map (TOp.absorb (F := F))).length := by
    rw [List.length_map, stmtWords_length]; omega
  rw [List.getElem?_append_left hl, List.getElem?_map, stmtWords_pub digest pub ctx i hi]
  rfl

/-- **The run's log starts with the binding**, on words the sequence runs. -/
theorem verify_log_bind (E : FlatEnv F) (hw : FlatC.wordsOk (MTk E) = true) :
    ∃ rest, (FlatC.verify (T := MTk E) FlatSt.init).log = bindLog E ++ rest := by
  have hr : FlatC.verify (T := MTk E) FlatSt.init = finish E (mid E) := by
    simp only [verify_eq E _ hw, mid, FlatSt.init, List.nil_append]
  obtain ⟨h1, -, -⟩ := mid_spec E
  rw [hr]
  simp only [finish, FlatC.finish, align_def]
  by_cases hm : (E.w 0 == 1) = true
  · simp only [hm, ↓reduceIte, batch_def, batchSt]
    split
    · exact ⟨(runs E).flatMap (·.log) ++ (batchRun E (mid E).claims).log, by rw [h1, List.append_assoc]⟩
    · exact ⟨_, h1⟩
  · by_cases hh : (E.w 0 == 2) = true
    · simp only [hm, hh, Bool.false_eq_true, ↓reduceIte, hbatch_def, fold_def]
      exact ⟨_, h1⟩
    · simp only [hm, hh, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, h1⟩

/-- **The flat verifier's transcript absorbs what the caller lays in the binding**: on words the
sequence runs, with `ws` at offset `o` of the binding words, the run's log is `o` entries, then
`ws` absorbed in order, then everything else (every draw comes after: `pre` is binding words
only). Hypotheses: `hw` the compiled `wordsOk`, which `verify` checks itself; `h` the caller's
layout. With `ws := stmtWords digest pub ctx` this is the statement's half of
`SlotLeaf.SlotRecording.accepts`. About the definition that runs, at its model. -/
theorem verify_absorbs (E : FlatEnv F) (hw : FlatC.wordsOk (MTk E) = true) (o : Nat) (ws : List UInt64)
    (h : StmtAt E o ws) :
    ∃ pre post : List (TOp F),
      (FlatC.verify (T := MTk E) FlatSt.init).log = pre ++ ws.map TOp.absorb ++ post ∧ pre.length = o ∧
        pre = (bindLog E).take o := by
  obtain ⟨rest, hr⟩ := verify_log_bind E hw
  obtain ⟨pre, post, he, hp⟩ := bindLog_slice E o ws h
  refine ⟨pre, post ++ rest, by rw [hr, he]; simp only [List.append_assoc], hp, ?_⟩
  rw [he, List.append_assoc, List.take_left' hp]

#assert_std_axioms idx_eq bindLog_eq bindLog_slice stmtWords_pub stmtWords_digest bindLog_statement
  bindLog_pub verify_log_bind verify_absorbs

end Dsig.Verifier.FlatCModel
