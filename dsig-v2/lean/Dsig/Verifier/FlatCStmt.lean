import Dsig.Verifier.FlatCHidModel
import Dsig.Tactics.StdAxioms

/-! # The statement sits at a fixed place of the binding words

`FlatC.verify` absorbs the binding words (flat words `3 .. 3 + w 1`). The Rust glue lays them down:

* transparent (`dsig-slab` `slab_circuit.rs` `transparent_binding`): the format word, the transcript
  tag as a header, the opening's descriptor words, the layout's descriptor words, the statement as
  a header, the root's words (`transparentBinding`);
* hiding (`slab_circuit.rs` `verify_slab_circuit_layout` and `zk.rs` `uniform_statement_words`): the
  format word, the transcript tag as a header, the uniform mode tag as a header, the plan's
  descriptor words, `uniform_rows, pad_bits, num_masks`, the coprocessors' shape words, the layout's
  descriptor words, the statement as a header, the profile word, the root's words
  (`hidingBinding`).

The statement is `LoadedSlabCircuit::statement_bytes`, the bytes of
`SlabStatement.statementWords digest pub ctx` (a whole number of words), so its header is
`headerWords (statementWords ..)`: a byte count, five tag words, then `stmtWords`.

* `BindingIs E ws`: flat word `1` is `|ws|` and words `3 ..` are `ws`. Discharged by
  `dsig-slab` `flat_lean::statement`, which writes `[ending, binding.len(), runs.len()] ++ binding`,
  with `binding` the list one of the two builders above returns.
* `binding_stmtAt`: a statement header anywhere in the binding words puts `stmtWords` at its
  offset plus six.
* `transparent_binding_stmtAt`, `hiding_binding_stmtAt`: `StmtAt` at the offsets of the two layouts,
  so `bindLog_statement`, `bindLog_pub`, `verify_absorbs` and `verify_hid_absorbs` apply to the words
  that run; `transparent_absorbs_pub` / `hiding_absorbs_pub` read public word `i` as the absorbed
  log entry at `o + 8 + i` of the whole run.

Each theorem is about the Lean list layout and the flat definition that runs (its model). That the
two Rust builders return exactly `transparentBinding` / `hidingBinding` of their arguments is the
named hypothesis `BindingIs`, discharged by those Rust functions and `flat_lean::statement`. -/

namespace Dsig.Verifier.FlatCStmt

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.FlatCModel
open Dsig.Verifier.FlatFS (TOp)
open Dsig.Verifier.SlabStatement

set_option autoImplicit false

variable {F : Type} [LawfulField F]

/-- **The binding words are `ws`**: flat word `1` is their count and words `3 ..` are they. Rust
`flat_lean::statement` writes them so. -/
def BindingIs (E : FlatEnv F) (ws : List UInt64) : Prop :=
  (E.w 1).toNat = ws.length ∧ ∀ i, i < ws.length → E.w (3 + UInt64.ofNat i) = ws.getD i 0

/-- A slice of the binding words is laid at its offset. -/
theorem stmtAt_of_binding (E : FlatEnv F) (pre mid post : List UInt64) (h : BindingIs E (pre ++ mid ++ post)) :
    StmtAt E pre.length mid := by
  obtain ⟨hl, hw⟩ := h
  refine ⟨by simp only [hl, List.length_append]; omega, fun i hi => ?_⟩
  rw [hw (pre.length + i) (by simp only [List.length_append]; omega)]
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi]

/-- **A statement header puts the statement at its offset plus six** (the byte count and the five
tag words). -/
theorem binding_stmtAt (E : FlatEnv F) (pre post : List UInt64) (digest : List UInt8) (pub : List UInt64)
    (ctx : List UInt8) (h : BindingIs E (pre ++ headerWords (statementWords digest pub ctx) ++ post)) :
    StmtAt E (pre.length + 6) (stmtWords (bytesWords digest) pub ctx) := by
  have he : pre ++ headerWords (statementWords digest pub ctx) ++ post =
      (pre ++ UInt64.ofNat (8 * (statementWords digest pub ctx).length) :: tagWords) ++
        stmtWords (bytesWords digest) pub ctx ++ post := by
    simp [headerWords, statementWords]
  rw [he] at h
  have hl := stmtAt_of_binding E _ _ _ h
  rwa [List.length_append, List.length_cons, tagWords_length] at hl

/-- The format word, `"dsig/w1\0"` read as a little-endian word (Rust
`dsig_binfield::transcript::FORMAT_WORD`). -/
def formatWord : UInt64 := leWord [0x64, 0x73, 0x69, 0x67, 0x2f, 0x77, 0x31, 0x00]

/-- **The transparent binding words** as Rust `transparent_binding` lays them: the format word, the
transcript tag `ttag` as a header, the opening's descriptor words `desc`, the layout's descriptor
words `lay`, the statement as a header, the root's words. -/
def transparentBinding (ttag : List UInt8) (desc lay : List UInt64) (digest : List UInt8)
    (pub : List UInt64) (ctx : List UInt8) (root : List UInt64) : List UInt64 :=
  [formatWord] ++ header ttag ++ desc ++ lay ++ headerWords (statementWords digest pub ctx) ++ root

/-- Where the statement after its tag starts in the transparent binding words. -/
def transparentOffset (ttag : List UInt8) (desc lay : List UInt64) : Nat :=
  1 + (header ttag).length + desc.length + lay.length + 6

/-- **The transparent statement is at its offset**: under the transparent layout, the binding
words at `transparentOffset` are `stmtWords`. Hypothesis `h`: Rust `transparent_binding` and
`flat_lean::statement` lay these words. -/
theorem transparent_binding_stmtAt (E : FlatEnv F) (ttag : List UInt8) (desc lay : List UInt64)
    (digest : List UInt8) (pub : List UInt64) (ctx : List UInt8) (root : List UInt64)
    (h : BindingIs E (transparentBinding ttag desc lay digest pub ctx root)) :
    StmtAt E (transparentOffset ttag desc lay) (stmtWords (bytesWords digest) pub ctx) := by
  have hs := binding_stmtAt E ([formatWord] ++ header ttag ++ desc ++ lay) root digest pub ctx h
  have ho : transparentOffset ttag desc lay = ([formatWord] ++ header ttag ++ desc ++ lay).length + 6 := by
    simp only [transparentOffset, List.length_append, List.length_singleton]
  rw [ho]; exact hs

/-- **The hiding binding words** as Rust lays them (`verify_slab_circuit_layout`'s format word and
transcript tag `htag`, then `zk::uniform_statement_words`): the format word, `htag` as a header,
the mode tag `mtag` as a header, the plan's descriptor words, `uniform_rows, pad_bits, num_masks`,
the shape words, the layout's descriptor words, the statement as a header, the profile word, the
root's words. -/
def hidingBinding (htag mtag : List UInt8) (plan : List UInt64) (rows pad masks : UInt64)
    (shapes lay : List UInt64) (digest : List UInt8) (pub : List UInt64) (ctx : List UInt8)
    (profile : UInt64) (root : List UInt64) : List UInt64 :=
  [formatWord] ++ header htag ++ header mtag ++ plan ++ [rows, pad, masks] ++ shapes ++ lay ++
    headerWords (statementWords digest pub ctx) ++ ([profile] ++ root)

/-- Where the statement after its tag starts in the hiding binding words. -/
def hidingOffset (htag mtag : List UInt8) (plan shapes lay : List UInt64) : Nat :=
  1 + (header htag).length + (header mtag).length + plan.length + 3 + shapes.length + lay.length + 6

/-- **The hiding statement is at its offset.** Hypothesis `h`: Rust `verify_slab_circuit_layout`,
`zk::uniform_statement_words` and `flat_lean::statement` lay these words. -/
theorem hiding_binding_stmtAt (E : FlatEnv F) (htag mtag : List UInt8) (plan : List UInt64)
    (rows pad masks : UInt64) (shapes lay : List UInt64) (digest : List UInt8) (pub : List UInt64)
    (ctx : List UInt8) (profile : UInt64) (root : List UInt64)
    (h : BindingIs E (hidingBinding htag mtag plan rows pad masks shapes lay digest pub ctx profile root)) :
    StmtAt E (hidingOffset htag mtag plan shapes lay) (stmtWords (bytesWords digest) pub ctx) := by
  have hs := binding_stmtAt E ([formatWord] ++ header htag ++ header mtag ++ plan ++ [rows, pad, masks] ++
    shapes ++ lay) ([profile] ++ root) digest pub ctx h
  have ho : hidingOffset htag mtag plan shapes lay = ([formatWord] ++ header htag ++ header mtag ++ plan ++
      [rows, pad, masks] ++ shapes ++ lay).length + 6 := by
    simp only [hidingOffset, List.length_append, List.length_cons, List.length_nil]
  rw [ho]; exact hs

/-- **Public word `i` is one absorbed word of the transparent run**: on words the sequence runs,
under the transparent layout with a 50-byte digest, the whole run's log entry
`transparentOffset .. + 8 + i` is `absorb pub[i]`, and nothing before the statement is drawn.
Hypotheses: `hw` the compiled `wordsOk` (checked by `verify` itself); `hd` the digest's width (Rust
`DIGEST_BYTES`); `h` the Rust layout. About the definition that runs, at its model. -/
theorem transparent_absorbs_pub (E : FlatEnv F) (hw : FlatC.wordsOk (MTk E) = true)
    (ttag : List UInt8) (desc lay : List UInt64) (digest : List UInt8) (hd : digest.length = 50)
    (pub : List UInt64) (ctx : List UInt8) (root : List UInt64)
    (h : BindingIs E (transparentBinding ttag desc lay digest pub ctx root)) (i : Nat) (hi : i < pub.length) :
    (FlatC.verify (T := MTk E) FlatSt.init).log[transparentOffset ttag desc lay + 8 + i]? =
      some (.absorb pub[i]) := by
  obtain ⟨pre, post, he, hp, -⟩ :=
    verify_absorbs E hw _ _ (transparent_binding_stmtAt E ttag desc lay digest pub ctx root h)
  have h7 := digestWords_length digest hd
  rw [he, List.append_assoc, List.getElem?_append_right (by omega), hp,
    show transparentOffset ttag desc lay + 8 + i - transparentOffset ttag desc lay =
      (bytesWords digest).length + 1 + i by omega]
  have hl : (bytesWords digest).length + 1 + i <
      ((stmtWords (bytesWords digest) pub ctx).map (TOp.absorb (F := F))).length := by
    rw [List.length_map, stmtWords_length]; omega
  rw [List.getElem?_append_left hl, List.getElem?_map, stmtWords_pub _ pub ctx i hi]
  rfl

/-- **Public word `i` is one absorbed word of the hiding run** (ending 2): the same at the hiding
layout's offset. Hypotheses: `hw` the compiled `wordsOk`; `h2` the hiding ending; `hd` the
digest's width; `h` the Rust layout (of the flat words, which the clear environment shares). About
the definition that runs, at its hiding model. -/
theorem hiding_absorbs_pub (E : FlatCHidModel.HFlatEnv F) (b : Nat → F)
    (hw : FlatC.wordsOk (FlatCHidModel.HTk E b) = true) (h2 : E.w 0 = 2)
    (htag mtag : List UInt8) (plan : List UInt64) (rows pad masks : UInt64) (shapes lay : List UInt64)
    (digest : List UInt8) (hd : digest.length = 50) (pub : List UInt64) (ctx : List UInt8)
    (profile : UInt64) (root : List UInt64)
    (h : BindingIs (E.clear b) (hidingBinding htag mtag plan rows pad masks shapes lay digest pub ctx profile root))
    (i : Nat) (hi : i < pub.length) :
    (FlatC.verify (T := FlatCHidModel.HTk E b) FlatCHidModel.HFlatSt.init).log[
        hidingOffset htag mtag plan shapes lay + 8 + i]? = some (.absorb pub[i]) := by
  obtain ⟨pre, post, he, hp⟩ := FlatCHidModel.verify_hid_absorbs E b hw h2 _ _
    (hiding_binding_stmtAt (E.clear b) htag mtag plan rows pad masks shapes lay digest pub ctx profile root h)
  have h7 := digestWords_length digest hd
  rw [he, List.append_assoc, List.getElem?_append_right (by omega), hp,
    show hidingOffset htag mtag plan shapes lay + 8 + i - hidingOffset htag mtag plan shapes lay =
      (bytesWords digest).length + 1 + i by omega]
  have hl : (bytesWords digest).length + 1 + i <
      ((stmtWords (bytesWords digest) pub ctx).map (TOp.absorb (F := F))).length := by
    rw [List.length_map, stmtWords_length]; omega
  rw [List.getElem?_append_left hl, List.getElem?_map, stmtWords_pub _ pub ctx i hi]
  rfl

#guard formatWord == UInt64.ofNat (0x0031772f67697364)

#assert_std_axioms stmtAt_of_binding binding_stmtAt transparent_binding_stmtAt hiding_binding_stmtAt
  transparent_absorbs_pub hiding_absorbs_pub


/-- Compare the length word and the entire binding slice against the
encoded statement before interpreting a public word at its offset. -/
def checkBinding (E : FlatEnv F) (ws : List UInt64) : Bool :=
  decide ((E.w 1).toNat = ws.length) &&
    (List.range ws.length).all fun i => decide (E.w (3 + UInt64.ofNat i) = ws.getD i 0)

theorem binding_of_check {E : FlatEnv F} {ws : List UInt64}
    (h : checkBinding E ws = true) : BindingIs E ws := by
  simpa only [checkBinding, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, BindingIs] using h

theorem checked_transparent_absorbs_pub (E : FlatEnv F) (hw : FlatC.wordsOk (MTk E) = true)
    (ttag : List UInt8) (desc lay : List UInt64) (digest : List UInt8) (hd : digest.length = 50)
    (pub : List UInt64) (ctx : List UInt8) (root : List UInt64)
    (h : checkBinding E (transparentBinding ttag desc lay digest pub ctx root) = true) (i : Nat) (hi : i < pub.length) :
    (FlatC.verify (T := MTk E) FlatSt.init).log[transparentOffset ttag desc lay + 8 + i]? =
      some (.absorb pub[i]) :=
  transparent_absorbs_pub E hw ttag desc lay digest hd pub ctx root (binding_of_check h) i hi

theorem checked_hiding_absorbs_pub (E : FlatCHidModel.HFlatEnv F) (b : Nat → F)
    (hw : FlatC.wordsOk (FlatCHidModel.HTk E b) = true) (h2 : E.w 0 = 2)
    (htag mtag : List UInt8) (plan : List UInt64) (rows pad masks : UInt64) (shapes lay : List UInt64)
    (digest : List UInt8) (hd : digest.length = 50) (pub : List UInt64) (ctx : List UInt8)
    (profile : UInt64) (root : List UInt64)
    (h : checkBinding (E.clear b) (hidingBinding htag mtag plan rows pad masks shapes lay digest pub ctx profile root) = true)
    (i : Nat) (hi : i < pub.length) :
    (FlatC.verify (T := FlatCHidModel.HTk E b) FlatCHidModel.HFlatSt.init).log[
        hidingOffset htag mtag plan shapes lay + 8 + i]? = some (.absorb pub[i]) :=
  hiding_absorbs_pub E b hw h2 htag mtag plan rows pad masks shapes lay digest hd pub ctx profile root (binding_of_check h) i hi

end Dsig.Verifier.FlatCStmt
