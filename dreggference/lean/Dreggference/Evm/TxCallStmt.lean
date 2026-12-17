-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.TxCall
import Dreggference.Evm.BlockLog

/-!
# A contract call's transaction as a block statement

`callStmt` is `TxCall.call_run` as a `BlockLog.TxStmt`: a transaction that calls a contract
whose frame writes only its own storage (`TxCall.FrameRuns`, which a frame circuit gives) reads
the sender's, the target's and the coinbase's account words and the target's storage words the
frame reads, and writes the three accounts' words after and the target's storage words the frame
writes, in order. The block's read/write table consumes these `(key, word)` tuples
(`BlockLog.memValid_iff_keys`).
-/

namespace Dreggference.Evm.TxCallStmt
open Jaune
open Dreggference.Evm.StateTrie Dreggference.Evm.BlockLog Dreggference.Evm.TxCall Dreggference.Evm.Sym
open Dreggference.Evm.TxEnvelope
set_option autoImplicit false

/-- The target's storage writes as block entries. -/
def slotWrites (t : Address) (ws : List (U256 × U256)) : List (Key × Val) :=
  ws.map fun (k, v) => (.slot t k, .word v.toNat)

theorem look_acct_slots (t : Address) (ws : List (U256 × U256)) (x : Address) :
    look (slotWrites t ws) (.acct x) = none := by
  induction ws with
  | nil => rfl
  | cons p ws ih => obtain ⟨k, v⟩ := p; simp [slotWrites, look] at ih ⊢; exact ih

theorem look_slot_other (t : Address) (ws : List (U256 × U256)) (x : Address) (y : U256) (hx : x ≠ t) :
    look (slotWrites t ws) (.slot x y) = none := by
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    obtain ⟨k, v⟩ := p
    simp only [slotWrites, List.map_cons, look] at ih ⊢
    rw [ih]
    simp [Ne.symm hx]

/-- The target's storage after the frame's writes, as the block's view reads it. -/
theorem applyPairs_look (t : Address) : ∀ (ws : List (U256 × U256)) (S : U256 → U256) (y : U256),
    (look (slotWrites t ws) (.slot t y)).getD (.word (S y).toNat) = .word (applyPairs ws S y).toNat
  | [], _, _ => rfl
  | (k, v) :: ws, S, y => by
    have ih := applyPairs_look t ws (fun x => if x = k then v else S x) y
    simp only [slotWrites, List.map_cons, look, applyPairs] at ih ⊢
    cases hl : look (List.map (fun (p : U256 × U256) => (Key.slot t p.1, Val.word p.2.toNat)) ws) (.slot t y) with
    | some w =>
      rw [hl] at ih
      simpa using ih
    | none =>
      rw [hl] at ih
      simp only [Option.getD_none] at ih
      by_cases hy : y = k
      · subst hy; simp at ih ⊢; exact ih
      · have : ¬ (Key.slot t k = Key.slot t y) := fun h => hy (by cases h; rfl)
        simp only [Option.none_or, this, if_false, Option.getD_none]
        rw [← ih, if_neg hy]

theorem kec_inj {a b : List UInt8} (h : kec a = kec b) (hc : ¬ Collision) : a = b :=
  Classical.byContradiction fun hne => hc ⟨a, b, hne, h⟩

/-- **A contract call inhabits `TxStmt`.** It reads the sender's, target's and coinbase's words
`S`, `T`, `C` and the target's storage words `reads`, and writes the sender's nonce plus one and
balance less `gu × p` and the value, the target's balance plus the value, the coinbase's balance
plus `gu × (p − baseFee)`, and the frame's storage writes `R.writes` in order. It needs the block's
gas used to be `G` and leaves `G + gu`.

Who discharges the hypotheses: `hF` the frame's circuit (`TxCallCircuit.FrameCircuit.sound`,
or a path template's statement); `hadmit` admission on every state with the sender's words,
with the gas used as `call_run` computes it (`TxEnvelope.admit_eip1559` from the envelope's
checks, the signature from the `sidecar` circuit through `TxSig`); `hTc` that the target's code
hash is the hash of the keyed code; `hsg`, `hto`, `hauth`, `hblob`, `hpre`, `hpr`, `hnet`,
`hsen`, `hwk` the fork and the transaction's decoding; the rest the envelope's checks on its
words. -/
def callStmt {block : BlockContext} {tx : Jaune.Transaction} {index : Nat} (snd t : Address)
    (code : ByteArray) (G gu p : Nat) (S T C : AcctW) (reads : List (U256 × U256)) (R : FrameOut)
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hblob : TxEnvelope.blobFee block tx = 0)
    (hpre : ¬ block.rules.isPrecompile t) (hpr : Priced block.rules)
    (hnet : block.rules.sstore.netMetering = true) (hsen : block.rules.sstore.stipendSentry = true)
    (hwk : ∀ k, (t, k) ∉ warmKeys tx)
    (hne : code.size ≠ 0) (hdel : ¬ isValidDelegation code) (hTc : T.code = kec code.data.toList)
    (hts : t ≠ snd) (hsc : snd ≠ block.coinbase) (htc : t ≠ block.coinbase)
    (hF : FrameRuns t code tx.data snd tx.value.toU256 reads R)
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Collision → bout.blockGasUsed = G →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx index = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p ∧ R.gas ≤ tx.gasLimit - a.intrinsicGas ∧
        max (a.intrinsicGas + R.gas -
          min ((a.intrinsicGas + R.gas) / block.rules.settlement.refundQuotient) R.refund)
          a.calldataFloorGasCost = gu)
    (hnmax : tx.nonce ≠ UInt64.max) (hSn : S.nonce = tx.nonce.toNat)
    (htfit : T.balance + tx.value < 2 ^ 256)
    (hcfit : C.balance + gu * (p - block.baseFeePerGas) < 2 ^ 256)
    (hcne : ¬ (C.nonce = 0 ∧ C.balance + gu * (p - block.baseFeePerGas) = 0 ∧ C.code = kec [])) :
    TxStmt block tx index where
  reads := [(.acct snd, .acct S), (.acct t, .acct T), (.acct block.coinbase, .acct C)] ++
    slotWrites t reads
  writes := [(.acct snd, .acct ⟨S.nonce + 1, S.balance - gu * p - tx.value, S.code⟩),
    (.acct t, .acct ⟨T.nonce, T.balance + tx.value, T.code⟩),
    (.acct block.coinbase, .acct ⟨C.nonce, C.balance + gu * (p - block.baseFeePerGas), C.code⟩)] ++
    slotWrites t R.writes
  pre := fun o => o.blockGasUsed = G
  post := fun o => o.blockGasUsed = G + gu
  run := fun hc st bout hr hG => by
    have rS : acctW (st.get snd) = S := by
      have := hr _ (List.mem_append_left _ (List.mem_cons_self ..)); simpa [view] using this
    have rT : acctW (st.get t) = T := by
      have := hr _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      simpa [view] using this
    have rC : acctW (st.get block.coinbase) = C := by
      have := hr _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))))
      simpa [view] using this
    have hreads : ∀ r ∈ reads, (st.get t).storage.get r.1 = r.2 := by
      intro r hm
      have := hr (.slot t r.1, .word r.2.toNat) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hm, rfl⟩))
      simp only [view, Val.word.injEq] at this
      rw [← toU256_toNat ((st.get t).storage.get r.1), this, toU256_toNat]
    obtain ⟨a, hadm, haS, haP, hgas, haG⟩ := hadmit st bout hc hG rS
    have hcode : (st.get t).code = code := by
      have h1 : kec (st.get t).code.data.toList = kec code.data.toList := by
        rw [show kec (st.get t).code.data.toList = T.code from congrArg AcctW.code rT, hTc]
      have h2 := kec_inj h1 hc
      cases hcd : (st.get t).code with
      | mk d => cases code with
        | mk d' => rw [hcd] at h2; simp only at h2; cases d; cases d'; simp only at h2; subst h2; rfl
    obtain ⟨r, out', hrun, hgs, hn', hb', hcode', hsst, htb', htn', htc', htst, hcb', hcn', hcc', hoth,
      hstorage, _, _, hblk⟩ :=
      call_run (a := a) hsg hto hauth hpre hadm hpr hnet hsen hwk hcode hne hdel (haS ▸ hts) (haS ▸ hsc) htc
        (haS ▸ hF) hreads hgas
    simp only [haS, haG, haP, hblob] at hgs hn' hb' hcode' hcb' hblk hoth hstorage hsst
    refine ⟨r, out', hrun, by rw [hblk, hG], ?_⟩
    have sN : (st.get snd).nonce.toNat = S.nonce := congrArg AcctW.nonce rS
    have sB : (st.get snd).balance.toNat = S.balance := congrArg AcctW.balance rS
    have sC : kec (st.get snd).code.data.toList = S.code := congrArg AcctW.code rS
    have tN : (st.get t).nonce.toNat = T.nonce := congrArg AcctW.nonce rT
    have tB : (st.get t).balance.toNat = T.balance := congrArg AcctW.balance rT
    have tC : kec (st.get t).code.data.toList = T.code := congrArg AcctW.code rT
    have cN : (st.get block.coinbase).nonce.toNat = C.nonce := congrArg AcctW.nonce rC
    have cB : (st.get block.coinbase).balance.toNat = C.balance := congrArg AcctW.balance rC
    have cC : kec (st.get block.coinbase).code.data.toList = C.code := congrArg AcctW.code rC
    have hnonce' : (r.state.get snd).nonce.toNat = S.nonce + 1 := by
      rw [hn', UInt64.toNat_add, hSn]
      have := tx.nonce.toNat_lt_size
      have hne : tx.nonce.toNat ≠ 2 ^ 64 - 1 := fun h => hnmax (UInt64.toNat_inj.mp (by rw [h]; rfl))
      show (tx.nonce.toNat + 1) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by have : UInt64.size = 2 ^ 64 := rfl; omega)]
    have htbal : (r.state.get t).balance.toNat = T.balance + tx.value := by
      rw [htb', ← tB]; exact U256.toNat_add_toU256_of_lt (by rw [tB]; exact htfit)
    have hcbal : (r.state.get block.coinbase).balance.toNat = C.balance + gu * (p - block.baseFeePerGas) := by
      rw [hcb', ← cB]; exact U256.toNat_add_toU256_of_lt (by rw [cB]; exact hcfit)
    have hsbal : (r.state.get snd).balance.toNat = S.balance - gu * p - tx.value := by
      rw [hb', sB]; simp
    have hSw : acctW (r.state.get snd) = ⟨S.nonce + 1, S.balance - gu * p - tx.value, S.code⟩ := by
      simp only [acctW, hnonce', hsbal, hcode', sC]
    have hTw : acctW (r.state.get t) = ⟨T.nonce, T.balance + tx.value, T.code⟩ := by
      simp only [acctW, htn', htbal, htc', tN, tC]
    have hCw : acctW (r.state.get block.coinbase) =
        ⟨C.nonce, C.balance + gu * (p - block.baseFeePerGas), C.code⟩ := by
      simp only [acctW, hcn', hcbal, hcc', cN, cC]
    have hsE : ¬ (r.state.get snd).isEmpty := fun h => TxEnvelope.nonce_succ_ne_zero hnmax (hn' ▸ h.2.1)
    have hcE : ¬ (r.state.get block.coinbase).isEmpty := fun h => hcne ⟨by rw [← cN, ← hcn', h.2.1]; rfl,
      by rw [← hcbal, h.2.2]; rfl, by rw [← cC, ← hcc']; exact kec_code_of_size h.1⟩
    have hne3 := And.intro hts (And.intro hsc (And.intro htc (And.intro (Ne.symm hts) (And.intro (Ne.symm hsc)
      (Ne.symm htc)))))
    funext k
    cases k with
    | acct x =>
      simp only [upd, look_append, look_acct_slots, Option.none_or]
      by_cases hac : x = block.coinbase
      · subst hac
        simp [view, look, hne3, hCw]
      by_cases hat : x = t
      · subst hat
        simp [view, look, hne3, hTw]
      by_cases has : x = snd
      · subst has
        simp [view, look, hne3, hSw]
      · simp [view, look, Ne.symm hac, Ne.symm hat, Ne.symm has, hoth x has hat hac]
    | slot x y =>
      simp only [upd, look_append]
      by_cases hat : x = t
      · subst hat
        have h1 := applyPairs_look x R.writes (fun z => (st.get x).storage.get z) y
        cases hl : look (slotWrites x R.writes) (.slot x y) with
        | some w =>
          rw [hl] at h1
          simp only [Option.some_or, Option.getD_some] at h1 ⊢
          rw [h1, view, htst y]
        | none =>
          rw [hl] at h1
          simp only [Option.getD_none] at h1
          simp only [Option.none_or, look, Option.getD]
          simp only [view]
          rw [htst y]
          simpa [Ne.symm hts, htc] using h1.symm
      · rw [look_slot_other t R.writes x y hat]
        have hst : (r.state.get x).storage = (st.get x).storage := by
          by_cases hac : x = block.coinbase
          · subst hac; exact hstorage _ hat hcE
          by_cases has : x = snd
          · subst has; exact hsst
          · rw [hoth x has hat hac]
        simp [view, look, hst]

#assert_std_axioms callStmt

end Dreggference.Evm.TxCallStmt
