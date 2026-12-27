-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxCallCircuit
import Dreggference.Evm.BlockLog
import Dreggference.Evm.TmplBlock

/-!
# Every plain value transfer as one fixed template that touches no trie

`plainTmpl` is one circuit, with no shape parameter: the arithmetic of a plain value transfer on
Prague's pricing (Prague, Osaka, BPO1, BPO2), on its transaction's words, the block's words, and
the three accounts it reads and writes, as `BlockLog.AcctW` words. It opens no trie and hashes
nothing: the state circuit of the block (`BlockTrie`) opens every touched key once, and a
read/write table (`BlockLog.memValid_iff_keys`) links each published read to the last write
before it. So every plain transfer of every block is an instance of this one template, and a
block's plain transfers are one uniform row block (`TmplBlock.tmplCircuit plainTmpl count`).

Its 98 public words (`natAt pubIo o n`: the `n` little-endian limbs from word `o`):

| words | value |
| --- | --- |
| 0-3, 4-7, 8-11 | value, fee cap, priority fee (a legacy transaction's gas price in both) |
| 12-15 | the block's base fee |
| 16-19, 20-23, 24-27 | nonce, gas limit, gas used |
| 28-31, 32-35, 36-39 | sender, recipient, the block's coinbase |
| 40, 41 | the block's gas used before the transaction, the block's gas limit |
| 42, 43 | the call data's zero bytes and other bytes |
| 44, 53, 62 | the sender's, recipient's and coinbase's words before: nonce, balance (4), code hash (4) |
| 71, 80, 89 | the same three after |

What distinguishes a plain transfer here is only its words: the recipient that does not exist
(its words before are the empty account's, `BlockLog.emptyW`), call data to an account without
code (the floor `21000 + 10 (zeros + 4 others)` is the gas used, always at least the intrinsic
gas), and a legacy transaction (gas price as both fees) are all this template. What is not:
an account the transfer leaves empty (Jaune deletes it with its storage, which no word of the
view names: `BlockLog.view` has no word for an account's storage being empty), two of sender,
recipient and coinbase the same account (`TxPlain.plain_transfer` assumes them distinct), a
sender whose code is a delegation designator (its code hash is the hash of 23 bytes the
template would have to hash), an access list, and forks before Prague.

* `plainStmt`: a plain transfer, from its words, as a `BlockLog.TxStmt` on Jaune's
  `Transaction.run` (through `TxPlain.plain_transfer`): it reads the three accounts' words and
  writes their words after, needs the block's gas used to be `G` and leaves `G + gu`.
* `tmpl_proved`: what an accepted `plainTmpl` says on its public words (`TmplOk`).
* `tmplStmt`, `tmplStmt_legacy`: an accepted instance and a transaction with its words whose
  signature recovers to the published sender give a `TxStmt` whose reads and writes are the
  published `(key, word)` tuples (`readsOf`, `writesOf`).
-/

namespace Dreggference.Evm.TxPlainTmpl

variable {X : Jaune.Address → Prop}
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit Dreggference.Evm.TxWords
open Dreggference.Evm.TxPlainCircuit Dreggference.Evm.TxCallCircuit Dreggference.Evm.BlockLog
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256 Dsig.Compiler.SlabKeccak
set_option autoImplicit false

/-! ## A plain transfer's statement, from its words -/

/-- **A plain transfer inhabits `TxStmt`.** It reads the sender's, recipient's and coinbase's
words `S`, `T`, `C` and writes them after: the sender's nonce plus one and balance less
`gu × p` and the value, the recipient's balance plus the value, the coinbase's balance plus
`gu × (p − baseFee)`. It needs the block output's words `m` (`BlockLog.OutW.Holds`) and leaves
them with `gu` added to the gas used, one more receipt (with no logs, so no deposits) and the
transaction's blob gas.

Who discharges the hypotheses: `hadmit` is admission on every state with the sender's words
(`TxEnvelope.admit_eip1559` or `TxPlainCircuit.admit_legacy` from the template's checks, the
signature from the `sidecar` circuit through `TxSig`), which fixes the effective price `p` and the
gas used `gu`; `hsg`, `hto`, `hauth`, `hblob`, `hpre` are the fork and the transaction's decoding;
the rest are the template's checks on its words. -/
def plainStmt {block : BlockContext} {tx : Jaune.Transaction} (snd t : Address)
    (m : OutW) (gu p : Nat) (S T C : AcctW)
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hblob : TxEnvelope.blobFee block tx = 0)
    (hpre : ¬ block.rules.isPrecompile t)
    (hts : t ≠ snd) (hsc : snd ≠ block.coinbase) (htc : t ≠ block.coinbase)
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Clash [(st.get snd).code.data.toList, []] → m.Holds bout →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx m.txs = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p ∧ max a.intrinsicGas a.calldataFloorGasCost = gu)
    (hnmax : tx.nonce ≠ UInt64.max) (hSn : S.nonce = tx.nonce.toNat) (hTc : T.code = kec [])
    (htfit : T.balance + tx.value < 2 ^ 256)
    (hcfit : C.balance + gu * (p - block.baseFeePerGas) < 2 ^ 256)
    (htne : ¬ (T.nonce = 0 ∧ T.balance + tx.value = 0))
    (hcne : ¬ (C.nonce = 0 ∧ C.balance + gu * (p - block.baseFeePerGas) = 0 ∧ C.code = kec [])) :
    TxStmt X block tx m.txs where
  reads := [(.acct snd, .acct S), (.acct t, .acct T), (.acct block.coinbase, .acct C)]
  writes := [(.acct snd, .acct ⟨S.nonce + 1, S.balance - gu * p - tx.value, S.code⟩),
    (.acct t, .acct ⟨T.nonce, T.balance + tx.value, T.code⟩),
    (.acct block.coinbase, .acct ⟨C.nonce, C.balance + gu * (p - block.baseFeePerGas), C.code⟩)]
  pre := m.Holds
  post := (m.tx gu (getTotalBlobGas tx) m.deps).Holds
  seen := fun st _ => [[], (st.get snd).code.data.toList, (st.get t).code.data.toList]
  located := .plain snd t S T hto (by simp) (by simp) hTc
  run := fun st bout _ hr hG hc => by
    have rS : acctW (st.get snd) = S := by
      have := hr _ (List.mem_cons_self ..); simpa [view] using this
    have rT : acctW (st.get t) = T := by
      have := hr _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); simpa [view] using this
    have rC : acctW (st.get block.coinbase) = C := by
      have := hr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))); simpa [view] using this
    obtain ⟨a, hadm, haS, haP, haG⟩ := hadmit st bout
      (noPair hc (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)) hG rS
    have hTcode : (st.get t).code.size = 0 :=
      code_size_of_kec (by rw [show kec (st.get t).code.data.toList = T.code from congrArg AcctW.code rT, hTc])
        (noPair hc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (List.mem_cons_self ..))
    obtain ⟨r, out', hrun, hgs, hn', hb', hcode', _, htb', htn', htc', hcb', hcn', hcc', hoth, hstorage,
      hrec, _, hblk, _⟩ :=
      TxPlain.plain_transfer hsg hto hauth hpre hadm hTcode (haS ▸ hts) (haS ▸ hsc) htc
    simp only [haS, haG, haP, hblob] at hgs hn' hb' hcode' hcb' hblk hoth hstorage
    refine ⟨r, out', hrun, run_outW hsg hrun hG hblk (by rw [hrec]) rfl, ?_⟩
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
      rw [hb', sB]; rfl
    have hSw : acctW (r.state.get snd) = ⟨S.nonce + 1, S.balance - gu * p - tx.value, S.code⟩ := by
      simp only [acctW, hnonce', hsbal, hcode', sC]
    have hTw : acctW (r.state.get t) = ⟨T.nonce, T.balance + tx.value, T.code⟩ := by
      simp only [acctW, htn', htbal, htc', tN, tC]
    have hCw : acctW (r.state.get block.coinbase) =
        ⟨C.nonce, C.balance + gu * (p - block.baseFeePerGas), C.code⟩ := by
      simp only [acctW, hcn', hcbal, hcc', cN, cC]
    -- the three accounts are left nonempty, so they keep their storage
    have hsE : ¬ (r.state.get snd).isEmpty := fun h => TxEnvelope.nonce_succ_ne_zero hnmax (hn' ▸ h.2.1)
    have htE : ¬ (r.state.get t).isEmpty := fun h => htne ⟨by rw [← tN, ← htn', h.2.1]; rfl,
      by rw [← htbal, h.2.2]; rfl⟩
    have hcE : ¬ (r.state.get block.coinbase).isEmpty := fun h => hcne ⟨by rw [← cN, ← hcn', h.2.1]; rfl,
      by rw [← hcbal, h.2.2]; rfl, by rw [← cC, ← hcc']; exact kec_code_of_size h.1⟩
    have hne := And.intro hts (And.intro hsc (And.intro htc (And.intro (Ne.symm hts) (And.intro (Ne.symm hsc)
      (Ne.symm htc)))))
    funext k
    cases k with
    | acct x =>
      by_cases hac : x = block.coinbase
      · subst hac
        simp [view, upd, look, hne, hCw]
      by_cases hat : x = t
      · subst hat
        simp [view, upd, look, hne, hTw]
      by_cases has : x = snd
      · subst has
        simp [view, upd, look, hne, hSw]
      · simp [view, upd, look, Ne.symm hac, Ne.symm hat, Ne.symm has, hoth x has hat hac]
    | slot x y =>
      have hst : (r.state.get x).storage = (st.get x).storage := by
        by_cases hac : x = block.coinbase
        · subst hac; exact hstorage _ hcE
        by_cases hat : x = t
        · subst hat; exact hstorage _ htE
        by_cases has : x = snd
        · subst has; exact hstorage _ hsE
        · rw [hoth x has hat hac]
      simp [view, upd, look, hst]

#assert_std_axioms plainStmt

/-! ## Prague's pricing of a transfer's call data -/

theorem costOf_count (c0 c1 : Nat) : ∀ l : List UInt8,
    costOf c0 c1 l = c0 * l.count 0 + c1 * (l.length - l.count 0)
  | [] => rfl
  | x :: xs => by
    have ih := costOf_count c0 c1 xs
    have hle := List.count_le_length (a := (0 : UInt8)) (l := xs)
    unfold costOf at ih ⊢
    rw [List.foldl_cons, foldl_add_start, ih, List.count_cons, List.length_cons]
    by_cases hx : x = 0
    · subst hx; simp [Nat.mul_succ]; omega
    · have : (x == 0) = false := by simpa using hx
      simp only [hx, this, ite_false, Bool.false_eq_true, Nat.zero_add, Nat.add_zero]
      rw [show xs.length + 1 - List.count 0 xs = (xs.length - List.count 0 xs) + 1 by omega, Nat.mul_succ]
      omega

/-- **The intrinsic gas and floor of a call with no access list**, on Prague's pricing: `21000`
plus 4 per zero byte and 16 per other byte of the call data, and `21000` plus 10 per token (a zero
byte one, another four). -/
theorem intrinsic_plain {rules : ForkRules} (hF : ForkFacts rules) {tx : Jaune.Transaction} {t : Address}
    (hto : tx.type.to? = some t) (hal : tx.accessList = []) (hauth : tx.authorizationList = []) :
    Transaction.intrinsicGas rules tx 0 =
      (21000 + 4 * tx.data.count 0 + 16 * (tx.data.length - tx.data.count 0),
        21000 + 10 * (tx.data.count 0 + 4 * (tx.data.length - tx.data.count 0))) := by
  have h4 := costOf_count 4 16 tx.data
  have h1 := costOf_count 1 4 tx.data
  unfold costOf at h4 h1
  unfold Transaction.accessList at hal
  unfold Transaction.authorizationList at hauth
  cases htype : tx.type <;> rw [htype] at hal hauth hto <;>
    simp_all [Transaction.intrinsicGas, TransactionType.accessList, TransactionType.to?, hF.stateGas,
      hF.initLimit, hF.floor, hF.base, hF.nonZero, hF.floorCost, Gas.standardTokenCost] <;> omega

#assert_std_axioms intrinsic_plain

/-! ## Public words -/

/-- The `n` little-endian limbs from word `o`, as a natural. -/
def natAt (vs : List (BitVec 64)) (o n : Nat) : Nat := Sym.natLE ((vs.drop o).take n)

/-- The 32 bytes of the four limbs from word `o`. -/
def rawAt (vs : List (BitVec 64)) (o : Nat) : Raw := ((vs.drop o).take 4).flatMap le8

/-- An account's words from word `o`: nonce (one limb), balance (four), code hash (four). -/
def acctAt (vs : List (BitVec 64)) (o : Nat) : AcctW := ⟨natAt vs o 1, natAt vs (o + 1) 4, rawAt vs (o + 5)⟩

/-- The limbs from word `o`. -/
def lins (P : List WWord) (o n : Nat) : List SlabLin := ((P.drop o).take n).map (·.lin)

theorem lins_length (P : List WWord) (o n : Nat) (h : o + n ≤ P.length) : (lins P o n).length = n := by
  simp [lins]; omega

theorem linsVal_lins (w : Nat → BitVec 64) (P : List WWord) (o n : Nat) :
    linsVal w (lins P o n) = natAt (P.map (·.val w)) o n := by
  rw [Sym.linsVal_eq_natLE]
  unfold lins natAt
  simp only [List.map_map, List.map_take, List.map_drop]
  congr 3
  apply List.map_congr_left
  intro x _
  exact WWord.eval_lin x w

theorem chunk_lins (P : List WWord) (i : Nat) : Sym.chunk P i = lins P (4 * i) 4 := rfl

theorem pubNat_natAt (vs : List (BitVec 64)) (i : Nat) : Sym.pubNat vs i = natAt vs (4 * i) 4 := rfl

/-- The words `feeW` reads (its chunks 5 to 11) are this template's chunks 0 to 6. -/
def feeP (P : List WWord) : List WWord := List.replicate 20 default ++ P

theorem pubNat_feeP (x : BitVec 64) (vs : List (BitVec 64)) (j : Nat) :
    Sym.pubNat (List.replicate 20 x ++ vs) (j + 5) = Sym.pubNat vs j := by
  unfold Sym.pubNat
  rw [show 4 * (j + 5) = 20 + 4 * j by omega, ← List.drop_drop,
    List.drop_left' (by simp)]

theorem pubNat_feeP' (x : BitVec 64) (vs : List (BitVec 64)) (n : Nat) (hn : 5 ≤ n) :
    Sym.pubNat (List.replicate 20 x ++ vs) n = Sym.pubNat vs (n - 5) := by
  rw [← pubNat_feeP x vs (n - 5), Nat.sub_add_cancel hn]

theorem effPrice_feeP (x : BitVec 64) (vs : List (BitVec 64)) :
    effPrice (List.replicate 20 x ++ vs) =
      min (Sym.pubNat vs 2) (Sym.pubNat vs 1 - Sym.pubNat vs 3) + Sym.pubNat vs 3 := by
  unfold effPrice
  rw [show (7 : Nat) = 2 + 5 from rfl, show (6 : Nat) = 1 + 5 from rfl, show (8 : Nat) = 3 + 5 from rfl,
    pubNat_feeP, pubNat_feeP, pubNat_feeP]

/-- Limbs that hold the same value hold the same bytes. -/
theorem raw_of_eq (w : Nat → BitVec 64) (P : List WWord) (o : Nat) (h4 : o + 4 ≤ P.length)
    (ys : List SlabLin) (hy : ys.length = 4) (h : natAt (P.map (·.val w)) o 4 = linsVal w ys) :
    rawAt (P.map (·.val w)) o = (ys.map (·.eval w)).flatMap le8 := by
  unfold rawAt
  congr 1
  apply natLE_inj (by simp [hy]; omega)
  rw [← Sym.linsVal_eq_natLE, ← h]; rfl

/-! ## The template -/

/-- The word offsets of the three accounts before and after. -/
def oS : Nat := 44
def oT : Nat := 53
def oC : Nat := 62
def oS' : Nat := 71
def oT' : Nat := 80
def oC' : Nat := 89

/-- One limb of word `o`. -/
def w1 (P : List WWord) (o : Nat) : List SlabLin := lins P o 1

/-- `21000 + 10 z + 40 n`, for `z` and `n` below `2 ^ 24`, by shifts: `8 z + 2 z + 32 n + 8 n`. -/
def floorW (z n : WWord) : SlabM (List SlabLin) := do
  let a ← addExactW [SlabLin.const (BitVec.ofNat 64 21000)] [z.shift (.sll 3)]
  let b ← addExactW a [z.shift (.sll 1)]
  let c ← addExactW b [n.shift (.sll 5)]
  addExactW c [n.shift (.sll 3)]

theorem floorW_noPub (z n : WWord) : Sym.NoPub (floorW z n) := by
  unfold floorW
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  exact addExactW_noPub _ _

theorem linsVal_sll (w : Nat → BitVec 64) (x : WWord) (k : UInt8) (hk : k.toNat ≤ 5)
    (hx : (x.val w).toNat < 2 ^ 24) :
    linsVal w [x.shift (.sll k)] = 2 ^ k.toNat * (x.val w).toNat := by
  simp only [linsVal, WWord.eval_shift, SlabShiftOp.eval, show ¬ (k.toNat ≥ 64) by omega, ite_false,
    BitVec.toNat_shiftLeft]
  have : (x.val w).toNat * 2 ^ k.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk) (by decide))
      (by decide)
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt this, Nat.mul_comm]; omega

theorem floorW_sound (w : Nat → BitVec 64) (z n : WWord) (hz : (z.val w).toNat < 2 ^ 24)
    (hn : (n.val w).toNat < 2 ^ 24) :
    SlabSound w (floorW z n) (fun r => r.length = 1 ∧
      linsVal w r = 21000 + 10 * (z.val w).toNat + 40 * (n.val w).toNat) := by
  unfold floorW
  apply (addExactW_sound w [SlabLin.const (BitVec.ofNat 64 21000)] [z.shift (.sll 3)] rfl).step
  intro a ⟨hal, hav⟩
  apply (addExactW_sound w a _ (by rw [hal]; rfl)).step; intro b ⟨hbl, hbv⟩
  apply (addExactW_sound w b _ (by rw [hbl, hal]; rfl)).step; intro c ⟨hcl, hcv⟩
  refine (addExactW_sound w c _ (by rw [hcl, hbl, hal]; rfl)).weaken fun d ⟨hdl, hdv⟩ => ⟨by simp [hdl, hcl, hbl, hal], ?_⟩
  have e3 : linsVal w [z.shift (.sll 3)] = 8 * (z.val w).toNat := linsVal_sll w z 3 (by decide) hz
  have e1 : linsVal w [z.shift (.sll 1)] = 2 * (z.val w).toNat := linsVal_sll w z 1 (by decide) hz
  have f5 : linsVal w [n.shift (.sll 5)] = 32 * (n.val w).toNat := linsVal_sll w n 5 (by decide) hn
  have f3 : linsVal w [n.shift (.sll 3)] = 8 * (n.val w).toNat := linsVal_sll w n 3 (by decide) hn
  have h0 : linsVal w [SlabLin.const (BitVec.ofNat 64 21000)] = 21000 := by
    simp [linsVal, eval_const]
  rw [hdv, hcv, hbv, hav, h0, e3, e1, f5, f3]; omega

/-- **The plain-transfer template's rows**, after its 98 public words (module docs). -/
def tmplBody (pub : WVec 98) : SlabM Unit := do
  let P := pub.words
  let C := Sym.chunk P
  -- admission
  neW (C 4) (constLins (2 ^ 64 - 1))
  leW (C 5) (constLins (2 ^ 24 - 1))
  leW (constLins 65536) (C 8)
  neW (C 7) (C 8)
  neW (C 7) (C 9)
  neW (C 8) (C 9)
  leW (C 2) (C 1)
  leW (C 3) (C 1)
  leW (w1 P 42) [SlabLin.const (BitVec.ofNat 64 (2 ^ 24 - 1))]
  leW (w1 P 43) [SlabLin.const (BitVec.ofNat 64 (2 ^ 24 - 1))]
  -- the gas used is the call data floor, within the gas limit and the block's gas left
  let fl ← floorW (P.getD 42 default) (P.getD 43 default)
  eqW (C 6) (fl ++ [.zero, .zero, .zero])
  leW (C 6) (C 5)
  let room ← subExactW (w1 P 41) (w1 P 40)
  leW (C 5) (room ++ [.zero, .zero, .zero])
  -- the sender: its nonce is the transaction's, it has no code
  eqW (w1 P oS ++ [.zero, .zero, .zero]) (C 4)
  eqW (lins P (oS + 5) 4) (constWords (kec []))
  -- fees and balances
  let r ← feeW (feeP P) (lins P (oS + 1) 4) (lins P (oC + 1) 4) (lins P (oT + 1) 4)
  -- the words after
  eqW (w1 P oS' ++ [.zero, .zero, .zero]) r.1
  eqW (lins P (oS' + 1) 4) r.2.1
  eqW (lins P (oS' + 5) 4) (lins P (oS + 5) 4)
  eqW (lins P (oT + 5) 4) (constWords (kec []))
  eqW (w1 P oT') (w1 P oT)
  eqW (lins P (oT' + 1) 4) r.2.2.2
  eqW (lins P (oT' + 5) 4) (lins P (oT + 5) 4)
  eqW (w1 P oC') (w1 P oC)
  eqW (lins P (oC' + 1) 4) r.2.2.1
  eqW (lins P (oC' + 5) 4) (lins P (oC + 5) 4)
  -- the recipient and the coinbase are left nonempty
  neW (lins P oT' 5) [.zero, .zero, .zero, .zero, .zero]
  neW (lins P oC' 9) ([.zero, .zero, .zero, .zero, .zero] ++ constWords (kec []))

def tmplM : SlabM (WVec 98) := do
  let pub ← allocPubVec 98
  tmplBody pub
  return pub

/-- **The plain-transfer template.** -/
def plainTmpl : SlabCircuit := SlabM.build tmplM

theorem tmplBody_noPub (pub : WVec 98) : Sym.NoPub (tmplBody pub) := by
  unfold tmplBody
  refine Sym.NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (floorW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (subExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (feeW_noPub _ _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (neW_noPub _ _) fun _ => ?_
  exact neW_noPub _ _

/-! ## What an accepted template says -/

section
variable (vs : List (BitVec 64))

/-- The effective price on the template's words. -/
def price : Nat := min (Sym.pubNat vs 2) (Sym.pubNat vs 1 - Sym.pubNat vs 3) + Sym.pubNat vs 3

/-- **What an accepted template says, on its public words.** -/
structure TmplOk : Prop where
  nonceMax : Sym.pubNat vs 4 ≠ 2 ^ 64 - 1
  gasCap : Sym.pubNat vs 5 ≤ 2 ^ 24 - 1
  rcpBig : 65536 ≤ Sym.pubNat vs 8
  dst : Sym.pubNat vs 7 ≠ Sym.pubNat vs 8
  dsc : Sym.pubNat vs 7 ≠ Sym.pubNat vs 9
  dtc : Sym.pubNat vs 8 ≠ Sym.pubNat vs 9
  prio : Sym.pubNat vs 2 ≤ Sym.pubNat vs 1
  base : Sym.pubNat vs 3 ≤ Sym.pubNat vs 1
  gasUsed : Sym.pubNat vs 6 = 21000 + 10 * natAt vs 42 1 + 40 * natAt vs 43 1
  guLe : Sym.pubNat vs 6 ≤ Sym.pubNat vs 5
  gb : natAt vs 40 1 ≤ natAt vs 41 1
  room : Sym.pubNat vs 5 ≤ natAt vs 41 1 - natAt vs 40 1
  sNonce : (acctAt vs oS).nonce = Sym.pubNat vs 4
  sCode : (acctAt vs oS).code = kec []
  tCode : (acctAt vs oT).code = kec []
  over : Sym.pubNat vs 5 * Sym.pubNat vs 1 < 2 ^ 256
  cover : Sym.pubNat vs 5 * Sym.pubNat vs 1 + Sym.pubNat vs 0 ≤ (acctAt vs oS).balance
  pay : Sym.pubNat vs 6 * price vs + Sym.pubNat vs 0 ≤ (acctAt vs oS).balance
  tFit : (acctAt vs oT).balance + Sym.pubNat vs 0 < 2 ^ 256
  cFit : (acctAt vs oC).balance + Sym.pubNat vs 6 * (price vs - Sym.pubNat vs 3) < 2 ^ 256
  sAfter : acctAt vs oS' = ⟨(acctAt vs oS).nonce + 1,
    (acctAt vs oS).balance - Sym.pubNat vs 6 * price vs - Sym.pubNat vs 0, (acctAt vs oS).code⟩
  tAfter : acctAt vs oT' = ⟨(acctAt vs oT).nonce, (acctAt vs oT).balance + Sym.pubNat vs 0, (acctAt vs oT).code⟩
  cAfter : acctAt vs oC' = ⟨(acctAt vs oC).nonce,
    (acctAt vs oC).balance + Sym.pubNat vs 6 * (price vs - Sym.pubNat vs 3), (acctAt vs oC).code⟩
  tNe : ¬ ((acctAt vs oT').nonce = 0 ∧ (acctAt vs oT').balance = 0)
  cNe : ¬ ((acctAt vs oC').nonce = 0 ∧ (acctAt vs oC').balance = 0 ∧ (acctAt vs oC').code = kec [])

end

theorem linsVal_zeroes (w : Nat → BitVec 64) (xs : List SlabLin) (h : ∀ x ∈ xs, x = .zero) : linsVal w xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [linsVal, h.1, eval_zero, ih h.2]

theorem linsVal_pad (w : Nat → BitVec 64) (xs : List SlabLin) :
    linsVal w (xs ++ [.zero, .zero, .zero]) = linsVal w xs := by
  have := PanZk.Zkvm.Word256.linsVal_append_zeros w xs 3
  simpa [PanZk.Zkvm.Word256.zeros] using this

theorem linsVal_append_lt (w : Nat → BitVec 64) (xs ys : List SlabLin) :
    linsVal w (xs ++ ys) = linsVal w xs + 2 ^ (64 * xs.length) * linsVal w ys :=
  PanZk.Zkvm.Word256.linsVal_append w xs ys

theorem lins_split (P : List WWord) (o a b : Nat) : lins P o (a + b) = lins P o a ++ lins P (o + a) b := by
  unfold lins
  rw [← List.map_append, List.take_add, List.drop_drop]

theorem flatMap_le8_inj4 : ∀ {xs ys : List (BitVec 64)}, xs.length = ys.length →
    xs.flatMap le8 = ys.flatMap le8 → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h rfl
    rw [Sym.le8_inj h1, flatMap_le8_inj4 (by simpa using hl) h2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem take4_len (vs : List (BitVec 64)) (o : Nat) (h : o + 4 ≤ vs.length) : ((vs.drop o).take 4).length = 4 := by
  simp; omega

/-- Two four-limb values that are equal hold the same bytes. -/
theorem rawAt_eq (vs : List (BitVec 64)) (a b : Nat) (ha : a + 4 ≤ vs.length) (hb : b + 4 ≤ vs.length)
    (h : natAt vs a 4 = natAt vs b 4) : rawAt vs a = rawAt vs b := by
  unfold rawAt; rw [natLE_inj (by rw [take4_len vs a ha, take4_len vs b hb]) h]

/-- A four-limb value equal to the constant words of 32 bytes holds those bytes, and back. -/
theorem rawAt_const (w : Nat → BitVec 64) (vs : List (BitVec 64)) (a : Nat) (ha : a + 4 ≤ vs.length)
    (x : Raw) (hx : x.length = 32) : natAt vs a 4 = linsVal w (constWords x) ↔ rawAt vs a = x := by
  have hl : ((constWords x).map (·.eval w)).length = 4 := by simp [constWords_length]
  rw [Sym.linsVal_eq_natLE]
  constructor
  · intro h
    unfold rawAt
    rw [natLE_inj (by rw [take4_len vs a ha, hl]) h, constWords_bytes w x hx]
  · intro h
    unfold natAt
    rw [flatMap_le8_inj4 (by rw [take4_len vs a ha, hl]) (h.trans (constWords_bytes w x hx).symm)]

theorem tmplBody_sound (w : Nat → BitVec 64) (pub : WVec 98) :
    SlabSound w (tmplBody pub) (fun _ => TmplOk (pub.words.map (·.val w))) := by
  have hPl : pub.words.length = 98 := pub.len_eq
  have hvl : (pub.words.map (·.val w)).length = 98 := by simp [hPl]
  have hc : ∀ i, i < 10 → (Sym.chunk pub.words i).length = 4 := fun i hi => Sym.chunk_length _ _ (by omega)
  have hv : ∀ i, linsVal w (Sym.chunk pub.words i) = Sym.pubNat (pub.words.map (·.val w)) i :=
    Sym.linsVal_chunk w pub.words
  have hl : ∀ o n, o + n ≤ 98 → (lins pub.words o n).length = n := fun o n h => lins_length _ _ _ (by omega)
  have hlv : ∀ o n, linsVal w (lins pub.words o n) = natAt (pub.words.map (·.val w)) o n := linsVal_lins w pub.words
  have hw1 : ∀ o, o < 98 → (w1 pub.words o).length = 1 := fun o h => hl o 1 (by omega)
  have hone : ∀ o, o < 98 → ((pub.words.getD o default).val w).toNat = natAt (pub.words.map (·.val w)) o 1 := by
    intro o ho
    have h1 : lins pub.words o 1 = [(pub.words.getD o default).lin] := by
      unfold lins
      rw [List.drop_eq_getElem_cons (show o < pub.words.length by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
      rfl
    rw [← hlv, h1]; simp [linsVal]
  have hcst : linsVal w [SlabLin.const (BitVec.ofNat 64 (2 ^ 24 - 1))] = 2 ^ 24 - 1 := by
    simp [linsVal, eval_const]
  have hk32 : (kec []).length = 32 := kec_length _
  unfold tmplBody
  apply (neW_sound w _ _ (by rw [hc 4 (by decide)]; rfl)).step; intro _ hN
  apply (leW_sound w _ _ (by rw [hc 5 (by decide)]; rfl)).step; intro _ hGc
  apply (leW_sound w _ _ (by rw [hc 8 (by decide)]; rfl)).step; intro _ hR16
  apply (neW_sound w _ _ (by rw [hc 7 (by decide), hc 8 (by decide)])).step; intro _ hd78
  apply (neW_sound w _ _ (by rw [hc 7 (by decide), hc 9 (by decide)])).step; intro _ hd79
  apply (neW_sound w _ _ (by rw [hc 8 (by decide), hc 9 (by decide)])).step; intro _ hd89
  apply (leW_sound w _ _ (by rw [hc 2 (by decide), hc 1 (by decide)])).step; intro _ hPF
  apply (leW_sound w _ _ (by rw [hc 3 (by decide), hc 1 (by decide)])).step; intro _ hBF
  apply (leW_sound w _ _ (by rw [hw1 42 (by decide)]; rfl)).step; intro _ hZ
  apply (leW_sound w _ _ (by rw [hw1 43 (by decide)]; rfl)).step; intro _ hNn
  rw [hcst, w1, hlv] at hZ hNn
  apply (floorW_sound w _ _ (by rw [hone 42 (by decide)]; omega) (by rw [hone 43 (by decide)]; omega)).step
  intro fl ⟨hfll, hflv⟩
  rw [hone 42 (by decide), hone 43 (by decide)] at hflv
  apply (eqW_sound w _ _ (by rw [hc 6 (by decide)]; simp [hfll])).step; intro _ hGU
  apply (leW_sound w _ _ (by rw [hc 6 (by decide), hc 5 (by decide)])).step; intro _ hGUle
  apply (subExactW_sound w _ _ (by rw [hw1 41 (by decide), hw1 40 (by decide)])).step
  intro room ⟨hrml, hrmle, hrmv⟩
  apply (leW_sound w _ _ (by rw [hc 5 (by decide)]; simp [hrml, hw1 41 (by decide)])).step; intro _ hRoom
  apply (eqW_sound w _ _ (by rw [hc 4 (by decide)]; simp [hw1 oS (by decide)])).step; intro _ hSN
  apply (eqW_sound w _ _ (by rw [hl _ 4 (by decide)]; rfl)).step; intro _ hSC
  apply (feeW_sound w (feeP pub.words) (by simp [feeP, hPl]) _ _ _ (hl _ 4 (by decide)) (hl _ 4 (by decide))
    (hl _ 4 (by decide))).step
  intro r ⟨hr1l, hr2l, hr3l, hr4l, hfee⟩
  apply (eqW_sound w _ _ (by rw [hr1l]; simp [hw1 oS' (by decide)])).step; intro _ hSN'
  apply (eqW_sound w _ _ (by rw [hr2l, hl _ 4 (by decide)])).step; intro _ hSB'
  apply (eqW_sound w _ _ (by rw [hl _ 4 (by decide), hl _ 4 (by decide)])).step; intro _ hSC'
  apply (eqW_sound w _ _ (by rw [hl _ 4 (by decide)]; rfl)).step; intro _ hTC
  apply (eqW_sound w _ _ (by rw [hw1 oT' (by decide), hw1 oT (by decide)])).step; intro _ hTN'
  apply (eqW_sound w _ _ (by rw [hr4l, hl _ 4 (by decide)])).step; intro _ hTB'
  apply (eqW_sound w _ _ (by rw [hl _ 4 (by decide), hl _ 4 (by decide)])).step; intro _ hTC'
  apply (eqW_sound w _ _ (by rw [hw1 oC' (by decide), hw1 oC (by decide)])).step; intro _ hCN'
  apply (eqW_sound w _ _ (by rw [hr3l, hl _ 4 (by decide)])).step; intro _ hCB'
  apply (eqW_sound w _ _ (by rw [hl _ 4 (by decide), hl _ 4 (by decide)])).step; intro _ hCC'
  apply (neW_sound w _ _ (by rw [hl _ 5 (by decide)]; rfl)).step; intro _ hTne
  refine (neW_sound w _ _ (by rw [hl _ 9 (by decide)]; rfl)).weaken fun _ hCne => ?_
  -- the values
  rw [hv, linsVal_constLins w _ (by decide)] at hN hGc hR16
  rw [hv, hv] at hd78 hd79 hd89 hPF hBF hGUle
  rw [hv, linsVal_pad, hflv] at hGU
  rw [w1, w1, hlv, hlv] at hrmle hrmv
  rw [hv, linsVal_pad, hrmv] at hRoom
  rw [w1, linsVal_pad, hlv, hv] at hSN
  rw [hlv, rawAt_const w _ (oS + 5) (by rw [hvl]; decide) _ hk32] at hSC
  rw [hlv, rawAt_const w _ (oT + 5) (by rw [hvl]; decide) _ hk32] at hTC
  have hQ : (feeP pub.words).map (·.val w) = List.replicate 20 ((default : WWord).val w) ++ pub.words.map (·.val w) := by
    simp [feeP]
  rw [hQ] at hfee
  have hG64 : Sym.pubNat (List.replicate 20 ((default : WWord).val w) ++ pub.words.map (·.val w)) 10 < 2 ^ 64 := by
    simp only [pubNat_feeP' _ _ 10 (by decide), Nat.reduceSub]; omega
  have hU64 : Sym.pubNat (List.replicate 20 ((default : WWord).val w) ++ pub.words.map (·.val w)) 11 < 2 ^ 64 := by
    simp only [pubNat_feeP' _ _ 11 (by decide), Nat.reduceSub]; rw [hGU]; omega
  obtain ⟨fN, fOver, fCover, fPay, fBal, fCb, fCb', fTf, fT'⟩ := hfee hG64 hU64
  simp only [pubNat_feeP' _ _ 9 (by decide), pubNat_feeP' _ _ 10 (by decide), pubNat_feeP' _ _ 11 (by decide),
    pubNat_feeP' _ _ 5 (by decide), pubNat_feeP' _ _ 6 (by decide), pubNat_feeP' _ _ 8 (by decide),
    effPrice_feeP, Nat.reduceSub] at fN fOver fCover fPay fBal fCb fCb' fTf fT'
  rw [hlv] at fCover fPay fBal fCb fCb' fTf fT'
  rw [w1, linsVal_pad, hlv, fN] at hSN'
  rw [hlv, fBal] at hSB'
  rw [hlv, hlv] at hSC' hTC' hCC'
  rw [w1, w1, hlv, hlv] at hTN' hCN'
  rw [hlv, fT'] at hTB'
  rw [hlv, fCb'] at hCB'
  rw [lins_split pub.words oT' 1 4, linsVal_append_lt, hl _ 1 (by decide), hlv, hlv] at hTne
  rw [show (9 : Nat) = 1 + (4 + 4) from rfl, lins_split, lins_split, linsVal_append_lt, linsVal_append_lt,
    hl _ 1 (by decide), hl _ 4 (by decide), hlv, hlv, hlv,
    show ([.zero, .zero, .zero, .zero, .zero] ++ constWords (kec [])) =
      [SlabLin.zero] ++ ([.zero, .zero, .zero, .zero] ++ constWords (kec [])) from rfl,
    linsVal_append_lt, linsVal_append_lt] at hCne
  have hz5 : linsVal w [SlabLin.zero, .zero, .zero, .zero, .zero] = 0 := linsVal_zeroes w _ (by simp)
  have hz4 : linsVal w [SlabLin.zero, .zero, .zero, .zero] = 0 := linsVal_zeroes w _ (by simp)
  have hz1 : linsVal w [SlabLin.zero] = 0 := linsVal_zeroes w _ (by simp)
  rw [hz5] at hTne
  rw [hz4, hz1] at hCne
  have rawE := fun a b (ha : a + 4 ≤ 98) (hb : b + 4 ≤ 98) (h : natAt (pub.words.map (·.val w)) a 4 =
      natAt (pub.words.map (·.val w)) b 4) => rawAt_eq _ a b (by omega) (by omega) h
  refine ⟨hN, hGc, hR16, hd78, hd79, hd89, hPF, hBF, hGU, hGUle, hrmle, hRoom, hSN, hSC, hTC, fOver, fCover,
    fPay, fTf, fCb, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [acctAt, AcctW.mk.injEq]
    refine ⟨?_, hSB', rawE _ _ (by decide) (by decide) hSC'⟩
    rw [hSN', ← hSN]
  · simp only [acctAt, AcctW.mk.injEq]
    exact ⟨hTN', hTB', rawE _ _ (by decide) (by decide) hTC'⟩
  · simp only [acctAt, AcctW.mk.injEq]
    exact ⟨hCN', hCB', rawE _ _ (by decide) (by decide) hCC'⟩
  · simp only [acctAt]
    intro ⟨h1, h2⟩; apply hTne; rw [h1, h2]
  · simp only [acctAt]
    intro ⟨h1, h2, h3⟩; apply hCne
    rw [h1, h2, (rawAt_const w _ (oC' + 5) (by rw [hvl]; decide) _ hk32).2 h3]
    rfl

theorem tmplM_sound (w : Nat → BitVec 64) :
    SlabSoundPub w tmplM (fun pub => pub.vals w) (fun pub => TmplOk (pub.words.map (·.val w))) := by
  unfold tmplM
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w 98) ?_ (fun _ _ => ?_) ?_
  · intro pub s
    exact (Sym.NoPub.bind (tmplBody_noPub pub) fun _ => Sym.NoPub.pure _) s
  · simp only [SlabM.run_bind, SlabM.run_pure]
  · intro pub _
    exact (tmplBody_sound w pub).step fun _ h =>
      SlabSound.pure w pub (P := fun r : WVec 98 => TmplOk (r.words.map (·.val w))) h

/-- **What an accepted template says, on its public words.** -/
theorem tmpl_proved {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : plainTmpl.Sat pubIo w) :
    TmplOk pubIo := by
  obtain ⟨hpub, h⟩ := SlabM.run_sound (tmplM_sound w) hsat
  rw [hpub]; exact h

#assert_std_axioms tmpl_proved

/-! ## From an accepted instance to the block's statement -/

/-- The published reads: the sender's, recipient's and coinbase's words before. -/
def readsOf (vs : List (BitVec 64)) (snd t cb : Address) : List (Key × Val) :=
  [(.acct snd, .acct (acctAt vs oS)), (.acct t, .acct (acctAt vs oT)), (.acct cb, .acct (acctAt vs oC))]

/-- The published writes: the three accounts' words after. -/
def writesOf (vs : List (BitVec 64)) (snd t cb : Address) : List (Key × Val) :=
  [(.acct snd, .acct (acctAt vs oS')), (.acct t, .acct (acctAt vs oT')), (.acct cb, .acct (acctAt vs oC'))]

/-- The common part of `tmplStmt` and `tmplStmt_legacy`: for any transaction type whose
admission (`hadmit`, given the sender's nonce, balance and empty code and the block's gas left)
gives the published sender and the template's effective price. -/
def tmplCore {pubIo : List (BitVec 64)} (ok : TmplOk pubIo)
    {block : BlockContext} {tx : Jaune.Transaction} {snd t : Address} (m : OutW)
    (hfork : CallFork block.fork) (hto : tx.type.to? = some t) (hal : tx.accessList = [])
    (hauth : tx.authorizationList = []) (hblob : TxEnvelope.blobFee block tx = 0)
    (hadmit : ∀ (st : State) (bout : BlockOutput), (st.get snd).nonce = tx.nonce →
      tx.gasLimit * Sym.pubNat pubIo 1 + tx.value ≤ (st.get snd).balance.toNat → (st.get snd).code.size = 0 →
      tx.gasLimit ≤ block.gasLimit - bout.blockGasUsed →
      ∃ a, Transaction.admit block st bout tx m.txs = .ok a ∧ a.sender = snd ∧ a.effectiveGasPrice = price pubIo ∧
        a.intrinsicGas = (Transaction.intrinsicGas block.rules tx 0).1 ∧
        a.calldataFloorGasCost = (Transaction.intrinsicGas block.rules tx 0).2)
    (hval : Sym.pubNat pubIo 0 = tx.value) (hB : Sym.pubNat pubIo 3 = block.baseFeePerGas)
    (hN : Sym.pubNat pubIo 4 = tx.nonce.toNat) (hG : Sym.pubNat pubIo 5 = tx.gasLimit)
    (hs : Sym.pubNat pubIo 7 = snd.toNat) (ht : Sym.pubNat pubIo 8 = t.toNat)
    (hcb : Sym.pubNat pubIo 9 = block.coinbase.toNat) (hBL : natAt pubIo 41 1 = block.gasLimit)
    (hZ : natAt pubIo 42 1 = tx.data.count 0) (hNz : natAt pubIo 43 1 = tx.data.length - tx.data.count 0)
    (hG0 : m.gas = natAt pubIo 40 1) :
    TxStmt X block tx m.txs :=
  let hF := forkFacts hfork
  let P := plainStmt (X := X) (block := block) (tx := tx) snd t m (Sym.pubNat pubIo 6)
    (price pubIo) (acctAt pubIo oS) (acctAt pubIo oT) (acctAt pubIo oC) hF.stateGas hto hauth hblob
    (fun h => by have := pre_small block.fork t h; have := ok.rcpBig; omega)
    (fun h => ok.dst (by rw [hs, ht, h])) (fun h => ok.dsc (by rw [hs, hcb, h]))
    (fun h => ok.dtc (by rw [ht, hcb, h]))
    (fun st bout hc hGb hS => by
      have sN : (st.get snd).nonce.toNat = (acctAt pubIo oS).nonce := congrArg AcctW.nonce hS
      have sB : (st.get snd).balance.toNat = (acctAt pubIo oS).balance := congrArg AcctW.balance hS
      have sC : kec (st.get snd).code.data.toList = (acctAt pubIo oS).code := congrArg AcctW.code hS
      obtain ⟨a, hadm, haS, haP, haI, haF⟩ := hadmit st bout
        (UInt64.toNat_inj.mp (by rw [sN, ok.sNonce, hN]))
        (by rw [sB, ← hG, ← hval]; exact ok.cover)
        (code_size_of_kec (by rw [sC, ok.sCode]) hc)
        (by rw [hGb.gas, hG0, ← hG, ← hBL]; exact ok.room)
      refine ⟨a, hadm, haS, haP, ?_⟩
      rw [haI, haF, intrinsic_plain (rules := block.rules) hF hto hal hauth, ok.gasUsed]
      dsimp only
      omega)
    (fun h => ok.nonceMax (by rw [hN, h]; rfl))
    (by rw [ok.sNonce, hN]) ok.tCode
    (by rw [← hval]; exact ok.tFit) (by rw [← hB]; exact ok.cFit)
    (fun ⟨h1, h2⟩ => ok.tNe (by rw [ok.tAfter, hval]; exact ⟨h1, h2⟩))
    (fun ⟨h1, h2, h3⟩ => ok.cNe (by rw [ok.cAfter, hB]; exact ⟨h1, h2, h3⟩))
  { reads := readsOf pubIo snd t block.coinbase
    writes := writesOf pubIo snd t block.coinbase
    pre := P.pre
    post := P.post
    seen := P.seen
    located := by
      have hw : P.writes = writesOf pubIo snd t block.coinbase := by
        simp only [P, plainStmt, writesOf, ok.sAfter, ok.tAfter, ok.cAfter, hval, hB]
      rw [← hw]
      exact P.located
    run := by
      have hw : P.writes = writesOf pubIo snd t block.coinbase := by
        simp only [P, plainStmt, writesOf, ok.sAfter, ok.tAfter, ok.cAfter, hval, hB]
      rw [← hw]
      exact P.run }

/-- **An accepted plain-transfer instance is the block's statement of an EIP-1559 transfer.** Let
a witness satisfy `plainTmpl` with public words `pubIo`. For every block on Prague's pricing
(Prague, Osaka, BPO1, BPO2) and every EIP-1559 transaction with no access list to `t` whose fields,
sender, call data counts, block base fee, coinbase and gas limit are the published words and whose
signature recovers to the published sender: a `BlockLog.TxStmt` on Jaune's `Transaction.run`
whose reads are the published accounts before (`readsOf`), whose writes are the published
accounts after (`writesOf`), which needs the block output's words `m` (whose gas used is word 40,
`hG0`) and leaves them with the published gas used added and one more receipt.

Who discharges the hypotheses: `hsat` is the proof's verification; `hrec` the signature (the
`sidecar` lane's secp256k1 circuit, `TxSig.recoverSender_sidecar`); `htype`, the call data counts
and the transaction's word equations the block statement's decoding of the transaction it commits
to; the block's word equations its header; `hfork` the block's fork. The reads are made true by the
block's read/write table (`BlockLog.memValid_iff_keys`); `pre` and `hG0` by the statements before it
(`BlockLog.OutStmts`). -/
def tmplStmt {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : plainTmpl.Sat pubIo w)
    {block : BlockContext} {tx : Jaune.Transaction} {snd t : Address} {prio maxFee : Nat} (m : OutW)
    (hfork : callForkB block.fork = true)
    (htype : tx.type = .eip1559 block.chainId prio maxFee (some t) [])
    (hrec : recoverSender block.chainId tx = .ok snd)
    (hval : Sym.pubNat pubIo 0 = tx.value) (hF : Sym.pubNat pubIo 1 = maxFee)
    (hP : Sym.pubNat pubIo 2 = prio) (hB : Sym.pubNat pubIo 3 = block.baseFeePerGas)
    (hN : Sym.pubNat pubIo 4 = tx.nonce.toNat) (hG : Sym.pubNat pubIo 5 = tx.gasLimit)
    (hs : Sym.pubNat pubIo 7 = snd.toNat) (ht : Sym.pubNat pubIo 8 = t.toNat)
    (hcb : Sym.pubNat pubIo 9 = block.coinbase.toNat) (hBL : natAt pubIo 41 1 = block.gasLimit)
    (hZ : natAt pubIo 42 1 = tx.data.count 0) (hNz : natAt pubIo 43 1 = tx.data.length - tx.data.count 0)
    (hG0 : m.gas = natAt pubIo 40 1) :
    TxStmt X block tx m.txs :=
  let ok := tmpl_proved hsat
  have hfork := callFork_of_check hfork
  let hFF := forkFacts hfork
  have hto : tx.type.to? = some t := by rw [htype]; rfl
  have hal : tx.accessList = [] := by unfold Transaction.accessList; rw [htype]; rfl
  have hauth : tx.authorizationList = [] := by unfold Transaction.authorizationList; rw [htype]
  tmplCore ok m hfork hto hal hauth (by unfold TxEnvelope.blobFee; simp [Transaction.isEip4844, htype])
    (fun st bout hn hb hc hblock => by
      have hig := intrinsic_plain (rules := block.rules) hFF hto hal hauth
      have hgu := ok.gasUsed; have hgl := ok.guLe
      rw [hZ, hNz] at hgu; rw [hG] at hgl
      refine ⟨_, TxEnvelope.admit_eip1559 (index := m.txs) hFF.stateGas htype rfl hrec hblock
        (by rw [hig]; dsimp only; omega) (by rw [hig]; dsimp only; omega)
        (fun m hm => by have := maxGas_ge block.fork (callFork_ne hfork) m hm; have := ok.gasCap; omega)
        (fun h => ok.nonceMax (by rw [hN, h]; rfl)) (by rw [← hP, ← hF]; exact ok.prio)
        (by rw [← hB, ← hF]; exact ok.base)
        (by rw [show U256.max.toNat = 2 ^ 256 - 1 by decide, ← hG, ← hF]; have := ok.over; omega)
        hn (by rw [← hF]; exact hb) (.inl hc), rfl, by rw [price, hP, hF, hB], rfl, rfl⟩)
    hval hB hN hG hs ht hcb hBL hZ hNz hG0

/-- **An accepted plain-transfer instance is the block's statement of a legacy transfer.** As
`tmplStmt`, for a legacy transaction at `gasPrice`, published as both the fee cap and the
priority fee. Who discharges `hcid`: the signature circuit, which reads the chain id from `v`;
the rest as for `tmplStmt`. -/
def tmplStmt_legacy {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : plainTmpl.Sat pubIo w)
    {block : BlockContext} {tx : Jaune.Transaction} {snd t : Address} {gasPrice : Nat} (m : OutW)
    (hfork : callForkB block.fork = true)
    (htype : tx.type = .legacy gasPrice (some t))
    (hcid : checkTransactionChainId block tx = .ok ())
    (hrec : recoverSender block.chainId tx = .ok snd)
    (hval : Sym.pubNat pubIo 0 = tx.value) (hF : Sym.pubNat pubIo 1 = gasPrice)
    (hP : Sym.pubNat pubIo 2 = gasPrice) (hB : Sym.pubNat pubIo 3 = block.baseFeePerGas)
    (hN : Sym.pubNat pubIo 4 = tx.nonce.toNat) (hG : Sym.pubNat pubIo 5 = tx.gasLimit)
    (hs : Sym.pubNat pubIo 7 = snd.toNat) (ht : Sym.pubNat pubIo 8 = t.toNat)
    (hcb : Sym.pubNat pubIo 9 = block.coinbase.toNat) (hBL : natAt pubIo 41 1 = block.gasLimit)
    (hZ : natAt pubIo 42 1 = tx.data.count 0) (hNz : natAt pubIo 43 1 = tx.data.length - tx.data.count 0)
    (hG0 : m.gas = natAt pubIo 40 1) :
    TxStmt X block tx m.txs :=
  let ok := tmpl_proved hsat
  have hfork := callFork_of_check hfork
  let hFF := forkFacts hfork
  have hto : tx.type.to? = some t := by rw [htype]; rfl
  have hal : tx.accessList = [] := by unfold Transaction.accessList; rw [htype]; rfl
  have hauth : tx.authorizationList = [] := by unfold Transaction.authorizationList; rw [htype]
  tmplCore ok m hfork hto hal hauth (by unfold TxEnvelope.blobFee; simp [Transaction.isEip4844, htype])
    (fun st bout hn hb hc hblock => by
      have hig := intrinsic_plain (rules := block.rules) hFF hto hal hauth
      have hgu := ok.gasUsed; have hgl := ok.guLe
      rw [hZ, hNz] at hgu; rw [hG] at hgl
      have hbg : block.baseFeePerGas ≤ gasPrice := by rw [← hB, ← hF]; exact ok.base
      refine ⟨_, admit_legacy (index := m.txs) hFF.stateGas htype hcid hrec hblock
        (by rw [hig]; dsimp only; omega) (by rw [hig]; dsimp only; omega)
        (fun m hm => by have := maxGas_ge block.fork (callFork_ne hfork) m hm; have := ok.gasCap; omega)
        (fun h => ok.nonceMax (by rw [hN, h]; rfl)) hbg
        (by rw [show U256.max.toNat = 2 ^ 256 - 1 by decide, ← hG, ← hF]; have := ok.over; omega)
        hn (by rw [← hF]; exact hb) (.inl hc), rfl, ?_, rfl, rfl⟩
      show gasPrice = price pubIo
      rw [price, hP, hF, hB]; omega)
    hval hB hN hG hs ht hcb hBL hZ hNz hG0

theorem tmplStmt_reads {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : plainTmpl.Sat pubIo w)
    {block : BlockContext} {tx : Jaune.Transaction} {snd t : Address} {prio maxFee : Nat} (m : OutW)
    (hfork : callForkB block.fork = true) (htype : tx.type = .eip1559 block.chainId prio maxFee (some t) [])
    (hrec : recoverSender block.chainId tx = .ok snd)
    (hval hF hP hB hN hG hs ht hcb hBL hZ hNz hG0) :
    (tmplStmt (X := X) hsat m hfork htype hrec hval hF hP hB hN hG hs ht hcb hBL hZ hNz hG0).reads =
        readsOf pubIo snd t block.coinbase ∧
      (tmplStmt (X := X) hsat m hfork htype hrec hval hF hP hB hN hG hs ht hcb hBL hZ hNz hG0).writes =
        writesOf pubIo snd t block.coinbase := ⟨rfl, rfl⟩

#assert_std_axioms tmplStmt tmplStmt_legacy tmplStmt_reads

end Dreggference.Evm.TxPlainTmpl
