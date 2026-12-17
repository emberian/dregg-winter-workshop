import PanZk.Passkey.Final
import PanZk.Passkey.ClientDataXorAnd
import PanZk.Passkey.MacLink
import PanZk.Passkey.JointWhirP256
import PanZk.Zkvm.GatesXorAnd
import PanZk.Zkvm.VoleQsRbr
import Dsig.Tactics.StdAxioms

/-! # Composed soundness and HVZK of `ZkPasskeySystem`

Composes all verified pieces of the zero-knowledge WebAuthn passkey proof system
(`crates/panzk-passkey/src/zk_passkey.rs`):

1. **Prefix-folded clientDataJSON automaton (`cdjSuffixCircuit_sound`):** folds the public
   §5.8.1.2 prefix `limitedExpected st.challenge st.originCps` into the initial state of `cdjDfa`
   and checks only the suffix bytes `cdj.drop prefixLen` for any valid WebAuthn origin and any
   shape `1 ≤ prefixLen < cdjLen ≤ cdjMaxLen` (`DfaXorAnd.dfaCircuitPrefixFolded_sound`).
2. **768-bit interface packing (`interfaceBits`, `blocksOf768`, `blocksOf768_inj`):** exact
   big-endian-byte to LSB-first-bit packing of `(qx, qy, e)` matching `vole.rs`, `mac.rs`, and
   `dsig-sidecar`'s `mac_link.rs`, proved injective from the 6 `GF(2^128)` MAC blocks back to `(beNat qx, beNat qy,
   beNat e)`.
3. **Deterministic composed soundness (`zk_passkey_sound`):** connects the lowered Pancake glue
   (`GatesXorAnd.lowerSat`, `Final.passkey_run_eq_runF`, `Gates.binary_mexec`, `GlueSound`),
   the 3× SHA-256 calls, the prefix-folded `cdjSuffixCircuit`, the ES256 template decoder
   (`Cose.es256Key_iff`), the 768-bit MAC-link equality `X_vole = X_fp`, and P-256 ECDSA
   soundness (`ecdsaP256Verify (beNat qx, beNat qy) (beNat e) r s = true`, the conclusion of
   `p256Ecdsa_sound` / `p256EcdsaA_sound`) to conclude `Passkey.Relation st`.
4. **Composed round-by-round soundness (`zk_passkey_rbr_sound`, `zk_passkey_rbr_sound_qromS`):**
   takes the deployed parameter set `zp : ZkPasskeyParams` (`deployedQromS`, feeding
   `VoleQsRbr.qromS` with `B = 265` and `MacLink.REPS = 3`, `128` directly as inputs!) and proves
   that whenever `¬ Relation st`, every round's error is at most `2^-zp.vole.B`:
   - Round 1 (KOS consistency on `BinExt320` via `voleHashExt`): `≤ |keys| / 2^B`;
   - Either the binary VOLE half fails some constraint (`χ` round `≤ |BinExt320| / 2^B` and
     `Δ`-grinding round `≤ 2^(nΔ + w) / 2^B` via `embBinExt320`),
   - Or the 768-bit interface disagrees (`X_vole ≠ X_fp`), in which case at most
     `|F_mac|^{3 * 5}` of `|F_mac|^{3 * 6}` challenge tuples (`2^-384 ≤ 2^-B`) agree across the 3
     independent `GF(2^128)` MAC repetitions (`MacLink.mac_reps_sound`).
5. **Interface MAC joint HVZK (`zk_passkey_mac_hvzk`):** instantiates `MacLink.mac_reps_hiding` and
   `mac_reps_hiding_count` for the 3-mask tuple over the 6 interface blocks. -/

namespace PanZk.Passkey.ZkPasskeySound

open PanZk.Pancake PanZk.Compile PanZk.Zkvm PanZk.Zkvm.XorAnd PanZk.Zkvm.GatesXorAnd
open PanZk.Zkvm.BinaryCircuit PanZk.Zkvm.VoleQs PanZk.Zkvm.VoleQsRbr PanZk.Zkvm.BinExtVole
open PanZk.Passkey PanZk.Passkey.DfaXorAnd PanZk.Passkey.ClientDataDfa PanZk.Passkey.ClientDataXorAnd
open PanZk.Passkey.MacLink
open PanZk.Passkey.JointWhirP256
open Dsig.Piop (CommRingOps LawfulIntegralDomain)
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.Whir (budget qromEnvelope logQueryBudget targetBits)
open Dsig.Automata (FinDfa finDfaAccepts finDfaRunFrom)
open Dsig.Compiler.RegionDescriptor
open Dsig.Emit.P256 (ecdsaP256Verify)
open Dsig.BinField

set_option autoImplicit false
set_option exponentiation.threshold 512

/-! ## 1. Prefix-folded clientDataJSON suffix circuit -/

/-- The prefix-folded `cdjDfa` XOR-AND circuit over only the `cdjLen - pfx.length` suffix bytes,
starting from the deterministic state reached after reading the public prefix `pfx`. -/
def cdjSuffixCircuit (pfx : List UInt8) (cdjLen : Nat) : XorAnd.Circuit :=
  dfaCircuitFrom cdjDfa sink (finDfaRunFrom cdjDfa cdjDfa.init (pfx.map UInt8.toNat))
    (cdjLen - pfx.length) (cdjMaxLen - cdjLen)

/-- If the prefix-folded suffix circuit holds on the suffix bytes `cdj.drop pfx.length` and outputs
`true`, then `dfaAnswer cdj = true` (the full `cdjMaxLen`-symbol `cdjDfa` accepts `cdj` padded with zeros). -/
theorem dfaAnswer_of_cdjSuffixCircuit (pfx cdj : List UInt8) (cdjLen : Nat) (w : Nat → Bool)
    (hcdjLen : cdj.length = cdjLen) (htake : cdj.take pfx.length = pfx)
    (hsat : Sat (cdjSuffixCircuit pfx cdjLen) w)
    (hout : ∀ o ∈ (cdjSuffixCircuit pfx cdjLen).outputs, o.val w = true)
    (hw : ∀ i (hi : i < cdj.length - pfx.length), ∀ j < 8,
      w (8 * i + j) = ((cdj.drop pfx.length)[i]'(by simp; omega)).toNat.testBit j) :
    dfaAnswer cdj = true := by
  subst hcdjLen
  have hacc := dfaCircuitPrefixFolded_sound cdjDfa sink pfx (cdj.length - pfx.length)
    (cdjMaxLen - cdj.length) cdjDfa_wf rfl sink_absorbs w hsat hout
  have hdropLen : (cdj.drop pfx.length).length = cdj.length - pfx.length := by simp
  have hbytes : (byteForms (cdj.length - pfx.length)).map (bitsVal w) =
      (cdj.drop pfx.length).map UInt8.toNat := by
    rw [← hdropLen]
    exact byteForms_bytes w (cdj.drop pfx.length) fun i hi j hj => hw i (by simpa using hi) j hj
  have hjoin : pfx ++ cdj.drop pfx.length = cdj := by
    have htd := List.take_append_drop pfx.length cdj
    rw [htake] at htd
    exact htd
  rw [hbytes, ← List.map_append, hjoin] at hacc
  exact hacc

/-- **Prefix-folded `clientDataJSON` soundness for arbitrary valid origin and shape
`1 ≤ prefixLen < cdjLen ≤ cdjMaxLen`.** -/
theorem cdjSuffixCircuit_sound (st : Statement) (cdj : List UInt8) (w : Nat → Bool)
    (hpre1 : 1 ≤ (limitedExpected st.challenge st.originCps).length)
    (hlt : (limitedExpected st.challenge st.originCps).length < cdj.length)
    (hleMax : cdj.length ≤ cdjMaxLen)
    (htake : cdj.take (limitedExpected st.challenge st.originCps).length =
      limitedExpected st.challenge st.originCps)
    (hnext : cdj[(limitedExpected st.challenge st.originCps).length]? = some 0x7D ∨
      cdj[(limitedExpected st.challenge st.originCps).length]? = some 0x2C)
    (hlast : cdj.getLast? ≠ some 0)
    (hsat : Sat (cdjSuffixCircuit (limitedExpected st.challenge st.originCps) cdj.length) w)
    (hout : ∀ o ∈ (cdjSuffixCircuit (limitedExpected st.challenge st.originCps) cdj.length).outputs,
      o.val w = true)
    (hw : ∀ i (hi : i < cdj.length - (limitedExpected st.challenge st.originCps).length), ∀ j < 8,
      w (8 * i + j) = ((cdj.drop (limitedExpected st.challenge st.originCps).length)[i]'(by simp; omega)).toNat.testBit j) :
    clientDataOk cdj st.challenge st.originCps = true := by
  have _ := hpre1; have _ := hlt; have _ := hleMax
  have hacc := dfaAnswer_of_cdjSuffixCircuit (limitedExpected st.challenge st.originCps) cdj cdj.length w
    rfl htake hsat hout hw
  have hlim : limitedVerify cdj st.challenge st.originCps = true := by
    unfold limitedVerify
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨htake, hnext⟩
  exact cdjDfa_sound cdj st.challenge st.originCps (cdjMaxLen - cdj.length) hacc hlast
    (Statement.originCps_scalar st) hlim

/-! ## 2. 768-bit interface packing (`(qx, qy, e)` ↔ 6 `GF(2^128)` blocks) -/

/-- Big-endian bytes unpacked LSB-first into `8 * bs.length` bits, matching
`VoleSystem::instance`, `mac::shared_bits`, and `dsig_sidecar::mac_link::shared_bits`. -/
def beBytesToLsbBits (bs : List UInt8) : List Bool :=
  (List.range (8 * bs.length)).map fun k =>
    (bs.getD (bs.length - 1 - k / 8) 0).toNat.testBit (k % 8)

theorem length_beBytesToLsbBits (bs : List UInt8) : (beBytesToLsbBits bs).length = 8 * bs.length := by
  simp [beBytesToLsbBits]

/-- The 768 shared interface bits `(qx, qy, e)` (`256 + 256 + 256`, each LSB-first from its
big-endian 32-byte encoding). -/
def interfaceBits (qxBytes qyBytes eBytes : List UInt8) : List Bool :=
  beBytesToLsbBits qxBytes ++ beBytesToLsbBits qyBytes ++ beBytesToLsbBits eBytes

theorem length_interfaceBits (qx qy e : List UInt8) (hx : qx.length = 32) (hy : qy.length = 32)
    (he : e.length = 32) : (interfaceBits qx qy e).length = 768 := by
  simp [interfaceBits, length_beBytesToLsbBits, hx, hy, he]

theorem beBytesToLsbBits_inj (a b : List UInt8) (ha : a.length = 32) (hb : b.length = 32)
    (h : beBytesToLsbBits a = beBytesToLsbBits b) : a = b := by
  apply List.ext_getElem (by omega)
  intro i h1 h2
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8
  · let k := 8 * (31 - i) + j
    have hk : k < 8 * a.length := by omega
    have hget := List.getElem_of_eq h (by simpa [length_beBytesToLsbBits] using hk)
    simp only [beBytesToLsbBits, List.getElem_map, List.getElem_range, ha, hb,
      show k / 8 = 31 - i by omega, show k % 8 = j by omega,
      show 32 - 1 - (31 - i) = i by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.getD_some] at hget
    exact hget
  · have hpow : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)
    have hta := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show (a[i]'h1).toNat < 2 ^ 8 from UInt8.toNat_lt _) hpow)
    have htb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show (b[i]'h2).toNat < 2 ^ 8 from UInt8.toNat_lt _) hpow)
    rw [hta, htb]

theorem interfaceBits_inj (qx1 qy1 e1 qx2 qy2 e2 : List UInt8)
    (hx1 : qx1.length = 32) (hy1 : qy1.length = 32) (he1 : e1.length = 32)
    (hx2 : qx2.length = 32) (hy2 : qy2.length = 32) (he2 : e2.length = 32)
    (h : interfaceBits qx1 qy1 e1 = interfaceBits qx2 qy2 e2) :
    qx1 = qx2 ∧ qy1 = qy2 ∧ e1 = e2 := by
  unfold interfaceBits at h
  have hlen12 : (beBytesToLsbBits qx1 ++ beBytesToLsbBits qy1).length =
      (beBytesToLsbBits qx2 ++ beBytesToLsbBits qy2).length := by
    simp [length_beBytesToLsbBits, hx1, hy1, hx2, hy2]
  have hpair := List.append_inj h hlen12
  have hlen1 : (beBytesToLsbBits qx1).length = (beBytesToLsbBits qx2).length := by
    simp [length_beBytesToLsbBits, hx1, hx2]
  have hxy := List.append_inj hpair.1 hlen1
  exact ⟨beBytesToLsbBits_inj qx1 qx2 hx1 hx2 hxy.1,
    beBytesToLsbBits_inj qy1 qy2 hy1 hy2 hxy.2,
    beBytesToLsbBits_inj e1 e2 he1 he2 hpair.2⟩

/-- Pack 768 interface bits into `BLOCKS = 6` elements of the MAC field `F` (`GF(2^128)`),
block `j` taking bits `128 j .. 128 j + 127`. -/
def blocksOf768 {F : Type} (pack128 : (Nat → Bool) → F) (bits : List Bool) : List F :=
  (List.range MacLink.BLOCKS).map fun j => pack128 fun k => bits.getD (128 * j + k) false

theorem length_blocksOf768 {F : Type} (pack128 : (Nat → Bool) → F) (bits : List Bool) :
    (blocksOf768 pack128 bits).length = MacLink.BLOCKS := by
  simp [blocksOf768]

/-- Injectivity from the 6 MAC blocks back to the 768 interface bits (and hence to `(qx, qy, e)`). -/
theorem blocksOf768_inj {F : Type} (pack128 : (Nat → Bool) → F)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (bs1 bs2 : List Bool) (h1 : bs1.length = 768) (h2 : bs2.length = 768)
    (heq : blocksOf768 pack128 bs1 = blocksOf768 pack128 bs2) : bs1 = bs2 := by
  apply List.ext_getElem (by omega)
  intro idx hi1 hi2
  have hj : idx / 128 < MacLink.BLOCKS := by simp [MacLink.BLOCKS]; omega
  have hk : idx % 128 < 128 := Nat.mod_lt _ (by decide)
  have hblk := List.getElem_of_eq heq (by simpa [length_blocksOf768] using hj)
  simp only [blocksOf768, List.getElem_map, List.getElem_range] at hblk
  have hbit := hpack _ _ hblk (idx % 128) hk
  rw [show 128 * (idx / 128) + idx % 128 = idx by omega,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hbit
  exact hbit

/-! ## 3. Deployed parameters (`qromS`, `B = 265`, `REPS = 3`, `GF(2^128)`) -/

/-- Composed zero-knowledge passkey parameter set: VOLE-in-the-head parameters together with
the MAC link's repetition count and field bit-width. -/
structure ZkPasskeyParams where
  vole : VoleQsRbr.Params
  macReps : Nat
  macFieldBits : Nat

/-- Parameter check matching Rust `Params::check_linked(128 * mac::REPS)` and `BinExt320`. -/
def ZkPasskeyParams.ok (zp : ZkPasskeyParams) : Bool :=
  zp.vole.ok && decide (zp.vole.fieldBits = 320) &&
    decide (zp.vole.B ≤ zp.macFieldBits * zp.macReps)

/-- The deployed post-quantum zero-knowledge passkey parameter set (`qrom-s`, `B = 265`,
`3` repetitions over `GF(2^128)` giving `2^-384 ≤ 2^-265`). -/
def deployedQromS : ZkPasskeyParams := ⟨VoleQsRbr.qromS, MacLink.REPS, 128⟩

theorem deployedQromS_ok : deployedQromS.ok = true := by decide

/-- Negative check: `2` MAC repetitions over `GF(2^128)` (`256` bits) fail `qromS` (`B = 265`). -/
theorem deployed_two_rep_mac_not_ok : (⟨VoleQsRbr.qromS, 2, 128⟩ : ZkPasskeyParams).ok = false := by
  decide

theorem ZkPasskeyParams.ok_vole {zp : ZkPasskeyParams} (h : zp.ok = true) : zp.vole.ok = true := by
  simp only [ZkPasskeyParams.ok, Bool.and_eq_true] at h; exact h.1.1

theorem ZkPasskeyParams.ok_fieldBits {zp : ZkPasskeyParams} (h : zp.ok = true) :
    zp.vole.fieldBits = 320 := by
  simp only [ZkPasskeyParams.ok, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

theorem ZkPasskeyParams.ok_mac {zp : ZkPasskeyParams} (h : zp.ok = true) :
    zp.vole.B ≤ zp.macFieldBits * zp.macReps := by
  simp only [ZkPasskeyParams.ok, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

/-! ## 4. Binary half and prime-field half predicates -/

/-- Binary-half answer predicate for call 3 (`CALL_P256`): the binary half does NOT verify any
ECDSA signature; it only pins the 13 ES256 template bytes (`es256Template qxVole qyVole`) and
commits the 768 interface bits `(qxVole, qyVole, eVole)` into the MAC link. -/
def binaryP256Interface (qxVole qyVole eVole : List UInt8) (cose e : List UInt8) : Bool :=
  decide (cose = es256Template qxVole qyVole ∧ e = eVole)

/-- Binary-half answer predicate for call 4 (`CALL_JSON`): binds the bytes read by the JSON call
to the exact `clientDataJSON` bytes extracted from `mem`. -/
def binaryJsonInterface (sh : Shape) (mem : List Pancake.Word) (cdj : List UInt8) : Bool :=
  decide (cdj = GlueSound.cdjBytes sh mem)

/-- **The binary VOLE half holds** for statement `st`, shape `sh` (`1 ≤ prefixLen < cdjLen ≤ cdjMaxLen`),
lowered Pancake glue witness `wGlue`, prefix-folded suffix DFA witness `wDfa`, and committed
interface bytes `(qxVole, qyVole, eVole)`:
- the lowered XOR-AND glue circuit is satisfied (`GatesXorAnd.lower`), with `inputVars sh st base
  resp` and `ok = 1` on its input rows, and `ok = 1`, `result = 0` on its output rows;
- the two-end handlers (`Final.runF`) accept the 3× SHA-256 calls, the binary P-256 interface
  pinning (`binaryP256Interface qxVole qyVole eVole`), and the prefix-folded suffix DFA
  (`cdjSuffixCircuit`) on `cdj.drop sh.prefixLen`. -/
structure BinaryHalfHolds (sh : Shape) (st : Statement) (base : Pancake.Word) (mem : List Pancake.Word)
    (resp : List Pancake.Word) (k : Nat) (wGlue wDfa : Nat → Bool)
    (qxVole qyVole eVole : List UInt8) : Prop where
  hpre : sh.prefixLen = (limitedExpected st.challenge st.originCps).length
  hpre1 : 1 ≤ sh.prefixLen
  hlt : sh.prefixLen < sh.cdjLen
  hleMax : sh.cdjLen ≤ cdjMaxLen
  hrpLen : st.rpId.length < 2 ^ 61
  hmem : mem.length = sh.cellsUsed
  hbase : base.toNat % (8 * 2 ^ k) = 0
  hk : sh.cellsUsed ≤ 2 ^ k
  hfit : base.toNat + 8 * 2 ^ k ≤ 2 ^ 64
  hresp : resp.length = sh.nResp
  hqxLen : qxVole.length = 32
  hqyLen : qyVole.length = 32
  heLen : eVole.length = 32
  hglueSat : Sat (GatesXorAnd.lower (rows (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program))))
    (64 * nPorts (sh.layout 0))) wGlue
  hokIn : decodeWords wGlue 0 (nPorts (sh.layout 0)) (okPort (sh.layout 0)) = 1
  hin : (decodeState (sh.layout 0) (decodeWords wGlue 0 (nPorts (sh.layout 0)))).vars =
    inputVars sh st base resp
  hokOut : outputWords wGlue (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program))).length
    (nPorts (sh.layout 0)) (okPort (sh.layout 0)) = 1
  hres : (decodeState (sh.layout 0) (outputWords wGlue
    (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program))).length
    (nPorts (sh.layout 0)))).vars.getD Shape.vResult 1 = 0
  hcdjTake : (GlueSound.cdjBytes sh mem).take sh.prefixLen = limitedExpected st.challenge st.originCps
  hdfaSat : Sat (cdjSuffixCircuit (limitedExpected st.challenge st.originCps) sh.cdjLen) wDfa
  hdfaOut : ∀ o ∈ (cdjSuffixCircuit (limitedExpected st.challenge st.originCps) sh.cdjLen).outputs,
    o.val wDfa = true
  hdfaWires : ∀ i (hi : i < (GlueSound.cdjBytes sh mem).length - sh.prefixLen), ∀ j < 8,
    wDfa (8 * i + j) = (((GlueSound.cdjBytes sh mem).drop sh.prefixLen)[i]'(by simp; omega)).toNat.testBit j
  hhandlers : (runF (calls sh (binaryP256Interface qxVole qyVole eVole) (binaryJsonInterface sh mem)) base
    (decodeState (sh.layout 0) (decodeWords wGlue 0 (nPorts (sh.layout 0))))
    (decodeState (sh.layout 0) (outputWords wGlue
      (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program))).length (nPorts (sh.layout 0))))
    sh.program (mem, true)).2 = true

/-- **The prime-field P-256 half holds** (`p256Ecdsa_sound` / `p256EcdsaA_sound` conclusion):
committed 32-byte `(qxFp, qyFp, eFp)` and secret signature `(r, s)` satisfy FIPS 186-5 P-256
ECDSA verification. -/
structure PrimeHalfHolds (qxFp qyFp eFp : List UInt8) (r s : Nat) : Prop where
  hqxLen : qxFp.length = 32
  hqyLen : qyFp.length = 32
  heLen : eFp.length = 32
  hecdsa : ecdsaP256Verify (beNat qxFp, beNat qyFp) (beNat eFp) r s = true

/-! ## 5. Composed `ZkPasskeySystem` soundness (`zk_passkey_sound`) -/

/-- Parameterized `Chain.passkey_sound` for arbitrary sound call predicates `(p256Ok, jsonOk)`. -/
private theorem passkey_sound_for (sh : Shape) (st : Statement) (base : Pancake.Word)
    (mem : List Pancake.Word) (e : MSt) (resp : List Pancake.Word) (k : Nat)
    (p256Ok : List UInt8 → List UInt8 → Bool) (jsonOk : List UInt8 → Bool)
    (hpre : sh.prefixLen = (limitedExpected st.challenge st.originCps).length)
    (hlt : sh.prefixLen < sh.cdjLen) (hlens : st.rpId.length < 2 ^ 61 ∧ sh.cdjLen < 2 ^ 61)
    (hmem : mem.length = sh.cellsUsed)
    (hbase : base.toNat % (8 * 2 ^ k) = 0) (hk : sh.cellsUsed ≤ 2 ^ k)
    (hfit : base.toNat + 8 * 2 ^ k ≤ 2 ^ 64)
    (hvars : e.vars = inputVars sh st base resp) (hresp : resp.length = sh.nResp)
    (hhandlers : (run (calls sh p256Ok jsonOk) { nvars := sh.nvars, ncells := sh.cellsUsed, base := base }
      sh.program e (mem, true)).2.2 = true)
    (hok : (mexec (extLayout { nvars := sh.nvars, ncells := sh.cellsUsed, base := base })
      (externalize sh.program) true e).ok = true)
    (hres : (mexec (extLayout { nvars := sh.nvars, ncells := sh.cellsUsed, base := base })
      (externalize sh.program) true e).vars.getD Shape.vResult 1 = 0)
    (hp256 : ∀ cose e, p256Ok cose e = true →
      ∃ q r s, es256Key cose = some q ∧ ecdsaP256Verify q (beNat e) r s = true)
    (hjson : ∀ cdj, jsonOk cdj = true → cdj.getLast? ≠ some 0 →
      limitedVerify cdj st.challenge st.originCps = true →
      clientDataOk cdj st.challenge st.originCps = true) :
    Relation st := by
  let L : Layout := { nvars := sh.nvars, ncells := sh.cellsUsed, base := base }
  have hrun := run_sound (calls sh p256Ok jsonOk) L sh.program (program_wf sh) e mem hhandlers
  rw [run_ext] at hrun
  refine GlueSound.glue_relation sh st base mem (setMem e mem) resp k p256Ok jsonOk
    hpre hlt hlens hmem hbase hk hfit (by simp [hvars]) hresp rfl hp256 hjson ?_
  rw [hrun, setMem_ok, setMem_vars]
  exact ⟨hok, hres⟩

/-- Generalized `Final.passkey_sound_final` for arbitrary sound call predicates `(p256Ok, jsonOk)`
and lowered XOR-AND glue (`GatesXorAnd.lower`), keeping `sh.program` completely opaque to the kernel. -/
private theorem passkey_sound_xorand_for (sh : Shape) (st : Statement) (base : Pancake.Word)
    (mem : List Pancake.Word) (resp : List Pancake.Word) (k : Nat) (wGlue : Nat → Bool)
    (p256Ok : List UInt8 → List UInt8 → Bool) (jsonOk : List UInt8 → Bool)
    (hpre : sh.prefixLen = (limitedExpected st.challenge st.originCps).length)
    (hlt : sh.prefixLen < sh.cdjLen) (hlens : st.rpId.length < 2 ^ 61 ∧ sh.cdjLen < 2 ^ 61)
    (hmem : mem.length = sh.cellsUsed)
    (hbase : base.toNat % (8 * 2 ^ k) = 0) (hk : sh.cellsUsed ≤ 2 ^ k)
    (hfit : base.toNat + 8 * 2 ^ k ≤ 2 ^ 64)
    (hresp : resp.length = sh.nResp)
    (hglueSat : Sat (GatesXorAnd.lower (rows (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program))))
      (64 * nPorts (sh.layout 0))) wGlue)
    (hokIn : decodeWords wGlue 0 (nPorts (sh.layout 0)) (okPort (sh.layout 0)) = 1)
    (hin : (decodeState (sh.layout 0) (decodeWords wGlue 0 (nPorts (sh.layout 0)))).vars =
      inputVars sh st base resp)
    (hokOut : outputWords wGlue (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program))).length
      (nPorts (sh.layout 0)) (okPort (sh.layout 0)) = 1)
    (hres : (decodeState (sh.layout 0) (outputWords wGlue
      (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program))).length
      (nPorts (sh.layout 0)))).vars.getD Shape.vResult 1 = 0)
    (hhandlers : (runF (calls sh p256Ok jsonOk) base
      (decodeState (sh.layout 0) (decodeWords wGlue 0 (nPorts (sh.layout 0))))
      (decodeState (sh.layout 0) (outputWords wGlue
        (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program))).length (nPorts (sh.layout 0))))
      sh.program (mem, true)).2 = true)
    (hp256 : ∀ cose e, p256Ok cose e = true →
      ∃ q r s, es256Key cose = some q ∧ ecdsaP256Verify q (beNat e) r s = true)
    (hjson : ∀ cdj, jsonOk cdj = true → cdj.getLast? ≠ some 0 →
      limitedVerify cdj st.challenge st.originCps = true →
      clientDataOk cdj st.challenge st.originCps = true) :
    Relation st := by
  have hrowSat := GatesXorAnd.lowerSat _ _ wGlue hglueSat
  let L0 := sh.layout 0
  let L : Layout := { nvars := sh.nvars, ncells := sh.cellsUsed, base := base }
  let sIn := decodeState L0 (decodeWords wGlue 0 (nPorts L0))
  obtain ⟨hwf, hb⟩ := externalize_wf sh L0 rfl
  obtain ⟨hvars, hokOutM⟩ := binary_mexec L0 (externalize sh.program) hwf hb wGlue _ _ hrowSat hokIn
  have hfree : MemFree (externalize sh.program) := seqAll_ext_memFree sh.program (program_wf sh)
  have hmove := mexec_memFree L0 (extLayout L) (externalize sh.program) hfree true sIn sIn.mem
  rw [setMem_self] at hmove
  have hfinal : (run (calls sh p256Ok jsonOk) L sh.program sIn (mem, true)).1.vars =
      (decodeState L0 (outputWords wGlue (regionGatesBit (fragRegion L0 (externalize sh.program))).length
        (nPorts L0))).vars := by
    rw [run_ext, show seqAll (sh.program.map Step.ext) = externalize sh.program from rfl, hmove,
      setMem_vars, hvars]
  refine passkey_sound_for sh st base mem sIn resp k p256Ok jsonOk
    hpre hlt hlens hmem hbase hk hfit hin hresp ?_ ?_ ?_ hp256 hjson
  · rw [passkey_run_eq_runF sh (calls sh p256Ok jsonOk) L sIn (mem, true)]
    rw [runF_congr _ _ _ _ _ hfinal]
    exact hhandlers
  · rw [hmove, setMem_ok]; exact hokOutM hokOut
  · rw [hmove, setMem_vars, ← hvars]; exact hres

/-- **Composed `ZkPasskeySystem` soundness.**
Given:
1. the binary VOLE half (`BinaryHalfHolds`: lowered Pancake glue + 3× SHA-256 + prefix-folded
   `cdjSuffixCircuit` for arbitrary valid origin and `1 ≤ prefixLen < cdjLen ≤ cdjMaxLen` + ES256
   template pinning),
2. the prime-field P-256 half (`PrimeHalfHolds`: `ecdsaP256Verify (beNat qxFp, beNat qyFp) (beNat eFp) r s = true`),
3. the 768-bit interface MAC link equality (`blocksOf768 pack128 X_vole = blocksOf768 pack128 X_fp`),

concludes `Passkey.Relation st`! -/
theorem zk_passkey_sound {Fmac : Type} (pack128 : (Nat → Bool) → Fmac)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (sh : Shape) (st : Statement) (base : Pancake.Word) (mem : List Pancake.Word)
    (resp : List Pancake.Word) (k : Nat) (wGlue wDfa : Nat → Bool)
    (qxVole qyVole eVole qxFp qyFp eFp : List UInt8) (r s : Nat)
    (hbin : BinaryHalfHolds sh st base mem resp k wGlue wDfa qxVole qyVole eVole)
    (hfp : PrimeHalfHolds qxFp qyFp eFp r s)
    (hlink : blocksOf768 pack128 (interfaceBits qxVole qyVole eVole) =
      blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) :
    Relation st := by
  have hbits : interfaceBits qxVole qyVole eVole = interfaceBits qxFp qyFp eFp :=
    blocksOf768_inj pack128 hpack _ _
      (length_interfaceBits qxVole qyVole eVole hbin.hqxLen hbin.hqyLen hbin.heLen)
      (length_interfaceBits qxFp qyFp eFp hfp.hqxLen hfp.hqyLen hfp.heLen)
      hlink
  obtain ⟨hqxEq, hqyEq, heEq⟩ := interfaceBits_inj qxVole qyVole eVole qxFp qyFp eFp
    hbin.hqxLen hbin.hqyLen hbin.heLen hfp.hqxLen hfp.hqyLen hfp.heLen hbits
  have hcdjLen : (GlueSound.cdjBytes sh mem).length = sh.cdjLen :=
    GlueSound.length_cdj sh mem hbin.hmem
  have hMaxLt : cdjMaxLen < 2 ^ 61 := by decide
  have hlens : st.rpId.length < 2 ^ 61 ∧ sh.cdjLen < 2 ^ 61 :=
    ⟨hbin.hrpLen, Nat.lt_of_le_of_lt hbin.hleMax hMaxLt⟩
  refine passkey_sound_xorand_for sh st base mem resp k wGlue
    (binaryP256Interface qxVole qyVole eVole) (binaryJsonInterface sh mem)
    hbin.hpre hbin.hlt hlens hbin.hmem hbin.hbase hbin.hk hbin.hfit hbin.hresp
    hbin.hglueSat hbin.hokIn hbin.hin hbin.hokOut hbin.hres hbin.hhandlers ?_ ?_
  · intro cose ee hok
    simp only [binaryP256Interface, decide_eq_true_eq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    have hk : es256Key (es256Template qxVole qyVole) = some (beNat qxVole, beNat qyVole) :=
      (es256Key_iff (es256Template qxVole qyVole) (beNat qxVole) (beNat qyVole)).mpr
        ⟨qxVole, qyVole, hbin.hqxLen, hbin.hqyLen, rfl, rfl, rfl⟩
    refine ⟨(beNat qxVole, beNat qyVole), r, s, hk, ?_⟩
    rw [hqxEq, hqyEq, heEq]
    exact hfp.hecdsa
  · intro cdj hok hlast hlim
    simp only [binaryJsonInterface, decide_eq_true_eq] at hok
    subst hok
    have htake' : (GlueSound.cdjBytes sh mem).take (limitedExpected st.challenge st.originCps).length =
        limitedExpected st.challenge st.originCps := hbin.hpre ▸ hbin.hcdjTake
    have hw' : ∀ i (hi : i < (GlueSound.cdjBytes sh mem).length - (limitedExpected st.challenge st.originCps).length),
        ∀ j < 8, wDfa (8 * i + j) =
          (((GlueSound.cdjBytes sh mem).drop (limitedExpected st.challenge st.originCps).length)[i]'(by simp; omega)).toNat.testBit j :=
      hbin.hpre ▸ hbin.hdfaWires
    have hacc := dfaAnswer_of_cdjSuffixCircuit (limitedExpected st.challenge st.originCps)
      (GlueSound.cdjBytes sh mem) sh.cdjLen wDfa hcdjLen htake' hbin.hdfaSat hbin.hdfaOut hw'
    exact cdjDfa_sound _ st.challenge st.originCps (cdjMaxLen - (GlueSound.cdjBytes sh mem).length)
      hacc hlast (Statement.originCps_scalar st) hlim

/-! ## 6. Composed round-by-round soundness with deployed `qromS` parameters -/

open Classical in
/-- **Composed `ZkPasskeySystem` round-by-round soundness (`zk_passkey_rbr_sound`).**
Takes the deployed parameter set `zp : ZkPasskeyParams` (`zp.ok = true`, e.g. `deployedQromS` with
`VoleQsRbr.qromS`, `B = 265`, `REPS = 3`, `GF(2^128)`) directly as an input parameter!

For any statement `st` that has NO valid WebAuthn assertion (`¬ Relation st`), any ordered binary
VOLE circuit `(C, claims)` whose satisfaction implies `BinaryHalfHolds`, any prime-field P-256
witness satisfying `PrimeHalfHolds`, and masks fixed before the MAC challenge:
1. **Round 1 (VOLE KOS consistency over `BinExt320` via `voleHashExt`):** at most
   `|keys| / 2^{zp.vole.B}` keys in `voleHashKeys blocks zp.vole.r` are bad;
2. **Binary-half / MAC-link dichotomy:** EITHER
   - **(a) Binary VOLE fails:** there exists a failing constraint `j` in `constraints C claims`,
     so in Round 2 (`χ` over `BinExt320.elems`) at most `|BinExt320| / 2^{zp.vole.B}` values of
     `χ_j` cancel the batched defect, AND in Round 3 (`Δ` with grinding) whenever the batched
     defect is nonzero, at most `2^{nΔ + w} / 2^{zp.vole.B}` third challenges accept (with
     `embBinExt320`, zero unproved field/embedding hypotheses); OR
   - **(b) Interface mismatch (`X_vole ≠ X_fp`):** in the MAC link round (`zp.macReps` independent
     challenges over `Fmac^6`), at most `|Fmac|^{zp.macReps * 5}` of `|Fmac|^{zp.macReps * 6}`
     challenge tuples agree, i.e., `accepted.length * 2^{zp.vole.B} ≤ total`! -/
theorem zk_passkey_rbr_sound {Fmac : Type} [Lean.Grind.Field Fmac] [Lean.Grind.IsCharP Fmac 2]
    [DecidableEq Fmac]
    (zp : ZkPasskeyParams) (hzp : zp.ok = true)
    (univMac : List Fmac) (hndMac : univMac.Nodup)
    (hcardMac : univMac.length = 2 ^ zp.macFieldBits)
    (pack128 : (Nat → Bool) → Fmac)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (st : Statement) (hno : ¬ Relation st)
    (C : XorAnd.Circuit) (hord : Ordered C.inputs C.rows) (claims : List (Lin × Bool))
    (q0 : BinExt320 → Nat → BinExt320) (v0 : Nat → BinExt320) (w0 : Nat → Bool)
    (qstar : BinExt320 → BinExt320) (vstar ustar : BinExt320)
    (hcorr : ∀ Δ j, j ∉ derivedOuts C.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ)
    (sh : Shape) (base : Pancake.Word) (mem : List Pancake.Word) (resp : List Pancake.Word) (k : Nat)
    (wGlue wDfa : Nat → Bool) (qxVole qyVole eVole qxFp qyFp eFp : List UInt8) (r s : Nat)
    (hbinExtract : Sat C (bits C.rows w0) → (∀ cl ∈ claims, cl.1.val (bits C.rows w0) = cl.2) →
      BinaryHalfHolds sh st base mem resp k wGlue wDfa qxVole qyVole eVole)
    (hfp : PrimeHalfHolds qxFp qyFp eFp r s)
    (bsVole bsFp : List Fmac) (hbV : bsVole.length = zp.macReps) (hbF : bsFp.length = zp.macReps) :
    -- 1. Round 1 (KOS consistency over `BinExt320` + `voleHashExt`)
    (∀ (blocks : Nat) (S : List (BinExt320 × (Nat → BinExt320))),
      S.length ≤ 2 ^ zp.vole.nΔ →
      (∀ a ∈ S, ∀ i, 320 * (blocks + zp.vole.r) ≤ i → a.2 i = 0) →
      ((voleHashKeys blocks zp.vole.r).filter fun α =>
        decide (Bad (voleHashExt blocks zp.vole.r α) S)).length * 2 ^ zp.vole.B ≤
        (voleHashKeys blocks zp.vole.r).length) ∧
    -- 2. Either the binary VOLE fails (Rounds 2 & 3 bounded by `2^-B`), or the MAC link fails (≤ `2^-B`)
    ((∃ j,
        (∀ χ : Nat → BinExt320,
          (BinExt320.elems.filter fun x =>
            decide (bsum (upd χ j x) (fun c => bit (c.defect (bits C.rows w0))) 0
              (constraints C claims) = 0)).length * 2 ^ zp.vole.B ≤ BinExt320.elems.length) ∧
        (∀ (χ : Nat → BinExt320) (at' bt : BinExt320),
          bsum χ (fun c => bit (c.defect (bits C.rows w0))) 0 (constraints C claims) ≠ 0 →
          ((List.range (2 ^ (zp.vole.nΔ + zp.vole.w))).filter fun c => grindOk zp.vole c &&
            decide (Accepts (keys (embBinExt320 c) C.rows (q0 (embBinExt320 c)))
              (qstar (embBinExt320 c)) (embBinExt320 c) χ (constraints C claims) at' bt)).length *
            2 ^ zp.vole.B ≤ 2 ^ (zp.vole.nΔ + zp.vole.w))) ∨
     (((prodN (prodN univMac MacLink.BLOCKS) zp.macReps).filter fun A =>
        decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
          macTuple A (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) bsFp)).length ≤
        univMac.length ^ (zp.macReps * 5) ∧
      ((prodN (prodN univMac MacLink.BLOCKS) zp.macReps).filter fun A =>
        decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
          macTuple A (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) bsFp)).length *
        2 ^ zp.vole.B ≤ (prodN (prodN univMac MacLink.BLOCKS) zp.macReps).length)) := by
  have hvok := zp.ok_vole hzp
  have hfb := zp.ok_fieldBits hzp
  have hmacB := zp.ok_mac hzp
  refine ⟨fun blocks S hS hsupp => kos_round_voleHash zp.vole hvok hfb blocks S hS hsupp, ?_⟩
  by_cases hdef : ∀ c ∈ constraints C claims, c.defect (bits C.rows w0) = false
  · -- Binary VOLE circuit holds, so `BinaryHalfHolds` holds; since `¬ Relation st`, the 6 MAC blocks MUST differ!
    right
    obtain ⟨hsat, hcl⟩ := sat_of_defects C hord claims w0 hdef
    have hbin := hbinExtract hsat hcl
    have hne : blocksOf768 pack128 (interfaceBits qxVole qyVole eVole) ≠
        blocksOf768 pack128 (interfaceBits qxFp qyFp eFp) := fun heq =>
      hno (zk_passkey_sound pack128 hpack sh st base mem resp k wGlue wDfa
        qxVole qyVole eVole qxFp qyFp eFp r s hbin hfp heq)
    obtain ⟨hc, hr⟩ := mac_reps_sound univMac hndMac zp.macReps MacLink.BLOCKS (by decide)
      (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole))
      (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp))
      (length_blocksOf768 _ _) (length_blocksOf768 _ _) hne bsVole bsFp hbV hbF
    refine ⟨hc, ?_⟩
    have hpow : 2 ^ zp.vole.B ≤ univMac.length ^ zp.macReps := by
      rw [hcardMac, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) hmacB
    exact Nat.le_trans (Nat.mul_le_mul_left _ hpow) hr
  · -- Some binary VOLE constraint fails: bound both `χ` (Round 2) and `Δ` (Round 3).
    left
    have hfail : ∃ c ∈ constraints C claims, c.defect (bits C.rows w0) = true := by
      apply Classical.byContradiction
      intro hnoFail
      apply hdef
      intro c hc
      cases hd : c.defect (bits C.rows w0)
      · rfl
      · exact absurd ⟨c, hc, hd⟩ hnoFail
    obtain ⟨c, hc, hcf⟩ := hfail
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    refine ⟨j, fun χ => chi_round_binExt320 zp.vole hvok hfb (bits C.rows w0) _ j hj hcf χ,
      fun χ at' bt hd => ?_⟩
    apply delta_round_binExt320 zp.vole hvok hfb
      (fun Δ => decide (Accepts (keys Δ C.rows (q0 Δ)) (qstar Δ) Δ χ (constraints C claims) at' bt))
    intro x y z hxy hxz hyz ax ay az
    simp only [decide_eq_true_eq] at ax ay az
    exact hd (batch_zero_of_three (fun Δ => keys Δ C.rows (q0 Δ)) (tags C.rows v0)
      (bits C.rows w0) qstar vstar ustar
      (fun Δ => keys_corr C.inputs Δ C.rows (q0 Δ) v0 w0 hord (hcorr Δ))
      hstar χ _ at' bt x y z hxy hxz hyz ax ay az)

open Classical in
/-- **Deployed `qromS` (`B = 265`, `REPS = 3`, `GF(2^128)`, `BinExt320`) instantiation** of
`zk_passkey_rbr_sound`: feeds `deployedQromS` (`VoleQsRbr.qromS`, `B = 265`) directly into the
composed RBR error theorem! -/
theorem zk_passkey_rbr_sound_qromS {Fmac : Type} [Lean.Grind.Field Fmac] [Lean.Grind.IsCharP Fmac 2]
    [DecidableEq Fmac]
    (univMac : List Fmac) (hndMac : univMac.Nodup) (hcardMac : univMac.length = 2 ^ 128)
    (pack128 : (Nat → Bool) → Fmac)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (st : Statement) (hno : ¬ Relation st)
    (C : XorAnd.Circuit) (hord : Ordered C.inputs C.rows) (claims : List (Lin × Bool))
    (q0 : BinExt320 → Nat → BinExt320) (v0 : Nat → BinExt320) (w0 : Nat → Bool)
    (qstar : BinExt320 → BinExt320) (vstar ustar : BinExt320)
    (hcorr : ∀ Δ j, j ∉ derivedOuts C.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ)
    (sh : Shape) (base : Pancake.Word) (mem : List Pancake.Word) (resp : List Pancake.Word) (k : Nat)
    (wGlue wDfa : Nat → Bool) (qxVole qyVole eVole qxFp qyFp eFp : List UInt8) (r s : Nat)
    (hbinExtract : Sat C (bits C.rows w0) → (∀ cl ∈ claims, cl.1.val (bits C.rows w0) = cl.2) →
      BinaryHalfHolds sh st base mem resp k wGlue wDfa qxVole qyVole eVole)
    (hfp : PrimeHalfHolds qxFp qyFp eFp r s)
    (bsVole bsFp : List Fmac) (hbV : bsVole.length = 3) (hbF : bsFp.length = 3) :
    (∀ (blocks : Nat) (S : List (BinExt320 × (Nat → BinExt320))),
      S.length ≤ 2 ^ qromS.nΔ →
      (∀ a ∈ S, ∀ i, 320 * (blocks + qromS.r) ≤ i → a.2 i = 0) →
      ((voleHashKeys blocks qromS.r).filter fun α =>
        decide (Bad (voleHashExt blocks qromS.r α) S)).length * 2 ^ qromS.B ≤
        (voleHashKeys blocks qromS.r).length) ∧
    ((∃ j,
        (∀ χ : Nat → BinExt320,
          (BinExt320.elems.filter fun x =>
            decide (bsum (upd χ j x) (fun c => bit (c.defect (bits C.rows w0))) 0
              (constraints C claims) = 0)).length * 2 ^ qromS.B ≤ BinExt320.elems.length) ∧
        (∀ (χ : Nat → BinExt320) (at' bt : BinExt320),
          bsum χ (fun c => bit (c.defect (bits C.rows w0))) 0 (constraints C claims) ≠ 0 →
          ((List.range (2 ^ (qromS.nΔ + qromS.w))).filter fun c => grindOk qromS c &&
            decide (Accepts (keys (embBinExt320 c) C.rows (q0 (embBinExt320 c)))
              (qstar (embBinExt320 c)) (embBinExt320 c) χ (constraints C claims) at' bt)).length *
            2 ^ qromS.B ≤ 2 ^ (qromS.nΔ + qromS.w))) ∨
     (((prodN (prodN univMac MacLink.BLOCKS) 3).filter fun A =>
        decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
          macTuple A (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) bsFp)).length ≤
        univMac.length ^ (3 * 5) ∧
      ((prodN (prodN univMac MacLink.BLOCKS) 3).filter fun A =>
        decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
          macTuple A (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) bsFp)).length *
        2 ^ qromS.B ≤ (prodN (prodN univMac MacLink.BLOCKS) 3).length)) :=
  zk_passkey_rbr_sound deployedQromS deployedQromS_ok univMac hndMac hcardMac pack128 hpack
    st hno C hord claims q0 v0 w0 qstar vstar ustar hcorr hstar sh base mem resp k wGlue wDfa
    qxVole qyVole eVole qxFp qyFp eFp r s hbinExtract hfp bsVole bsFp hbV hbF

/-! ## 7. Joint 3-mask HVZK of the interface MAC link -/

/-- **Composed 3-mask HVZK for the 768-bit interface MAC link.**
For any two passkey assertions' 768-bit interfaces `(qx1, qy1, e1)` and `(qx2, qy2, e2)` (e.g.,
twin signatures or distinct credentials) and any fixed 3-repetition challenge `A`:
- `reprogMasks` bijectively maps any 3-mask tuple `bs` for interface 1 to a unique 3-mask tuple
  for interface 2 producing the exact same revealed 3-MAC tuple `ms`;
- over the uniform mask space `univMac^3`, every target `ms ∈ Fmac^3` has exact preimage count `1`,
  independent of `(qx, qy, e)`. -/
theorem zk_passkey_mac_hvzk {Fmac : Type} [Lean.Grind.Field Fmac] [Lean.Grind.IsCharP Fmac 2]
    [DecidableEq Fmac]
    (univMac : List Fmac) (hndMac : univMac.Nodup) (hallMac : ∀ x : Fmac, x ∈ univMac)
    (pack128 : (Nat → Bool) → Fmac)
    (A : List (List Fmac)) (hA : A.length = MacLink.REPS)
    (qx1 qy1 e1 qx2 qy2 e2 : List UInt8) :
    let X1 := blocksOf768 pack128 (interfaceBits qx1 qy1 e1)
    let X2 := blocksOf768 pack128 (interfaceBits qx2 qy2 e2)
    (∀ bs : List Fmac, bs.length = MacLink.REPS →
      (reprogMasks A X1 X2 bs).length = MacLink.REPS ∧
      macTuple A X2 (reprogMasks A X1 X2 bs) = macTuple A X1 bs ∧
      reprogMasks A X2 X1 (reprogMasks A X1 X2 bs) = bs) ∧
    (∀ ms : List Fmac, ms.length = MacLink.REPS →
      ((prodN univMac MacLink.REPS).filter fun bs => decide (macTuple A X1 bs = ms)).length = 1 ∧
      ((prodN univMac MacLink.REPS).filter fun bs => decide (macTuple A X2 bs = ms)).length = 1) := by
  intro X1 X2
  refine ⟨(mac_reps_hiding MacLink.REPS A X1 X2 hA).2.2.2, fun ms hms => ?_⟩
  exact ⟨mac_reps_hiding_count univMac hndMac hallMac MacLink.REPS A X1 ms hA hms,
    mac_reps_hiding_count univMac hndMac hallMac MacLink.REPS A X2 ms hA hms⟩

/-! ## 8. Composed Joint 3-Commitment Staggered P-256 + VOLE + MAC-Link RBR & QROM-128 Soundness

Concerns the retired `F_p` linked P-256 opening (its descriptor was deleted in 1a51e1381); the
passkey's P-256 half is now `dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`).
The current composition is `PanZk.Passkey.SidecarPasskeySound`. -/

open Classical in
/-- **Composed `ZkPasskeySystem` joint 3-commitment staggered RBR & QROM-128 soundness
(`zk_passkey_joint_staggered_rbr_sound`).** Concerns the retired `F_p` linked P-256 opening (its descriptor was deleted in 1a51e1381); the
passkey's P-256 half is now `dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`).

Unifies `zk_passkey_rbr_sound_qromS` (binary VOLE-in-the-head over `BinExt320` + 3-repetition
`GF(2^128)` interface MAC link at `qromS`, `B = 265`) with `three_commit_staggered_stack_sound`
and kernel-certified `staggeredTripleCheck sched = true` (`JointWhirP256`):

Whenever `¬ Relation st` and `staggeredTripleCheck sched = true`:
1. **Certified 3-commitment staggered WHIR schedule (`sched`):** variable alignment holds across
   both merges (`sched.varsA - sched.r0A.fold = sched.varsB - sched.r0B.fold` and
   `sched.gVarsAfterPre = sched.varsRem - sched.r0Rem.fold`), every WHIR RBR term is bounded by
   `budget (staggeredTripleKBound sched) ≤ 2^-264`, and the `[CDHZ25]` QROM envelope at `2^64`
   quantum random-oracle queries is `≤ 2^-128`;
2. **VOLE Round-1 KOS consistency:** bounded by `2^-265` (`qromS.B`);
3. **Exhaustive 3-way soundness dichotomy:** either
   - **(a) Binary VOLE fails:** Rounds 2 (`χ`) and 3 (`Δ` with PoW grinding) each accept on at
     most fraction `2^-265`, OR
   - **(b) 768-bit interface MAC link fails (`X_vole ≠ X_fp`):** across 3 independent `GF(2^128)`
     repetitions, at most `|Fmac|^{15}` of `|Fmac|^{18}` challenge tuples accept (`≤ 2^-384 ≤ 2^-265`), OR
   - **(c) 3-commitment staggered WHIR merge fails (`valA ≠ sigA ∨ valB ≠ sigB ∨ valRem ≠ sigRem`):**
     across `Sext.length * Sext.length` merge challenge pairs `(ξ_1, ξ_2) ∈ challengePairs Sext`,
     at most `2 * Sext.length` pairs satisfy the two-stage stacked claim (`≤ 2 / |Sext|`). -/
theorem zk_passkey_joint_staggered_rbr_sound
    {Fmac : Type} [Lean.Grind.Field Fmac] [Lean.Grind.IsCharP Fmac 2] [DecidableEq Fmac]
    {Fext : Type} [LawfulIntegralDomain Fext] [DecidableEq Fext]
    (sched : StaggeredTripleSchedule) (hsched : staggeredTripleCheck sched = true)
    (Sext : List Fext) (hSext : Sext.Nodup) (hSextPos : 0 < Sext.length)
    (valA sigA valB sigB valRem sigRem : Fext)
    (univMac : List Fmac) (hndMac : univMac.Nodup) (hcardMac : univMac.length = 2 ^ 128)
    (pack128 : (Nat → Bool) → Fmac)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (st : Statement) (hno : ¬ Relation st)
    (C : XorAnd.Circuit) (hord : Ordered C.inputs C.rows) (claims : List (Lin × Bool))
    (q0 : BinExt320 → Nat → BinExt320) (v0 : Nat → BinExt320) (w0 : Nat → Bool)
    (qstar : BinExt320 → BinExt320) (vstar ustar : BinExt320)
    (hcorr : ∀ Δ j, j ∉ derivedOuts C.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ)
    (sh : Shape) (base : Pancake.Word) (mem : List Pancake.Word) (resp : List Pancake.Word) (k : Nat)
    (wGlue wDfa : Nat → Bool) (qxVole qyVole eVole qxFp qyFp eFp : List UInt8) (r s : Nat)
    (hbinExtract : Sat C (bits C.rows w0) → (∀ cl ∈ claims, cl.1.val (bits C.rows w0) = cl.2) →
      BinaryHalfHolds sh st base mem resp k wGlue wDfa qxVole qyVole eVole)
    (hfpOrStack : PrimeHalfHolds qxFp qyFp eFp r s ∨ (valA ≠ sigA ∨ valB ≠ sigB ∨ valRem ≠ sigRem))
    (bsVole bsFp : List Fmac) (hbV : bsVole.length = 3) (hbF : bsFp.length = 3) :
    -- 1. Certified 3-commitment staggered WHIR alignment, RBR ≤ 2^-264, and QROM ≤ 2^-128
    (sched.varsA - sched.r0A.fold = sched.varsB - sched.r0B.fold ∧
     sched.gVarsAfterPre = sched.varsRem - sched.r0Rem.fold ∧
     (∀ t ∈ staggeredTripleTerms sched, t ≤ budget (staggeredTripleKBound sched)) ∧
     budget (staggeredTripleKBound sched) ≤ Frac.twoNeg 264 ∧
     qromEnvelope logQueryBudget (staggeredTripleChallengeRounds sched)
       (budget (staggeredTripleKBound sched)) ≤ Frac.twoNeg targetBits) ∧
    -- 2. VOLE Round-1 KOS consistency over `BinExt320`
    (∀ (blocks : Nat) (S : List (BinExt320 × (Nat → BinExt320))),
      S.length ≤ 2 ^ qromS.nΔ →
      (∀ a ∈ S, ∀ i, 320 * (blocks + qromS.r) ≤ i → a.2 i = 0) →
      ((voleHashKeys blocks qromS.r).filter fun α =>
        decide (Bad (voleHashExt blocks qromS.r α) S)).length * 2 ^ qromS.B ≤
        (voleHashKeys blocks qromS.r).length) ∧
    -- 3. Exhaustive 3-way dichotomy: VOLE fails ∨ MAC link fails ∨ 3-commitment WHIR merge fails
    ((∃ j,
        (∀ χ : Nat → BinExt320,
          (BinExt320.elems.filter fun x =>
            decide (bsum (upd χ j x) (fun c => bit (c.defect (bits C.rows w0))) 0
              (constraints C claims) = 0)).length * 2 ^ qromS.B ≤ BinExt320.elems.length) ∧
        (∀ (χ : Nat → BinExt320) (at' bt : BinExt320),
          bsum χ (fun c => bit (c.defect (bits C.rows w0))) 0 (constraints C claims) ≠ 0 →
          ((List.range (2 ^ (qromS.nΔ + qromS.w))).filter fun c => grindOk qromS c &&
            decide (Accepts (keys (embBinExt320 c) C.rows (q0 (embBinExt320 c)))
              (qstar (embBinExt320 c)) (embBinExt320 c) χ (constraints C claims) at' bt)).length *
            2 ^ qromS.B ≤ 2 ^ (qromS.nΔ + qromS.w))) ∨
     (((prodN (prodN univMac MacLink.BLOCKS) 3).filter fun A =>
        decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
          macTuple A (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) bsFp)).length ≤
        univMac.length ^ (3 * 5) ∧
      ((prodN (prodN univMac MacLink.BLOCKS) 3).filter fun A =>
        decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
          macTuple A (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) bsFp)).length *
        2 ^ qromS.B ≤ (prodN (prodN univMac MacLink.BLOCKS) 3).length) ∨
     ((challengePairs Sext).length = Sext.length * Sext.length ∧
      ((challengePairs Sext).filter fun p =>
        decide (CommRingOps.add (CommRingOps.add valA (CommRingOps.mul p.1 valB))
                  (CommRingOps.mul p.2 valRem) =
                CommRingOps.add (CommRingOps.add sigA (CommRingOps.mul p.1 sigB))
                  (CommRingOps.mul p.2 sigRem))).length ≤ 2 * Sext.length ∧
      Frac.ofDiv
        ((challengePairs Sext).filter fun p =>
          decide (CommRingOps.add (CommRingOps.add valA (CommRingOps.mul p.1 valB))
                    (CommRingOps.mul p.2 valRem) =
                  CommRingOps.add (CommRingOps.add sigA (CommRingOps.mul p.1 sigB))
                    (CommRingOps.mul p.2 sigRem))).length
        (challengePairs Sext).length ≤ ⟨2, Sext.length, hSextPos⟩)) := by
  have hwhir := staggeredTripleCheck_sound hsched
  rcases hfpOrStack with hfp | hstack
  · obtain ⟨hkos, hdic⟩ := zk_passkey_rbr_sound_qromS univMac hndMac hcardMac pack128 hpack
      st hno C hord claims q0 v0 w0 qstar vstar ustar hcorr hstar sh base mem resp k wGlue wDfa
      qxVole qyVole eVole qxFp qyFp eFp r s hbinExtract hfp bsVole bsFp hbV hbF
    refine ⟨hwhir, hkos, ?_⟩
    rcases hdic with hvole | hmac
    · exact Or.inl hvole
    · exact Or.inr (Or.inl hmac)
  · have hvok := deployedQromS.ok_vole deployedQromS_ok
    have hfb := deployedQromS.ok_fieldBits deployedQromS_ok
    have hkos : ∀ (blocks : Nat) (S : List (BinExt320 × (Nat → BinExt320))),
        S.length ≤ 2 ^ qromS.nΔ →
        (∀ a ∈ S, ∀ i, 320 * (blocks + qromS.r) ≤ i → a.2 i = 0) →
        ((voleHashKeys blocks qromS.r).filter fun α =>
          decide (Bad (voleHashExt blocks qromS.r α) S)).length * 2 ^ qromS.B ≤
          (voleHashKeys blocks qromS.r).length :=
      fun blocks S hS hsupp => kos_round_voleHash qromS hvok hfb blocks S hS hsupp
    have hst := three_commit_staggered_stack_sound Sext hSext hSextPos
      valA sigA valB sigB valRem sigRem hstack
    exact ⟨hwhir, hkos, Or.inr (Or.inr hst)⟩

open Classical in
/-- Concerns the retired `F_p` linked P-256 opening (its descriptor was deleted in 1a51e1381); the
passkey's P-256 half is now `dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`).
 Concrete instantiation of `zk_passkey_joint_staggered_rbr_sound` at the deployed
`p256LinkedCompressedSchedule` (`(20, 18, 13, grind=16)` 3-round `G`, `EvalCollapse` + 1-bit
blinding, certified by `p256LinkedCompressedSchedule_ok`). -/
theorem zk_passkey_compressed_staggered_rbr_sound
    {Fmac : Type} [Lean.Grind.Field Fmac] [Lean.Grind.IsCharP Fmac 2] [DecidableEq Fmac]
    {Fext : Type} [LawfulIntegralDomain Fext] [DecidableEq Fext]
    (Sext : List Fext) (hSext : Sext.Nodup) (hSextPos : 0 < Sext.length)
    (valA sigA valB sigB valRem sigRem : Fext)
    (univMac : List Fmac) (hndMac : univMac.Nodup) (hcardMac : univMac.length = 2 ^ 128)
    (pack128 : (Nat → Bool) → Fmac)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (st : Statement) (hno : ¬ Relation st)
    (C : XorAnd.Circuit) (hord : Ordered C.inputs C.rows) (claims : List (Lin × Bool))
    (q0 : BinExt320 → Nat → BinExt320) (v0 : Nat → BinExt320) (w0 : Nat → Bool)
    (qstar : BinExt320 → BinExt320) (vstar ustar : BinExt320)
    (hcorr : ∀ Δ j, j ∉ derivedOuts C.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ)
    (sh : Shape) (base : Pancake.Word) (mem : List Pancake.Word) (resp : List Pancake.Word) (k : Nat)
    (wGlue wDfa : Nat → Bool) (qxVole qyVole eVole qxFp qyFp eFp : List UInt8) (r s : Nat)
    (hbinExtract : Sat C (bits C.rows w0) → (∀ cl ∈ claims, cl.1.val (bits C.rows w0) = cl.2) →
      BinaryHalfHolds sh st base mem resp k wGlue wDfa qxVole qyVole eVole)
    (hfpOrStack : PrimeHalfHolds qxFp qyFp eFp r s ∨ (valA ≠ sigA ∨ valB ≠ sigB ∨ valRem ≠ sigRem))
    (bsVole bsFp : List Fmac) (hbV : bsVole.length = 3) (hbF : bsFp.length = 3) :
    (p256LinkedCompressedSchedule.varsA - p256LinkedCompressedSchedule.r0A.fold =
       p256LinkedCompressedSchedule.varsB - p256LinkedCompressedSchedule.r0B.fold ∧
     p256LinkedCompressedSchedule.gVarsAfterPre =
       p256LinkedCompressedSchedule.varsRem - p256LinkedCompressedSchedule.r0Rem.fold ∧
     (∀ t ∈ staggeredTripleTerms p256LinkedCompressedSchedule,
       t ≤ budget (staggeredTripleKBound p256LinkedCompressedSchedule)) ∧
     budget (staggeredTripleKBound p256LinkedCompressedSchedule) ≤ Frac.twoNeg 264 ∧
     qromEnvelope logQueryBudget (staggeredTripleChallengeRounds p256LinkedCompressedSchedule)
       (budget (staggeredTripleKBound p256LinkedCompressedSchedule)) ≤ Frac.twoNeg targetBits) ∧
    (∀ (blocks : Nat) (S : List (BinExt320 × (Nat → BinExt320))),
      S.length ≤ 2 ^ qromS.nΔ →
      (∀ a ∈ S, ∀ i, 320 * (blocks + qromS.r) ≤ i → a.2 i = 0) →
      ((voleHashKeys blocks qromS.r).filter fun α =>
        decide (Bad (voleHashExt blocks qromS.r α) S)).length * 2 ^ qromS.B ≤
        (voleHashKeys blocks qromS.r).length) ∧
    ((∃ j,
        (∀ χ : Nat → BinExt320,
          (BinExt320.elems.filter fun x =>
            decide (bsum (upd χ j x) (fun c => bit (c.defect (bits C.rows w0))) 0
              (constraints C claims) = 0)).length * 2 ^ qromS.B ≤ BinExt320.elems.length) ∧
        (∀ (χ : Nat → BinExt320) (at' bt : BinExt320),
          bsum χ (fun c => bit (c.defect (bits C.rows w0))) 0 (constraints C claims) ≠ 0 →
          ((List.range (2 ^ (qromS.nΔ + qromS.w))).filter fun c => grindOk qromS c &&
            decide (Accepts (keys (embBinExt320 c) C.rows (q0 (embBinExt320 c)))
              (qstar (embBinExt320 c)) (embBinExt320 c) χ (constraints C claims) at' bt)).length *
            2 ^ qromS.B ≤ 2 ^ (qromS.nΔ + qromS.w))) ∨
     (((prodN (prodN univMac MacLink.BLOCKS) 3).filter fun A =>
        decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
          macTuple A (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) bsFp)).length ≤
        univMac.length ^ (3 * 5) ∧
      ((prodN (prodN univMac MacLink.BLOCKS) 3).filter fun A =>
        decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
          macTuple A (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) bsFp)).length *
        2 ^ qromS.B ≤ (prodN (prodN univMac MacLink.BLOCKS) 3).length) ∨
     ((challengePairs Sext).length = Sext.length * Sext.length ∧
      ((challengePairs Sext).filter fun p =>
        decide (CommRingOps.add (CommRingOps.add valA (CommRingOps.mul p.1 valB))
                  (CommRingOps.mul p.2 valRem) =
                CommRingOps.add (CommRingOps.add sigA (CommRingOps.mul p.1 sigB))
                  (CommRingOps.mul p.2 sigRem))).length ≤ 2 * Sext.length ∧
      Frac.ofDiv
        ((challengePairs Sext).filter fun p =>
          decide (CommRingOps.add (CommRingOps.add valA (CommRingOps.mul p.1 valB))
                    (CommRingOps.mul p.2 valRem) =
                  CommRingOps.add (CommRingOps.add sigA (CommRingOps.mul p.1 sigB))
                    (CommRingOps.mul p.2 sigRem))).length
        (challengePairs Sext).length ≤ ⟨2, Sext.length, hSextPos⟩)) :=
  zk_passkey_joint_staggered_rbr_sound p256LinkedCompressedSchedule p256LinkedCompressedSchedule_ok
    Sext hSext hSextPos valA sigA valB sigB valRem sigRem univMac hndMac hcardMac pack128 hpack
    st hno C hord claims q0 v0 w0 qstar vstar ustar hcorr hstar sh base mem resp k wGlue wDfa
    qxVole qyVole eVole qxFp qyFp eFp r s hbinExtract hfpOrStack bsVole bsFp hbV hbF

open Classical in
/-- Concerns the retired `F_p` linked P-256 opening (its descriptor was deleted in 1a51e1381); the
passkey's P-256 half is now `dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`).
 Concrete instantiation of `zk_passkey_joint_staggered_rbr_sound` at the deployed `3752663`
`p256LinkedJointSchedule_3752663` (`(21, 19, 14, grind=16)` 4-round `G`, certified by
`p256LinkedJointSchedule_3752663_ok`). -/
theorem zk_passkey_joint_3752663_rbr_sound
    {Fmac : Type} [Lean.Grind.Field Fmac] [Lean.Grind.IsCharP Fmac 2] [DecidableEq Fmac]
    {Fext : Type} [LawfulIntegralDomain Fext] [DecidableEq Fext]
    (Sext : List Fext) (hSext : Sext.Nodup) (hSextPos : 0 < Sext.length)
    (valA sigA valB sigB valRem sigRem : Fext)
    (univMac : List Fmac) (hndMac : univMac.Nodup) (hcardMac : univMac.length = 2 ^ 128)
    (pack128 : (Nat → Bool) → Fmac)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (st : Statement) (hno : ¬ Relation st)
    (C : XorAnd.Circuit) (hord : Ordered C.inputs C.rows) (claims : List (Lin × Bool))
    (q0 : BinExt320 → Nat → BinExt320) (v0 : Nat → BinExt320) (w0 : Nat → Bool)
    (qstar : BinExt320 → BinExt320) (vstar ustar : BinExt320)
    (hcorr : ∀ Δ j, j ∉ derivedOuts C.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ)
    (sh : Shape) (base : Pancake.Word) (mem : List Pancake.Word) (resp : List Pancake.Word) (k : Nat)
    (wGlue wDfa : Nat → Bool) (qxVole qyVole eVole qxFp qyFp eFp : List UInt8) (r s : Nat)
    (hbinExtract : Sat C (bits C.rows w0) → (∀ cl ∈ claims, cl.1.val (bits C.rows w0) = cl.2) →
      BinaryHalfHolds sh st base mem resp k wGlue wDfa qxVole qyVole eVole)
    (hfpOrStack : PrimeHalfHolds qxFp qyFp eFp r s ∨ (valA ≠ sigA ∨ valB ≠ sigB ∨ valRem ≠ sigRem))
    (bsVole bsFp : List Fmac) (hbV : bsVole.length = 3) (hbF : bsFp.length = 3) :
    (p256LinkedJointSchedule_3752663.varsA - p256LinkedJointSchedule_3752663.r0A.fold =
       p256LinkedJointSchedule_3752663.varsB - p256LinkedJointSchedule_3752663.r0B.fold ∧
     p256LinkedJointSchedule_3752663.gVarsAfterPre =
       p256LinkedJointSchedule_3752663.varsRem - p256LinkedJointSchedule_3752663.r0Rem.fold ∧
     (∀ t ∈ staggeredTripleTerms p256LinkedJointSchedule_3752663,
       t ≤ budget (staggeredTripleKBound p256LinkedJointSchedule_3752663)) ∧
     budget (staggeredTripleKBound p256LinkedJointSchedule_3752663) ≤ Frac.twoNeg 264 ∧
     qromEnvelope logQueryBudget (staggeredTripleChallengeRounds p256LinkedJointSchedule_3752663)
       (budget (staggeredTripleKBound p256LinkedJointSchedule_3752663)) ≤ Frac.twoNeg targetBits) ∧
    (∀ (blocks : Nat) (S : List (BinExt320 × (Nat → BinExt320))),
      S.length ≤ 2 ^ qromS.nΔ →
      (∀ a ∈ S, ∀ i, 320 * (blocks + qromS.r) ≤ i → a.2 i = 0) →
      ((voleHashKeys blocks qromS.r).filter fun α =>
        decide (Bad (voleHashExt blocks qromS.r α) S)).length * 2 ^ qromS.B ≤
        (voleHashKeys blocks qromS.r).length) ∧
    ((∃ j,
        (∀ χ : Nat → BinExt320,
          (BinExt320.elems.filter fun x =>
            decide (bsum (upd χ j x) (fun c => bit (c.defect (bits C.rows w0))) 0
              (constraints C claims) = 0)).length * 2 ^ qromS.B ≤ BinExt320.elems.length) ∧
        (∀ (χ : Nat → BinExt320) (at' bt : BinExt320),
          bsum χ (fun c => bit (c.defect (bits C.rows w0))) 0 (constraints C claims) ≠ 0 →
          ((List.range (2 ^ (qromS.nΔ + qromS.w))).filter fun c => grindOk qromS c &&
            decide (Accepts (keys (embBinExt320 c) C.rows (q0 (embBinExt320 c)))
              (qstar (embBinExt320 c)) (embBinExt320 c) χ (constraints C claims) at' bt)).length *
            2 ^ qromS.B ≤ 2 ^ (qromS.nΔ + qromS.w))) ∨
     (((prodN (prodN univMac MacLink.BLOCKS) 3).filter fun A =>
        decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
          macTuple A (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) bsFp)).length ≤
        univMac.length ^ (3 * 5) ∧
      ((prodN (prodN univMac MacLink.BLOCKS) 3).filter fun A =>
        decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
          macTuple A (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) bsFp)).length *
        2 ^ qromS.B ≤ (prodN (prodN univMac MacLink.BLOCKS) 3).length) ∨
     ((challengePairs Sext).length = Sext.length * Sext.length ∧
      ((challengePairs Sext).filter fun p =>
        decide (CommRingOps.add (CommRingOps.add valA (CommRingOps.mul p.1 valB))
                  (CommRingOps.mul p.2 valRem) =
                CommRingOps.add (CommRingOps.add sigA (CommRingOps.mul p.1 sigB))
                  (CommRingOps.mul p.2 sigRem))).length ≤ 2 * Sext.length ∧
      Frac.ofDiv
        ((challengePairs Sext).filter fun p =>
          decide (CommRingOps.add (CommRingOps.add valA (CommRingOps.mul p.1 valB))
                    (CommRingOps.mul p.2 valRem) =
                  CommRingOps.add (CommRingOps.add sigA (CommRingOps.mul p.1 sigB))
                    (CommRingOps.mul p.2 sigRem))).length
        (challengePairs Sext).length ≤ ⟨2, Sext.length, hSextPos⟩)) :=
  zk_passkey_joint_staggered_rbr_sound p256LinkedJointSchedule_3752663 p256LinkedJointSchedule_3752663_ok
    Sext hSext hSextPos valA sigA valB sigB valRem sigRem univMac hndMac hcardMac pack128 hpack
    st hno C hord claims q0 v0 w0 qstar vstar ustar hcorr hstar sh base mem resp k wGlue wDfa
    qxVole qyVole eVole qxFp qyFp eFp r s hbinExtract hfpOrStack bsVole bsFp hbV hbF

open Classical in
/-- Concerns the retired `F_p` linked P-256 opening (its descriptor was deleted in 1a51e1381); the
passkey's P-256 half is now `dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`).
 **Composed `ZkPasskeySystem` deployed `< 500 KB` hybrid WHIR Round-0 (400-bit Merkle) +
`Ring71`/OuterLab tail RBR & QROM-128 soundness (`zk_passkey_ring71_tail_rbr_sound`).**

Unifies `zk_passkey_rbr_sound_qromS` (`VoleQsRbr.qromS`: `nΔ = 250, w = 16, r = 4, B = 265`,
`3 × GF(2^128)` interface MAC link) with `whirR0Ring71TailCheck_sound p256LinkedRing71TailSchedule_ok`
(`A: 20/26/5/85`, `B: 17/25/3/64`, `Rem: 13/23/3/51`, single `grind = 26`, `252,030 ≤ 2^18` `Fp61`
limbs in the `Ring71` tail, 400-bit Merkle `[CDHZ25]` QROM `≤ 2^-128` at `2^64` quantum queries). -/
theorem zk_passkey_ring71_tail_rbr_sound
    {Fmac : Type} [Lean.Grind.Field Fmac] [Lean.Grind.IsCharP Fmac 2] [DecidableEq Fmac]
    (univMac : List Fmac) (hndMac : univMac.Nodup) (hcardMac : univMac.length = 2 ^ 128)
    (pack128 : (Nat → Bool) → Fmac)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (st : Statement) (hno : ¬ Relation st)
    (C : XorAnd.Circuit) (hord : Ordered C.inputs C.rows) (claims : List (Lin × Bool))
    (q0 : BinExt320 → Nat → BinExt320) (v0 : Nat → BinExt320) (w0 : Nat → Bool)
    (qstar : BinExt320 → BinExt320) (vstar ustar : BinExt320)
    (hcorr : ∀ Δ j, j ∉ derivedOuts C.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ)
    (sh : Shape) (base : Pancake.Word) (mem : List Pancake.Word) (resp : List Pancake.Word) (k : Nat)
    (wGlue wDfa : Nat → Bool) (qxVole qyVole eVole qxFp qyFp eFp : List UInt8) (r s : Nat)
    (hbinExtract : Sat C (bits C.rows w0) → (∀ cl ∈ claims, cl.1.val (bits C.rows w0) = cl.2) →
      BinaryHalfHolds sh st base mem resp k wGlue wDfa qxVole qyVole eVole)
    (hfp : PrimeHalfHolds qxFp qyFp eFp r s)
    (bsVole bsFp : List Fmac) (hbV : bsVole.length = 3) (hbF : bsFp.length = 3) :
    -- 1. Certified 400-bit Merkle WHIR Round-0 + Ring71 tail schedule (capacity, RBR ≤ 2^-264, QROM ≤ 2^-128)
    (p256LinkedRing71TailSchedule.tailFpCells ≤ 2 ^ p256LinkedRing71TailSchedule.tailVars ∧
     (∀ t ∈ whirR0Ring71TailTerms p256LinkedRing71TailSchedule,
       t ≤ budget p256LinkedRing71TailSchedule.challengeRounds) ∧
     budget p256LinkedRing71TailSchedule.challengeRounds ≤ Frac.twoNeg 264 ∧
     qromEnvelope logQueryBudget p256LinkedRing71TailSchedule.challengeRounds
       (budget p256LinkedRing71TailSchedule.challengeRounds) ≤ Frac.twoNeg targetBits) ∧
    -- 2. VOLE Round-1 KOS consistency over `BinExt320`
    (∀ (blocks : Nat) (S : List (BinExt320 × (Nat → BinExt320))),
      S.length ≤ 2 ^ qromS.nΔ →
      (∀ a ∈ S, ∀ i, 320 * (blocks + qromS.r) ≤ i → a.2 i = 0) →
      ((voleHashKeys blocks qromS.r).filter fun α =>
        decide (Bad (voleHashExt blocks qromS.r α) S)).length * 2 ^ qromS.B ≤
        (voleHashKeys blocks qromS.r).length) ∧
    -- 3. Binary VOLE fails (≤ 2^-265) ∨ 768-bit interface MAC link fails (≤ 2^-384 ≤ 2^-265)
    ((∃ j,
        (∀ χ : Nat → BinExt320,
          (BinExt320.elems.filter fun x =>
            decide (bsum (upd χ j x) (fun c => bit (c.defect (bits C.rows w0))) 0
              (constraints C claims) = 0)).length * 2 ^ qromS.B ≤ BinExt320.elems.length) ∧
        (∀ (χ : Nat → BinExt320) (at' bt : BinExt320),
          bsum χ (fun c => bit (c.defect (bits C.rows w0))) 0 (constraints C claims) ≠ 0 →
          ((List.range (2 ^ (qromS.nΔ + qromS.w))).filter fun c => grindOk qromS c &&
            decide (Accepts (keys (embBinExt320 c) C.rows (q0 (embBinExt320 c)))
              (qstar (embBinExt320 c)) (embBinExt320 c) χ (constraints C claims) at' bt)).length *
            2 ^ qromS.B ≤ 2 ^ (qromS.nΔ + qromS.w))) ∨
     (((prodN (prodN univMac MacLink.BLOCKS) 3).filter fun A =>
        decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
          macTuple A (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) bsFp)).length ≤
        univMac.length ^ (3 * 5) ∧
      ((prodN (prodN univMac MacLink.BLOCKS) 3).filter fun A =>
        decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
          macTuple A (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) bsFp)).length *
        2 ^ qromS.B ≤ (prodN (prodN univMac MacLink.BLOCKS) 3).length)) :=
  ⟨whirR0Ring71TailCheck_sound p256LinkedRing71TailSchedule_ok,
   zk_passkey_rbr_sound_qromS univMac hndMac hcardMac pack128 hpack
     st hno C hord claims q0 v0 w0 qstar vstar ustar hcorr hstar sh base mem resp k wGlue wDfa
     qxVole qyVole eVole qxFp qyFp eFp r s hbinExtract hfp bsVole bsFp hbV hbF⟩

/-! ## 9. Axiom Verification Pins -/

#assert_std_axioms zk_passkey_sound

#assert_std_axioms zk_passkey_rbr_sound_qromS

#assert_std_axioms zk_passkey_joint_staggered_rbr_sound

#assert_std_axioms zk_passkey_joint_3752663_rbr_sound

#assert_std_axioms zk_passkey_compressed_staggered_rbr_sound

#assert_std_axioms zk_passkey_ring71_tail_rbr_sound

end PanZk.Passkey.ZkPasskeySound
