import SolanaLift.Compile.BushelExec
import PanZk.Bushel.CapCell

/-!
# The capability cell on Solana: what the runtime does to the cell's account

`cap_bpfExecute` is `cell_bpfExecute` at the capability class (`PanZk.Bushel.Cap.cls`, the
program `capCell reg`), stated in the capability's own terms: `Cap.step` on a `Cap.St` and a
`Cap.Call`, and the check after a call through the capability's sequence number and name
(`Cap.named`, `cap_named`).
-/

namespace SolanaLift.Compile.Bushel

open PanZk.Bushel PanZk.Pancake PanZk.Compile
open Trjitt Trjitt.Lcnf Trjitt.Sbpf Trjitt.Decompile
open SolanaLift.Refine

set_option autoImplicit false

/-- The capability's shape is where `Cap.named` keeps its sequence number and name. -/
theorem capShape_named :
    capShape.seqAt = Cap.named.seqAt ∧ capShape.nameAt = Cap.named.nameAt := ⟨rfl, rfl⟩

theorem cap_named (kc : Svm.Pubkey) (st : Cap.St) (res : List Word) :
    NamedBy capShape kc (st.cells ++ res) ↔ st.seq = 0 ∨ st.self = addrName (keyAddr kc) :=
  namedBy_iff Cap.named capShape_named.1 capShape_named.2 (by decide) kc st res

/-- **The capability cell on Solana: the runtime does to the cell's account what `Cap.step`
    says, for a call made by the registered principal whose key signed it.**
    `Svm.bpfExecute` of the program `Svm.Elf.load` makes of the ELF compiled from the
    capability's operation table for the principal registry at `reg` (`capCell reg`), on a call
    whose account `0` is a signer with key `ka`, account `1` a principal account (its data a
    32-byte key `pkey`, then the principal's word `p`), account `2` the capability's cell with
    key `kc` (its data the thirty-six words of the state `st`, then `prev`, the four result words
    the previous call left) and account `3` an account with key `kk` whose data begins with the
    word `slot`, with the instruction data the thirty-eight words of the call `c`, all
    little-endian (`wordBytes`), charges the heap cost and `N ≤ B` units, and:

    * when the signer signed, the registry `reg` owns account `1`, `pkey` is the signer's key,
      account `3` is the Clock, and the call's context words are those of the principal `p`
      calling on its own authority at the Clock's slot (`c.caller = p`, `c.actor = p`,
      `c.floor = 0`, `c.ceil = 2^64 - 1`, `c.co = 0`, `c.era = slot`):
      - if `Cap.step c st = some r` and the capability after the step is vacant
        (`r.st.seq = 0`) or named by the cell account's address (`r.st.self` is its four words,
        then three zeros), it succeeds, and the transaction's accounts are as before except the
        cell's data, which is the thirty-six words of `r.st`, then the four result words of `r`
        (the refusal code, then the root and the slice's two ends an exercise publishes);
      - if `Cap.step c st = some r` and the capability after the step is named otherwise, it
        fails with the program error `18` and the accounts are as before;
      - if `Cap.step c st = none` (the call's tag names no operation), it fails with the program
        error `rejectCode` and the accounts are as before;
    * otherwise it fails with the program error of the first of those conditions that does not
      hold (`callFail`: `3`, `7`, `8`, `13`, `15`, `16`, `17` in that order), and the accounts are
      as before.

    What these checks leave callable. Every operation of the capability (`mint`, `derive`,
    `exercise`, `revoke`, `drop`) is callable: each reads the caller, never `actor`, `floor`,
    `ceil` or `co`, so requiring the principal's own authority refuses no call the class would
    accept. What is not yet expressible is using a capability elsewhere: a call on another
    cell made for the capability's root, under its slice, needs the capability presented with
    that call, which no cell's program reads yet.

    Hypotheses, and who discharges them: `h`, `hB` and `hframe`, the emitter `solana-lift-cell cap`, run
    by the job `solift/cells` of `scripts/artifacts.tsv` (it evaluates the equations when it writes the ELF and its bound); `rc`, `certifyRuntime` on
    the ELF's bytes; `prog`, `call`, `hpk`, `hpd`, `hdata`, `hix`, `hck`, the transaction
    (program id, accounts, keys, data) and transaction loading; `rules`, the transaction's
    writable flag, the deployment (the program owns the cell), the runtime's growth accounting
    and the bank's account invariants, used only when the program succeeds; `hcu`, `heap`,
    `heapMax`, `budget`, the invocation's compute budget and heap. The arithmetic side
    conditions of `cell_bpfExecute` are discharged here by evaluation on the capability's
    program, and its `hargs` by `rfl`.

    Not stated here: that the principal account's word `p` was issued to the key `pkey` by the
    registry, which is `register_bpfExecute` and `Principal.World.register_ok` together with the
    runtime's rule that only the registry's program writes the accounts it owns; and that the
    Clock account holds the bank's current slot, which is the runtime's. -/
theorem cap_bpfExecute (reg : Addr) (invoke : Svm.Invoker) (env : Svm.ExecEnv)
    {out : CompiledElf} (rc : RuntimeCertificate env.features out.elf)
    (hvas : (Svm.SerializeCfg.ofFeatures env.features).vasAdjust = false)
    (h : compileToElf (capCell reg) = .ok out) {B : Nat} (hB : stepBound out.prog = some B)
    (hframe : frameWords (capCell reg) = 0)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk ka kp kc kk : Svm.Pubkey}
    {aa pa ac ck : Svm.Account}
    (prog : t.programKey? instr = some pk) (call : CellCall Cap.sg t instr ka kp kc kk aa pa ac ck)
    (rules : CellRules t instr pk aa pa ac ck) (c : Cap.Call) (st : Cap.St) (prev : List Word)
    (hdata : ac.data = wordBytes (st.cells ++ prev)) (hix : instr.data = wordBytes c.words)
    (pkey : ByteArray) (p : Word) (hpk : pkey.size = 32) (hpd : pa.data = pkey ++ wordBytes [p])
    (slot : Word) (rest : ByteArray) (hck : ck.data = wordBytes [slot] ++ rest)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize)
    (heapMax : env.heapSize ≤ Svm.heapMax) (budget : Svm.heapCost env.heapSize + B ≤ cu) :
    ∃ N, N ≤ B ∧
      ((instr.accounts.getD 0 default).isSigner = true → keyAddr pa.owner = reg →
        pkey = ka.bytes → keyAddr kk = clockAddr → c.caller = p → c.actor = p → c.floor = 0 →
        c.ceil = Kit.maxW → c.co = 0 → c.era = slot →
        (∀ r, Cap.step c st = some r → (r.st.seq = 0 ∨ r.st.self = addrName (keyAddr kc)) →
          Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩
              false =
            ⟨t.setAccount (instr.accounts.getD 2 default).indexInTxn
                { ac with data := wordBytes (r.st.cells ++ r.results) },
              cu - Svm.heapCost env.heapSize - N, .ok ()⟩) ∧
        (∀ r, Cap.step c st = some r → ¬ (r.st.seq = 0 ∨ r.st.self = addrName (keyAddr kc)) →
          Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩
              false =
            ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError 18)⟩) ∧
        (Cap.step c st = none →
          Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩
              false =
            ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError rejectCode.toNat)⟩)) ∧
      (∀ code, callFail reg (instr.accounts.getD 0 default).isSigner ka pa.owner kk pkey p slot
          c.words = some code →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError code.toNat)⟩) := by
  obtain ⟨N, hN, hacc, hrej, hfail⟩ := cell_bpfExecute Cap.cls reg capShape invoke env rc hvas h hB
    hframe
    (by unfold argsOff ixLenOff clockRecOff cellDataOff cellRecOff prRecOff cellDataLen; decide)
    (by decide) (by decide +kernel) (by decide)
    (by
      have e : cellFuel Cap.cls.K.sg (cellPre reg Cap.cls.K.sg) (cellPost capShape) Cap.cls.k
          Cap.cls.prog =
        cellFuel Cap.cls.K.sg (cellPre ⟨0, 0, 0, 0⟩ Cap.cls.K.sg) (cellPost capShape)
          Cap.cls.k Cap.cls.prog := rfl
      rw [e]
      decide +kernel)
    prog call rules c st prev rfl
    hdata hix pkey p hpk hpd slot rest hck cu hcu heap heapMax budget
  refine ⟨N, hN, fun hs hown hkey hclk hcaller hactor hfloor hceil hco hera => ?_, hfail⟩
  have pass : callFail reg (instr.accounts.getD 0 default).isSigner ka pa.owner kk pkey p slot
      c.words = none := by
    have w1 : c.words.getD 1 0 = p := hcaller
    have w16 : c.words.getD 2 0 = c.words.getD 1 0 ∧ c.words.getD 3 0 = 0 ∧
        c.words.getD 4 0 = Kit.maxW ∧ c.words.getD 7 0 = 0 :=
      ⟨hactor.trans hcaller.symm, hfloor, hceil, hco⟩
    have w5 : c.words.getD 5 0 = slot := hera
    unfold callFail
    rw [ite_eq_left hs, ite_eq_left hown, ite_eq_left hkey, ite_eq_left hclk, ite_eq_left w1,
      ite_eq_left w16, ite_eq_left w5]
  refine ⟨fun r hr hn => (hacc pass r hr).1 ((cap_named kc r.st r.results).mpr hn),
    fun r hr hn => (hacc pass r hr).2 (fun h' => hn ((cap_named kc r.st r.results).mp h')),
    hrej pass⟩

#assert_std_axioms cap_bpfExecute

end SolanaLift.Compile.Bushel
