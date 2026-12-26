import SolanaLift.Compile.BushelExec
import PanZk.Bushel.EscrowCell

/-!
# The escrow cell on Solana: what the runtime does to the cell's account

`escrow_bpfExecute` is `cell_bpfExecute` at the escrow class (`PanZk.Bushel.Escrow.cls`, the
program `escrowCell reg`), stated in the escrow's own terms: `Escrow.step` on an `Escrow.St`
and an `Escrow.Call`, and the check after a call through the escrow's sequence number and the
name of the object it is (`Escrow.named`, `escrow_named`).

**What it moves.** Words. The theorem says that every account is as before except the cell's data, so
the asset and the units that a step moves are result words in the cell, and no lamport or token moves
by this program. Of the class's ways to pay, the payee's `voucher` on a chain that the payer pinned and
the payer's `expire` can be called. `settle` and `release` cannot (see below), so an escrow that one party
holds stays held until it expires. A refinement does not show such a thing, for a step that is never
enabled refines anything: that would take a theorem that from every open escrow the parties' own keys
have a finite run after which it is closed or fully drawn.
-/

namespace SolanaLift.Compile.Bushel

open PanZk.Bushel PanZk.Pancake PanZk.Compile
open Trjitt Trjitt.Lcnf Trjitt.Sbpf Trjitt.Decompile
open SolanaLift.Refine

set_option autoImplicit false

/-- The escrow's shape is where `Escrow.named` keeps its sequence number and name. -/
theorem escrowShape_named :
    escrowShape.seqAt = Escrow.named.seqAt ∧ escrowShape.nameAt = Escrow.named.nameAt :=
  ⟨rfl, rfl⟩

theorem escrow_named (kc : Svm.Pubkey) (st : Escrow.St) (res : List Word) :
    NamedBy escrowShape kc (st.cells ++ res) ↔
      st.seq = 0 ∨ st.self.name = addrName (keyAddr kc) :=
  namedBy_iff Escrow.named escrowShape_named.1 escrowShape_named.2 (by decide) kc st res

/-- **The escrow cell on Solana: the runtime does to the cell's account what `Escrow.step`
    says of the call's words as given, for a call made by the registered principal whose key
    signed it.**
    `Svm.bpfExecute` of the program `Svm.Elf.load` makes of the ELF compiled from the escrow's
    operation table for the principal registry at `reg` (`escrowCell reg`), on a call whose
    account `0` is a signer with key `ka`, account `1` a principal account (its data a 32-byte
    key `pkey`, then the principal's word `p`), account `2` the escrow's cell with key `kc` (its
    data the fifty-one words of the state `st`, then `prev`, the four result words the previous
    call left) and account `3` an account with key `kk` whose data begins with the word `slot`,
    with the instruction data the thirty-four words of the call `c`, all little-endian
    (`wordBytes`), charges the heap cost and `N ≤ B` units, and:

    * when the signer signed, the registry `reg` owns account `1`, `pkey` is the signer's key,
      account `3` is the Clock, and the call's context words are those of the principal `p`
      calling on its own authority at the Clock's slot (`c.caller = p`, `c.actor = p`,
      `c.floor = 0`, `c.ceil = 2^64 - 1`, `c.co = 0`, `c.era = slot`):
      - if `Escrow.step c st = some r` and the escrow after the step is vacant
        (`r.st.seq = 0`) or the object it names is the cell account's address
        (`r.st.self.name` is its four words, then three zeros; the class word `r.st.self.cls`
        is not compared), it succeeds, and the transaction's accounts are as before except the
        cell's data, which is the fifty-one words of `r.st`, then the four result words of `r`
        (the asset and the units moved, the refusal code, the count);
      - if `Escrow.step c st = some r` and the escrow after the step names another object, it
        fails with the program error `18` and the accounts are as before;
      - if `Escrow.step c st = none` (the call's tag names no operation), it fails with the
        program error `rejectCode` and the accounts are as before;
    * otherwise it fails with the program error of the first of those conditions that does not
      hold (`callFail`: `3`, `7`, `8`, `13`, `15`, `16`, `17` in that order), and the accounts are
      as before.

    What these checks leave callable. `open`, `roll`, `expire`, `freeze`, `migrate` and `pin`
    require `actor` to be the payer (or the controller), so the payer (or the controller) makes
    them itself; `hold` and `activate` are callable as the class has them. Not callable:
    `settle` requires `caller` to be the payee and `actor` the payer, which `actor = caller`
    allows only when the payer and the payee are one principal, so settlement waits for a
    capability presented with the call; `release` requires `co` to be the other party, which
    `co = 0` allows only when that party's word is `0`, which names no principal; and a
    `voucher` is accepted only from the payee itself, not from a carrier co-signed by it.

    The hash port is not checked. The class's hash port (`Escrow.cls.hashes`, `chainPort`) says
    that argument words `30 .. 33` (`c.digest`, `p22 .. p25`) are the first four words of the
    image of nineteen call and state words (`Escrow.Pinned`, `chainInput`). The program checks
    nothing of it. One arm reads those words: `pin`, which accepts only when they equal the
    chain it pins (`p4 .. p7`) and the call's domain word (argument `29`, `p21`) is
    `chainDomain`. So this theorem is about `Escrow.step` on the words as given: an accepted
    pin here pins the chain the call states, and that it is the cell's `chainId` (`pin_chain`)
    does not follow from it.

    Hypotheses, and who discharges them: `h`, `hB` and `hframe`, the emitter `solana-lift-cell escrow`, run
    by the job `solift/cells` of `scripts/artifacts.tsv` (it evaluates the equations when it writes the ELF and its bound); `rc`, `certifyRuntime` on
    the ELF's bytes; `prog`, `call`, `hpk`, `hpd`, `hdata`, `hix`, `hck`, the transaction
    (program id, accounts, keys, data) and transaction loading; `rules`, the transaction's
    writable flag, the deployment (the program owns the cell), the runtime's growth accounting
    and the bank's account invariants, used only when the program succeeds; `hcu`, `heap`,
    `heapMax`, `budget`, the invocation's compute budget and heap. The arithmetic side
    conditions of `cell_bpfExecute` are discharged here by evaluation on the escrow's program,
    and its `hargs` by `rfl`.

    Not stated here: that the principal account's word `p` was issued to the key `pkey` by the
    registry, which is `register_bpfExecute` and `Principal.World.register_ok` together with the
    runtime's rule that only the registry's program writes the accounts it owns; and that the
    Clock account holds the bank's current slot, which is the runtime's. -/
theorem escrow_bpfExecute (reg : Addr) (invoke : Svm.Invoker) (env : Svm.ExecEnv)
    {out : CompiledElf} (rc : RuntimeCertificate env.features out.elf)
    (hvas : (Svm.SerializeCfg.ofFeatures env.features).vasAdjust = false)
    (h : compileToElf (escrowCell reg) = .ok out) {B : Nat} (hB : stepBound out.prog = some B)
    (hframe : frameWords (escrowCell reg) = 0)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk ka kp kc kk : Svm.Pubkey}
    {aa pa ac ck : Svm.Account}
    (prog : t.programKey? instr = some pk) (call : CellCall Escrow.sg t instr ka kp kc kk aa pa ac ck)
    (rules : CellRules t instr pk aa pa ac ck) (c : Escrow.Call) (st : Escrow.St) (prev : List Word)
    (hdata : ac.data = wordBytes (st.cells ++ prev)) (hix : instr.data = wordBytes c.words)
    (pkey : ByteArray) (p : Word) (hpk : pkey.size = 32) (hpd : pa.data = pkey ++ wordBytes [p])
    (slot : Word) (rest : ByteArray) (hck : ck.data = wordBytes [slot] ++ rest)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize)
    (heapMax : env.heapSize ≤ Svm.heapMax) (budget : Svm.heapCost env.heapSize + B ≤ cu) :
    ∃ N, N ≤ B ∧
      ((instr.accounts.getD 0 default).isSigner = true → keyAddr pa.owner = reg →
        pkey = ka.bytes → keyAddr kk = clockAddr → c.caller = p → c.actor = p → c.floor = 0 →
        c.ceil = Kit.maxW → c.co = 0 → c.era = slot →
        (∀ r, Escrow.step c st = some r → (r.st.seq = 0 ∨ r.st.self.name = addrName (keyAddr kc)) →
          Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩
              false =
            ⟨t.setAccount (instr.accounts.getD 2 default).indexInTxn
                { ac with data := wordBytes (r.st.cells ++ r.results) },
              cu - Svm.heapCost env.heapSize - N, .ok ()⟩) ∧
        (∀ r, Escrow.step c st = some r → ¬ (r.st.seq = 0 ∨ r.st.self.name = addrName (keyAddr kc)) →
          Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩
              false =
            ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError 18)⟩) ∧
        (Escrow.step c st = none →
          Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩
              false =
            ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError rejectCode.toNat)⟩)) ∧
      (∀ code, callFail reg (instr.accounts.getD 0 default).isSigner ka pa.owner kk pkey p slot
          c.words = some code →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError code.toNat)⟩) := by
  obtain ⟨N, hN, hacc, hrej, hfail⟩ := cell_bpfExecute Escrow.cls reg escrowShape invoke env rc hvas h hB
    hframe
    (by unfold argsOff ixLenOff clockRecOff cellDataOff cellRecOff prRecOff cellDataLen; decide)
    (by decide) (by decide +kernel) (by decide)
    (by
      have e : cellFuel Escrow.cls.K.sg (cellPre reg Escrow.cls.K.sg) (cellPost escrowShape) Escrow.cls.k
          Escrow.cls.prog =
        cellFuel Escrow.cls.K.sg (cellPre ⟨0, 0, 0, 0⟩ Escrow.cls.K.sg) (cellPost escrowShape)
          Escrow.cls.k Escrow.cls.prog := rfl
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
  refine ⟨fun r hr hn => (hacc pass r hr).1 ((escrow_named kc r.st r.results).mpr hn),
    fun r hr hn => (hacc pass r hr).2 (fun h' => hn ((escrow_named kc r.st r.results).mp h')),
    hrej pass⟩

#assert_std_axioms escrow_bpfExecute

end SolanaLift.Compile.Bushel
