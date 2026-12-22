-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Path.ClosePath
import SolanaLift.Path.CheckedPath

/-!
Evaluate the CloseAccount certificate (`SolanaLift.Path.closeCheck`) on a program.

`solana-close-path ../programs/spl_token.so [plain|native|plain-alt|native-alt]` runs it for each kind of close (wrapped SOL or not, by the owner or a close
authority) and for destinations and authorities of several data lengths, with the instruction's data address in `r2` or
zero there, and prints the units of each path. It exits with 1 when a check fails. The units and the branch directions are
the ones the executor finds with an example input as its oracle; the check itself (`closePath_of_check`) uses no example.
-/

open Trjitt Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.Sym Trjitt.Decompile.SplToken SolanaLift.Path SolanaLift.CutRun

def le (n k : Nat) : List UInt8 := (List.range k).map fun i => UInt8.ofNat (n / 256 ^ i % 256)
def nothing (n : Nat) : List UInt8 := List.replicate n 0
def someKey (x : Nat) : List UInt8 := (List.range 32).map fun i => UInt8.ofNat (x * 7 + i)

def record (signer writable : Bool) (key owner : List UInt8) (lamports : Nat) (data : List UInt8) : List UInt8 :=
  [255, flagByte signer, flagByte writable, 0] ++ nothing 4 ++ key ++ owner ++ le lamports 8 ++ le data.length 8 ++ data ++
    nothing (10240 + (8 - data.length % 8) % 8 + 8)

def tokenData (k : CloseKind) : List UInt8 :=
  someKey 9 ++ someKey 3 ++ le (if k.native then 77 else 0) 8 ++ nothing 36 ++ [1] ++
    (if k.native then le 1 4 ++ le 2039280 8 else nothing 12) ++ nothing 8 ++ (if k.alt then le 1 4 ++ someKey 5 else nothing 36)

/-- An input that takes the path: the destination has `d` bytes of data, the authority `a`. -/
def example_ (k : CloseKind) (d a : Nat) : ByteArray :=
  let token := Svm.Pubkey.tokenProgram.bytes.data.toList
  ⟨(le 3 8 ++ record false true (someKey 1) token 2039280 (tokenData k) ++ record false true (someKey 2) (nothing 32) 1000000 (nothing d) ++
    record true false (someKey (if k.alt then 5 else 3)) (nothing 32) 5000000 (nothing a) ++ le 1 8 ++ [9] ++ token).toArray⟩

def main (args : List String) : IO UInt32 := do
  let (path, only) ← match args with
    | [p] => pure (p, none)
    | [p, k] => pure (p, some k)
    | _ => throw (IO.userError "usage: solana-close-path <spl_token.so> [plain|native|plain-alt|native-alt]")
  let c ← match certifyChecked (← IO.FS.readBinFile path) with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"program: {e}")
  let mut bad := 0
  for native in [false, true] do
    for alt in [false, true] do
      if only.any (· != (if native then "native" else "plain") ++ (if alt then "-alt" else "")) then continue
      for (d, a) in [(0, 0), (165, 0), (0, 165)] do
        for withData in [false, true] do
          let k : CloseKind := ⟨native, alt⟩
          let S : SolanaLift.Path.Shape :=
            { accounts := [.acct false true false 165, .acct false true false d, .acct true false false a], ixLen := 1, pointers := false }
          let r2 := if withData then UInt64.ofNat (Svm.inputRegionStart.toNat + S.ixOff) else 0
          -- The program may write the closing account's data, and the destination's when that is a token account too.
          let sh := leafShape S (fun i => i == 0 || i == 1 && d == 165) r2
          let b := example_ k d a
          let found := run (closeCtx c.image c.prog sh S.known) (some (spaceEnv c.prog b [])) (fun _ => false) 1000 1000
            (runSt c.prog sh []) [] []
          let name := s!"native={native} alt={alt} destination={d} authority={a} r2={withData}"
          match found with
          | .ok (.exit final, _, conds) =>
            let hints := conds.reverse.filterMap fun | .jcc _ _ _ _ t => some t | .call _ => none
            let h₂ := 8 + (165 + 3 + 10336) + (Layout.aligned d + 10336)
            if closeCheck c.image c.prog sh S.known k S.size 10512 h₂ S.ixOff final.used 1000 hints then
              IO.println s!"certified: {name}: {final.used} units, {conds.length} conditions"
            else
              IO.println s!"REFUSED: {name}"; bad := bad + 1
          | .ok (.next σ, _, _) => IO.println s!"stopped at pc {σ.pc}: {name}"; bad := bad + 1
          | .error e => IO.println s!"no run: {name}: {e}"; bad := bad + 1
  return if bad = 0 then 0 else 1
