-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Life

/-!
# Calls of the token program

`token`: `Transfer` (tag 3) and `Burn` (tag 8) take the account debited, the other account and whose word it is, and an amount. That is a wallet, which signs the transaction, or the vault, for which the
program signs by the vault's seeds (`signs_with_vault`). `authority` gives an authority over an account to another (tag 6), and `newAccount` makes a token account of one that the program has (tag 18). These two and `tokenBy` are told which of the two token programs it is.
-/

namespace SolanaLift.Vault
open Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-- Where the token program's address is written to call it. -/
def tokenAt := own + 1160

def tTransfer := 3
def tAuthority := 6
def tBurn := 8
def tNewAccount := 18

/-- `TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`. -/
def token22Key : List UInt64 := Crossing.tokenKeys.getD 1 []

/-- The vault's seeds, by which the program signs for it. -/
def vaultSeeds (v : E) : Stm :=
  let s (i : Nat) (a n : E) : Stm := .st .b8 (lit seedsAt) (16 * i) a ++ .st .b8 (lit seedsAt) (16 * i + 8) n
  .all [s 0 (v + lit aData) 8, s 1 (v + lit (aData + Life.vAuthority)) 32, s 2 (v + lit (aData + Life.vNamespace)) 32, s 3 (v + lit (aData + Life.vBump)) 1]

def tokenId (key : List UInt64) : Stm := .all <| key.zipIdx.map fun (w, i) => put (tokenAt + 8 * i) (.lit w)

/-- `amount` tokens from `a` to `b`, or of `b`'s kind burnt, by the word of `who`: a wallet that signs, or the vault. -/
def tokenBy (key : List UInt64) (tag : Nat) (a b who amount : E) (vault : Bool) : Stm := .all [
  tokenId key, ixAccount 0 a true false, ixAccount 1 b true false, ixAccount 2 who false true, .st .b1 (lit ixData) 0 (lit tag), .st .b8 (lit ixData) 1 amount,
  if vault then vaultSeeds who else .skip, invoke (lit tokenAt) 3 9 (if vault then some 4 else none)]

def token (tag : Nat) (a b who amount : E) (vault : Bool) : Stm := tokenBy Life.tokenKey tag a b who amount vault

/-- The authority of the kind `kind` over the account `a`, which `who` has, goes to the 32 bytes at `to`. -/
def authority (key : List UInt64) (a who : E) (kind : Nat) (to : E) (vault : Bool) : Stm := .all [
  tokenId key, ixAccount 0 a true false, ixAccount 1 who false true, .st .b1 (lit ixData) 0 (lit tAuthority), .st .b1 (lit ixData) 1 (lit kind), .st .b1 (lit ixData) 2 1, copy 32 (lit ixData) to 3 0,
  if vault then vaultSeeds who else .skip, invoke (lit tokenAt) 2 35 (if vault then some 4 else none)]

/-- `a` is a token account of `mint` whose owner is the 32 bytes at `owner`. -/
def newAccount (key : List UInt64) (a mint owner : E) : Stm := .all [
  tokenId key, ixAccount 0 a true false, ixAccount 1 mint false false, .st .b1 (lit ixData) 0 (lit tNewAccount), copy 32 (lit ixData) owner 1 0, invoke (lit tokenAt) 2 33 none]

/-- The account is somebody's and not this program's, so what a token program writes in it is in no record. -/
def notOurs (r : Nat) (a : E) : Stm := differ r 32 a pid aOwner 0 ++ nonzero r 32 a aOwner

end SolanaLift.Vault
