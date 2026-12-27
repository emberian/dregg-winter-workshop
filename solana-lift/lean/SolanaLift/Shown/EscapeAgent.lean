-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeShare

/-! A payment that a sovereign agent's episode decided to send on Solana (`Way::Above`).
The terms open the agent's key (`solana-squared.vk.agent/v1`), and the full `Agent::to_bytes()`
layout opens its commitment (`solana-squared.agent/v1`). Only `Way::Above` dues are payable,
and only to the exact 32-byte Solana address recorded in `Due.to`. -/
namespace SolanaLift.Shown.EscapeItem.AgentOut
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes
open SolanaLift.Vault.Crossing (xAt xLeft xAmount)

set_option autoImplicit false

def op := 31
def base := own + 15000
def aTag := base
def aCnt := base + 8
def aN := base + 16
def aIdx := base + 24
def aDue := base + 32
def aRules := base + 40
def aDoes := base + 48
def aInner := base + 56
def aKind := base + 64

def takeBytes (n : E) : Stm := .all [
  must 1503 (le n (at_ xLeft)), put xAt (at_ xAt + n), put xLeft (at_ xLeft - n)]

def takeU64 (dst : Nat) : Stm := .all [
  must 1503 (le 8 (at_ xLeft)), put dst (w8 (at_ xAt)), put xAt (at_ xAt + 8), put xLeft (at_ xLeft - 8)]

def takeVec (width : Nat) : Stm := .all [
  takeU64 aCnt, must 1504 (le (at_ aCnt) (.bin .div (at_ xLeft) (lit width))), takeBytes (at_ aCnt * lit width)]

def skipOpt (n : Nat) : Stm := .all [
  takeU64 aTag, must 1505 (le (at_ aTag) 1), .unless (eq (at_ aTag) 0) (takeBytes (lit n))]

def skipWhom : Stm := skipOpt 50
def skipAmount : Stm := .all [takeU64 aTag, must 1505 (le (at_ aTag) 1), takeBytes 8]

/-- Parse one `Does` entry in a `Mind::Reflex` rule. `SoonPortHeader` is 8 + 8 (mode ≤ 1) + 162 bytes. -/
def skipDoes : Stm := .all [
  takeU64 aTag, must 1506 (le (at_ aTag) 7),
  .ite (le (at_ aTag) 1) (.all [skipWhom, skipAmount]) <|
  .ite (eq (at_ aTag) 2) (.all [skipWhom, takeVec 8, skipAmount]) <|
  .ite (eq (at_ aTag) 3) (takeBytes 8) <|
  .ite (eq (at_ aTag) 4) (takeBytes 50) <|
  .ite (eq (at_ aTag) 5) (.all [takeBytes 8, takeU64 aTag, must 1506 (le (at_ aTag) 1), takeBytes 162]) <|
  .ite (eq (at_ aTag) 6) (.all [takeBytes 50, skipAmount]) <|
  .all [skipWhom, takeU64 aInner, must 1506 (le (at_ aInner) (.bin .div (at_ xLeft) 24)),
    .unless (eq (at_ aInner) 0) <| .loop (.all [takeBytes 8, skipAmount, put aInner (at_ aInner - 1)]) (ne (at_ aInner) 0)]]

def skipMind : Stm := .all [
  takeU64 aTag, must 1507 (le (at_ aTag) 1),
  .ite (eq (at_ aTag) 1) (takeBytes 50) <| .all [
    takeU64 aRules, must 1507 (le (at_ aRules) (.bin .div (at_ xLeft) 32)),
    .unless (eq (at_ aRules) 0) <| .loop (.all [
      skipOpt 8, takeBytes 16,
      takeU64 aDoes, must 1507 (le (at_ aDoes) (.bin .div (at_ xLeft) 16)),
      .unless (eq (at_ aDoes) 0) <| .loop (.all [skipDoes, put aDoes (at_ aDoes - 1)]) (ne (at_ aDoes) 0),
      put aRules (at_ aRules - 1)]) (ne (at_ aRules) 0)]]

def skipLetters : Stm := .all [
  takeU64 aN, must 1508 (le (at_ aN) (.bin .div (at_ xLeft) 66)),
  .unless (eq (at_ aN) 0) <| .loop (.all [takeBytes 50, takeVec 8, takeBytes 8, put aN (at_ aN - 1)]) (ne (at_ aN) 0)]

def skipCut : Stm := .all [
  takeU64 aTag, must 1508 (le (at_ aTag) 1),
  .unless (eq (at_ aTag) 0) <| .all [
    takeBytes 8, skipLetters, takeU64 aTag, must 1508 (le (at_ aTag) 1),
    takeBytes 24, takeVec 16, takeVec 16, takeBytes 8]]

/-- Body after the holding account opening: `terms_len : u32`, `terms_bytes`, `agent_bytes`.
No separate signer is required because `dat dTo` is pinned to `Due.to[0..32]` of the chosen `Way::Above` payment. -/
def take : Stm :=
  let tn := w4 (at_ Out.oSaid)
  publicShare <| .all [
    Crossing.next 1500 Out.oSaid 4, must 1500 (le tn (at_ xLeft)),
    framed "solana-squared.vk.agent/v1" [(at_ xAt, tn)], same 1501 32 (lit lanes) (lit Out.oVk),
    put xAt (at_ xAt + tn), put xLeft (at_ xLeft - tn),
    framed "solana-squared.agent/v1" [(at_ xAt, at_ xLeft)], same 1502 32 (lit lanes) (lit Out.oCm),
    skipMind, takeVec 8, takeBytes 8, skipLetters, skipCut, takeBytes 24, skipOpt 8,
    takeU64 aN, must 1510 (lt (w8 (dat dSelector)) (at_ aN)), must 1510 (le (at_ aN) (.bin .div (at_ xLeft) 74)),
    put aIdx 0,
    .loop (.all [
      must 1511 (le 58 (at_ xLeft)), put aDue (at_ xAt), takeBytes 58,
      takeU64 aKind, must 1511 (le (at_ aKind) 3),
      .ite (eq (at_ aKind) 2) (takeVec 8) (.unless (ne (at_ aKind) 3) (takeBytes 16)),
      takeBytes 8,
      .unless (ne (at_ aIdx) (w8 (dat dSelector))) <| .all [
        must 1512 (eq (at_ aKind) 1),
        same 1513 32 (dat dTo) (at_ aDue),
        put xAmount (w8 (at_ aDue) 50),
        must 1514 (lt (at_ xAmount) limit)],
      put aIdx (at_ aIdx + 1)]) (lt (at_ aIdx) (at_ aN)),
    skipOpt 58, takeVec 24,
    takeU64 aN, must 1516 (le (at_ aN) (.bin .div (at_ xLeft) 66)),
    .unless (eq (at_ aN) 0) <| .loop (.all [takeBytes 50, takeVec 16, takeBytes 8, put aN (at_ aN - 1)]) (ne (at_ aN) 0),
    must 1519 (eq (at_ xLeft) 0),
    namedShare "SSQEAGNT"]

end SolanaLift.Shown.EscapeItem.AgentOut
