-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.RowService
import Dsig.Tactics.StdAxioms
open Dreggference.RowService Quotes

-- Audit every theorem in the service namespace, including auxiliary lemmas.
open Lean in
run_meta do
  let mut count := 0
  for (name, ci) in (← getEnv).constants do
    if (`Dreggference.RowService).isPrefixOf name && ci.isTheorem then
      Dsig.Tactics.StdAxioms.ensureStdAxioms name
      count := count + 1
  if count == 0 then throwError "no service theorems found"
  IO.println s!"audit {count}"

def emit (tag : String) (xs : List Nat) : IO Unit :=
  IO.println <| tag ++ " " ++ String.intercalate " " (xs.map toString)

def encodeOffer (o : Offer) :=
  [o.total, o.capitalBps, o.uploadBps, o.deadline, o.reserve, o.writerFloat, o.closerFloat]

def bookCase (r : Request) (book : List Offer) : IO Unit := do
  let head := [r.budget, r.now, r.minSlots, r.rent, r.setup, r.perSlot, r.upload, r.finish,
    r.lost, r.sweep, r.wins, r.races, r.expiries]
  let indexed := book.zipIdx.map fun (q,i) => { q with id := i+1 }
  let winner := ((choose r indexed).map Offer.id).getD 0
  emit "book" (head ++ [winner] ++ book.flatMap encodeOffer)

open Adversary in
def riskCases : IO Unit := do
  for risk in [0, 5000, 145000, 3000000] do
    let policy : Policy := ⟨2^100, fun _ => risk, fun _ _ _ => true⟩
    let mut s := start
    emit "reset" [risk]
    for i in [0:80] do
      let terms : Terms := ⟨5000, if i%7 == 0 then 2926080 else 0,
        if i%4 == 0 then 25000 else 0, 500, if i%3 == 0 then 5500 else 0⟩
      let serial := s.next
      let before := s.account 0
      let next := step policy s (.issue 0 serial terms)
      let accepted := decide (next.next > s.next)
      emit "issue" [serial, terms.fee, terms.onSuccess, terms.onFailure, terms.margin,
        terms.advance, required before risk terms, accepted.toNat,
        Portfolio.committed (next.account 0)]
      s := next
      if accepted then
        let success := i%2 == 1
        let finalState := step policy s (.finish 0 serial (if success then .success else .failed))
        emit "finish" [serial,success.toNat,Portfolio.committed (finalState.account 0)]
        s := finalState

def main : IO Unit := do
  riskCases
  for cap in [1:10] do
    for n in [1:cap+1] do
      let init := List.range n
      for rotate in [false,true] do
        let arrivals := if rotate then [0,n,n+1] else [n,n+1]
        let result := Rotation.tick cap init arrivals
        emit "queue" ([cap,n,rotate.toNat] ++ result)
  let m := 2^64-1
  emit "bond" [Reserve.bond, Reserve.reward]
  for x in [0,1,10000,50000,1000000000,m] do
    for rent in [0,1,10000,x,m] do
      for gift in [0,1,rent/2,rent,m] do
        for floor in [0,1,329600,x,m] do
          let ok := decide (rent - gift ≤ x)
          emit "advance" [x,rent,gift,floor,ok.toNat,if ok then Reserve.advance x rent gift floor else 0]
  for t in [0,1,2,9999,10000,10001,3338128,3338129,3499999,3500000,3500001,m-1,m] do
    for a in [0,1,200,600,4999,5000,9999,10000,65535] do
      for b in [0,1,200,600,4999,5000,9999,10000,65535] do
        let x := Fees.feeShares t a b
        emit "split" ([t,a,b] ++ (match x with
          | none => []
          | some s => [s.capital,s.upload,s.closer]))
  for (a,b) in [(0,0),(1,2),(200,600),(4999,5000),(0,9999),(9999,0),(9999,1),(65535,65535)] do
    for (x,y,z) in [(0,0,0),(1,2,3),(5000,105000,3071080),(0,0,m),(m,0,0),(0,m,0),
        (0,0,1),(0,0,2),(0,0,3),(0,0,10000),(m/3,m/3,m/3)] do
      let n := Fees.minimum a b ⟨x,y,z⟩
      -- The absent tail means infeasible. A present zero is a distinct result.
      emit "minimum" ([a,b,x,y,z] ++ (if n > m then [] else [n]))
      for (g,f) in [(0,0),(1,0),(3500000,3500001),(43000000,39500000),(m,0),(m,m)] do
        let y' := Fees.exitRange a b ⟨x,y,z⟩ g f
        emit "exit" ([a,b,x,y,z,g,f] ++ (match y' with
          | none => []
          | some (lo,hi) => [lo,hi]))
  let huge := 2^32-1
  for wins in [0,1,9,10,11,huge] do
    for races in [0,1,9,10,huge] do
      for perSlot in [0,124,125,128,m] do
        let r := {ordinary with wins, races, perSlot}
        bookCase r [discount, premium, demo]
        bookCase r [{demo with deadline := m, total := m}, demo, demo]
        bookCase {r with budget := m, expiries := huge} [{demo with deadline := m, total := m}]
  for r in [ordinary, {ordinary with minSlots := 0}, {ordinary with now := 399},
      {ordinary with now := 400}, {ordinary with now := m}, {ordinary with sweep := 15000},
      {ordinary with budget := 3499999}, {ordinary with upload := m}, {ordinary with setup := m}] do
    bookCase r []
    bookCase r [{demo with reserve := 1}, {demo with writerFloat := 105000},
      {demo with closerFloat := 3071079}, {demo with uploadBps := 9800}, demo, demo]
