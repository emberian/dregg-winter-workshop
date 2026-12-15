# Where can an interrupted job resume?

A participant can have three separate facts about one operation. An effect may have happened, a party may have seen its receipt and the next process may have saved a copy. The failure mode shared by paid inference, dispute upload and a worker tab is collapsing these into a success flag.

## Exercise every interruption boundary

Use the [offline transcript checker](review-node.py) to define a regression contract for an ordered, single-operation recovery path. Run `python3 -B docs/notes/review-node.py` to regenerate the pilot. The pilot compares two **abstract** restart algorithms. One repeats work from the caller's last durable receipt. The other first obtains matching evidence of already applied work from the role that owns each effect. The latter assumes the original operation reference survived the caller's crash and independent recovery is possible.

| Source lead | Ordered effects to instrument | Modeled cuts | Duplicate attempts if only the caller remembers |
| --- | --- | ---: | ---: |
| [Paid handoff](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/client_resume.rs#L536) R011-3 | Durably record transfer packet, retire donor, link successor | 10 | 6 |
| [Court upload](../../dreggference/crates/dreggference-node/src/stream_dispute.rs#L1668) R019-1 | Open job, write two ordered pieces, confirm acceptance | 13 | 8 |
| [Worker tab](../../dreggference/crates/dreggference-node/src/http_node.rs#L7027) R031-1 | Fund, consume local nullifier, register escrow for service | 10 | 6 |

All 33 modeled cuts reconciled with retrievable receipts. The 20 duplicate attempts are a property of the naive comparison, not a measured failure rate or observed double payment. A host may refuse a duplicate and leave the user stuck. For the paid handoff, a separately retained transfer packet is a proposed prerequisite. Today the donor persists a digest before the successor write, and that digest cannot recreate a lost packet.

**Counterexample.** The court opens a job and accepts only the first write. A restart that observes merely the job's existence skips all remaining writes. An identifier and a boolean are insufficient. The relevant evidence is the authenticated upload position and a binding to the planned bytes.

## Use the checker with real effects

Pass a JSON file containing a list of cases to the same command. Export events from the local host, independent observer and durable journal respectively. Use opaque per-test aliases. Do not log private payment words, keys or notes.

```json
[
  {"label":"receipt lost after application", "effects":["fund"],
   "events":[["apply","fund","r1"],["restart","",""]], "expect":"unresolved"},
  {"label":"recover from independent observation", "effects":["fund"],
   "events":[["apply","fund","r1"],["restart","",""],["observe","fund","r1"],
             ["persist","fund","r1"],["complete","fund","r1"]]}
]
```

Instrument the actual API at each boundary, interrupt a child process, reopen with only the participant's promised files and reconstruct the trace independently of its status display. Count the first unresolved effect, blocked successor actions, retained bytes, repeated packet fees and elapsed time. Add an explicit replay outcome when the host reissues an existing receipt. Only genuinely new host effects should emit `apply`. The checker assumes a total order and monotone local host. It cannot validate signatures, network confirmations or fork choice.

The first practical replay test should target [the flash-swap timeout](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L3993). A missing reply after submission can lead to stage cleanup under the same branch as a definite rejection. In contrast, the related JoinSplit mirror failure now includes the confirmed signature and an explicit reconciliation state in `mirror_error`. Model transport uncertainty before expanding retries.
