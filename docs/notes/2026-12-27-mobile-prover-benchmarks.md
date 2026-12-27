# Provers on one thread of a phone, and the memory of child proofs

Measurements of 27 December 2026. "Phone" here is headless Chromium 151 on a
server of the workshop pool (dregg-burst-5), pinned to one core with
`taskset -c 0` and without cross-origin isolation, so without wasm threads.
No phone was measured. The machine was shared, and times vary with its load.

## In the browser, before any change

Source `0f656b7ef`, one process for each table, three rounds a job.

| Job | Time | Proof or message | wasm memory after it |
| --- | --- | --- | --- |
| Private spend, Pool5Spend v5, Standard128 | 2.2 to 2.8 s | 179,816 B | 48.1 MiB |
| Private spend, Pool5Spend v5, Everyday80 | 2.5 to 3.8 s | 106,072 B | 44.8 MiB |
| Sealed order, CompactDarkOrder K = 4 | 0.7 ms warm, 7.6 ms first | 1,866 B with framing | 1.25 MiB |
| Sealed order, CompactDarkOrder K = 5 | 0.8 ms warm, 2.3 ms first | 2,186 B with framing | 1.25 MiB |
| One seat of three, `aurora_dealerless_trio`, 48 orders, 15 rounds | 201.3 ms | 1.87 MB sent, 5.61 MB received | 31.25 MiB |
| SSQFLOW2 (spend and flow admission), Standard128 | 24.7 to 26.0 s, one round 52.9 s | 619,936 B | 548.8 MiB |
| SSQFLOW2, Everyday80 | 25.2 to 27.0 s | 425,168 B | 599.6 MiB |

The spend's 2.20 to 2.32 s are its second and third rounds. Wasm memory never
shrinks, so a page that has made one SSQFLOW2 proof keeps that much. The
renderer process reached 200 MiB with a spend and 706 to 725 MiB with SSQFLOW2.

## SSQFLOW2 is still over 512 MiB

A first attempt lowered the piece sizes of the commitment for wasm32
(`WHOLE_CODE_BITS` 26 to 21, and its neighbours in `pcs.rs`) and released
witnesses earlier. The proofs were the same bytes, and the memory was not
under 512 MiB:

| Run | Before | After |
| --- | --- | --- |
| Standard128, prewarmed | 548.8 MiB | 527.1 MiB |
| Standard128, not prewarmed | 548.4 MiB | 549.3 MiB |
| Everyday80, prewarmed | 599.6 MiB | 546.1 MiB |

That change is not on main. A trace of the live blocks at the peak
(Standard128 in node, 428.6 MiB live of 569.5 MiB of memory) shows no large
transform buffer. The largest blocks are

* two tables of 65.7 MiB of the integer multiplier's bit batching, each made by
  `concat` from pieces that are live beside it, then folded into new tables
* the compiled row program, 52.4 MiB
* the circuit's terms, 32.0 MiB for 19 MiB in use, since the vector grew by doubling
* two copies of the unpacked template, 20.4 MiB each

A change of those four is written and waits for its measurement (lane
`opus-phone-one-thread-diet`).

## Child proofs, native

A prover kept a code of up to `2^29` words (4 GiB) from the commitment to the
opening. With `KEPT_CODE_BITS = 28` a code of `2^29` words is evaluated again
at the queried places. Peak resident memory on dregg-burst-2, at `c437107d8`,
a fresh process for each row:

| Phase | Threads | Kept to `2^29` | Kept to `2^28` |
| --- | --- | --- | --- |
| Open child | 1 | 5,537,132 KiB, 13.8 s of CPU | 1,473,364 KiB, 18.2 s of CPU |
| Open child | 8 | 5,583,168 KiB, 17.4 s of CPU | 1,522,744 KiB, 22.6 s of CPU |
| Small and open child, then the closing's run | 1 | 5,547,312 KiB | 1,534,376 KiB |
| Small and open child, then the closing's run | 8 | 5,583,636 KiB | 1,523,792 KiB |

All proofs are the same bytes on both sides. Making the children now peaks at
1.5 GiB and costs about 30 % more CPU for the open child.

The later phases do not depend on that constant. `ad59062b92`, which streams the
commitment of the closing and the fold, is what lowered them. On `75188df371`,
which has it, with 8 threads on the same machine:

| Phase | Kept to `2^29` | Kept to `2^28` |
| --- | --- | --- |
| Open child | 5,583,008 KiB | 1,518,436 KiB |
| Closing | 1,745,712 KiB | 1,751,316 KiB |
| Fold | 1,788,748 KiB | 1,762,856 KiB |
| Root | 4,241,404 KiB | 4,245,132 KiB |

These four proofs and the small child's are the same bytes on both sides too.
The root is now the largest, at 4.0 GiB. Releasing the execution's buffers and
the child proofs earlier, through five more files, moved no row by more than the
noise at `c437107d8` and was left out.
