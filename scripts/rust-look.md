# Quick Rust diagnostics

Run `lb look path/to/file.rs` after an edit. Name all files that need to change together.
Without paths it reads your dww file locks. Use `--as COPY PATH` for a private copy.
A question never changes your lb workspace or the pool base.

* Exit 1 prints the path, line, column and a new error. `scripts/check.py change` asks about
  its exact Git candidate before scheduling a build and stops on a complete red.
* Exit 0 means the quick look found nothing. Borrow checking, lifetimes and tests still need
  the build. A miss is never a green verdict.
* Exit 2 means skipped. The regular checks go ahead on a skip, a timeout or a service failure.
  A preflight has eight seconds for the pool. The standalone client allows 23 seconds.
  A busy box can decline immediately so the client can try another box.

`lb look --references FILE:LINE:COLUMN` lists workspace locations.
`lb look --rename NEW FILE:LINE:COLUMN` writes a unified diff to stdout. Both take
one-based UTF-16 coordinates. Review the diff against the printed base and your buffers,
especially after a move across crates. Neither command writes any edit. The input file
must exist on the pool generation. `lb look --box dregg-burst-3 --status` shows which
generation answers while the next one loads.

## What is checked

The service opens the base texts and asks for references **before** applying edits, so it
can find users of a removed name. It walks the old document symbols intersecting changed
lines, spending up to 1.5 seconds on references to at most three symbols. It checks at most
three distinct direct user files. The output reports symbols searched and user files
checked out of those found. New items have no old references. There is no transitive search.

All changed buffers go into one rust-analyzer session. The service compares severity-one
pull diagnostics by file, code and message, preserving multiplicity across line shifts.
When the candidate's parent differs from the pool, a potential red is compared with
the parent versions of those files too. The client drops findings in stale callers and
outside candidate hunks in files that have moved on. Other dependencies still come from
the printed pool base. A changed Cargo graph, build script, module declaration, path
attribute, include directive, new file or deletion gets a named refusal. Limits are
12 changed files and 12 MiB of JSON.

The blocking list is syntax errors, unknown fields (E0609)
and type mismatches (E0308) between primitive types including string references.
General type mismatches, missing match arms, unknown names and methods, trait failures,
argument counts and struct initializer errors are off. Different API versions produced false alarms
in those categories. Never promote all experimental diagnostics to blockers.

## Pool operation

From the workshop checkout run `scripts/rust_look_install.sh dregg-burst-N` once per
configured pool host. This installs the pinned rust-analyzer and Rust sources and starts
a 16-hour transient systemd service. On a running service, query code reloads at the next
request. Supervisor changes take effect on the next start. The group leader is recorded
in `/run/dww-look/leader.pid`. Use `journalctl -u dww-look.service` for startup times
and `/sys/fs/cgroup/lblook.slice/memory.events` for memory pressure.

A private btrfs snapshot of `/srv/ws/dww/current` is bound at `/w/dww` in a private
mount namespace. Cargo and proc macros load from that generation. Only the base is
built. The service has no TCP listener. SSH carries JSON to a private Unix socket.
Questions serialize, restore old buffers in a finally block and close them even on
cancellation. The next generation starts beside the old one. The server switches between
requests after rust-analyzer reports quiescence and answers a workspace symbol probe.
The slice caps the entire handover at 7,600 MiB with no swap, CPU weight 500 versus
100 for builds, and a six-core service quota. Full cache priming consumed over 6 GB
per generation on its own. The service instead primes two frequently edited files
when memory permits and defers reference indexing until the prior generation exits.

## Measurements on December 27, 2026

The replay used rust-analyzer 1.99.1 on pool base `32c6dc04e`. The source window began
December 26 at 18:00 EST. Times below include SSH from the Mac, with no build queue.

| Sample | Answered | Red | Median | 90th percentile |
| --- | ---: | ---: | ---: | ---: |
| 50 compiler failures, burst-2 | 38 | 7 | 3.32 s | 9.11 s |
| 131 compiled file versions, bursts 1, 2, 3, 5 and 7 | 130 | 0 | 3.00 s | 8.22 s |

The failures came from 38 desk tickets and 12 pool logs. One candidate was still in
Git, two files were retained in pool workspaces, 38 used the closest matching
revision or desk base and seven used logged source spans. Where necessary, the replay
restored lines printed by rustc. Two unclosed delimiters lacked enough source to
reconstruct. Ten questions were refused for graph changes. The other 38 returned
diagnostics. These are partial reconstructions against a different base, so the counts
measure this replay and cannot establish compiler recall. Six syntax failures and one
integer mismatch matched the logs. Their median was 3.90 seconds, with six of seven
under the preflight budget.

For controls, take distinct changed Rust files from burst-5's successful
`build-*.log.json` batches with a non-fresh compiler artifact for their target.
Replay one historical file per path over the pool generation, excluding unchanged
files and module moves. This deliberately exposes dependency drift. The initial broad
filter gave 37 false reds in 101 answered cases. After narrowing, one of 131 attempts
timed out and none of the 130 answers was red. The sample was used to choose the
filter. It is not a holdout. The raw log IDs, file versions, outcomes and timings
are in the lane's `~/claude-tmp/astra-rust-look/replay.tsv` on the Mac.

A second set used 126 different compiled file versions on `82c9bdf59` on bursts 2
and 3. There were 110 answers (4.42 seconds median), ten busy replies and six timeouts.
The only false red came from `markets.rs` in successful build `1227-044237r-6c6fcc1f1`.
It lacked an arm for the `KernelFloor` variant present on the newer base. E0004 was
switched off during this run on every host and added to the exclusion test. A warm
repeat of that file on burst-5 returned no finding in 1.26 seconds. None of the seven
failure hits above depended on E0004.

Separately, returning a string from a function declared to return `u8` in `till.rs`
stopped `check.py change` on burst-5 in 6.8 seconds including planning, 1.60 seconds
in the warm service on `82c9bdf59`. A signature change in `clearing_fee`
on burst-5 reported three errors across two unedited callers. A warm `FlowLadder`
query on `82c9bdf59` returned 63 references in 0.18 seconds on that server. A rename
preview touched 21 files across crates in 0.12 seconds and passed `git apply --check`
on the matching pool generation. Cold reference indexing can exceed the request budget.

During the next pool update, burst-2 answered a references query on `32c6dc04e`
in 0.18 seconds while `82c9bdf59` loaded. The journal recorded the replacement
ready after 160 seconds. The old snapshot was removed three seconds later, only
the new analyzer and its two proc-macro helpers remained, and the slice recorded
zero OOM kills. On an abnormal shutdown the supervisor fails the service so
systemd drains its control group before restarting and reclaiming old snapshots.

## The compile look of a landing

`scripts/check.py change land` asks a pool box for a real `cargo check` of the workspace's libraries and
programs, and then of the tests of the crates that it touches, before it pushes Rust (`scripts/rust_compile_look.sh`). It sends the script and the candidate's
diff, so nothing is installed. A built tree a box follows main in `/srv/ws/dww/compile-look` (`WARM=1` brings it to a commit), and an
answer costs what the change makes the compiler do again. On burst-3 and burst-7 a change of nine files
took 15 and 27 seconds. The commit of 16:29 that stopped `panzk-ledger` gave three of its errors.

* Red names errors that the parent does not have. `CHANGE_LOOK=0` pushes nevertheless.
* No answer within 75 seconds, no free tree and no box are no red. The landing goes on.
* Tests of other crates, Wasm crates and programs outside the workspace are left to the watch on main and the integrator.
