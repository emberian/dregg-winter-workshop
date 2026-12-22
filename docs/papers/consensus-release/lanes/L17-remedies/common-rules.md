## Rules
- Plain sentences. Tag every claim [READ paper §/Table/Theorem] (abstracts do not count as READ of a result), [RAN], or [INFERRED].
- Papers are already converted to text in <scratch> (YEAR-NUMBER.txt). Originals: ~/archive/IACR-eprint-mirror/YEAR/NUMBER.pdf. Read the papers in full where they matter (intro, technical overview, construction, theorem statements, parameter/efficiency sections, tables); skim proofs only to check what is assumed. Use grep/sed -n to navigate; do not dump whole files at once.
- Web only if essential: `python3 ~/swarm/research.py kagi "query" -n 10`, at most 3 searches. eprint PDFs are Cloudflare-gated; do not fight it, just note what you could not get.
- Read-only everywhere except your own output file. You may run tiny Python arithmetic with `python3 -I`. No lean/lake/cargo/rustc/gcc/clang builds.
- Do NOT write report files other than the one named output file. Your final message is your findings (the parent reads it); also save the same text to the named file.

## Stopping processes: exact PIDs only, never a pattern (incident 2026-10-10; orphans 2026-12-12)

A subagent ran `pkill -f "cat" -u ember` to clear its own stuck `cat`. `-f` matches the whole
command line, every app lives under `/Appli**cat**ions`, and 44 of my apps and agents got SIGTERM.
- **Never kill by pattern.** No `pkill -f <anything>`, no `pkill -x <bare word>`, no `killall`, no `kill -u`.
- **Launch so the PID file is enough.** Every detached job has a time limit and is its own process
  group, and its PID file holds the group leader, not a wrapper:
  `nohup setsid timeout 2h <cmd> > job.log 2>&1 & echo $! > job.pid` (the Mac has no `setsid`: `set -m`
  in bash gives a background job its own group). Stop it with `kill -- -"$(cat job.pid)"`, which takes
  its children too.
- **An orphan of your own job may be stopped by its exact PID** when its PID file is lost or named a
  wrapper: read `ps -o pid,etime,args -p <pid>` immediately before, confirm the command line sits in
  your own lane or scratch directory, `kill <pid>`, and say what you stopped. One PID you have read,
  never the output of a search.
- Anything you cannot show is yours: tell me instead.
- If you must look first, `pgrep -fl` and read the list; it is never the argument to a kill.
- Every subagent brief you write quotes this block verbatim.
