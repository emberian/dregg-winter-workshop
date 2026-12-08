# Recheck at HEAD d2b45638 (commit 527db26b) - gpu client / binwire lane
Paths under dreggference/crates/dreggference-node/src/. binwire.rs, admissibility.rs, inference.rs are unchanged by 527db26b (git diff --stat empty).

| # | finding | status | now at | fix correct? | test | new issues |
|---|---|---|---|---|---|---|
| 1 | tab pays with no disputable receipt | FIXED for CLI and attach path; PARTLY for the library | dpw_packed_gpu.rs:1292-1305 (attach_tab_payer refuses unless qauth Some AND expected_mldsa44_pk_hash Some), :1915 (no stream receipt -> reject when payer present), cli_total.rs:553-565 (--tab-session needs --dispute-keypair and a pin), :902 (--program-id needs pin) | Mostly. `tab_payer` is only set in attach_tab_payer (:1352), so no constructor skips it. Bypasses: `cfg.allow_unbacked_dev_payment: bool` (pub, :416, default false :435) turns both gates off; `pay_tab_tick` is `pub` (:1663) and pays any frame with no check; nothing stops a library caller attaching with `slot_clock: None`. Pin zero is refused (:1111-1117). | CLI: cli_total tests at ~1590-1596 (no_qauth, no_pin). Client: NO test of the refusal in attach_tab_payer or of :1915; the two tests that set allow_unbacked_dev_payment (:3228, :3609) bypass it | the dev flag is a production-reachable escape hatch; the :1915 check is redundant with :1920 whenever qauth is Some |
| 2 | y_col_merkle_root / per-row roots unbound | PARTLY | :1908-1909 (receipt y_col root must be non-zero and != resp.y_root); per-row roots still only non-zero :1856-1862 | No. Both are inequality checks; the receipt's y_col_merkle_root is a different tree from resp.y_root so it still cannot be compared, and it is not bound by the stream receipt. per_row_y_roots remain unauthenticated | none | none |
| 3 | manifest pin replaces per-group check | OPEN | :1895-1903 unchanged | n/a | none | |
| 4 | no total read deadline | OPEN | no Instant/deadline in dpw_packed_gpu.rs; per-read 30 s timeout only (:1070-1071) | n/a | none | |
| 5 | dsketch unkeyed integrity | OPEN (and a weaker spot added) | dsketch.rs:122 entry digest still blake3 derive_key with a fixed public context; :283 index same; :740 doc still says "container digests are unkeyed"; validate_packed_record :742-775 unchanged (no probe-image recompute); record bodies are covered by the unkeyed entry digest only | No | existing roundtrip tests only | New SketchBank (dsketch.rs:498-690): the 8-byte retired mask is canonicalized to zero in the entry digest (:125-135), so it is not covered at all; anyone who can write the file can clear bits and re-arm a burned slot, and the comment ("never a re-arming authorization") is not enforced. retire_slot (:562) sets bits only after the dispute is exported, so a crash between reply and write re-arms. SketchBank is not used by dpw_packed_gpu.rs (only dsketch tests); the client still uses retire_entry zero-fill |
| 6 | QAUTH seq restarts per connection | FIXED when a tab session is attached | dpw_packed_gpu.rs:1306 (seq max with payer.session.qauth_next_seq()), :1739-1751 (reserve_qauth_seqs from the session file), channel.rs:614-640 (persisted with a reserve block, skips unused numbers); resume_qauth_seq :1187 | Correct for tab sessions with a file. Without a tab (no payment) or a session with no path (session_path None) seq still starts at 1; persistence is keyed by session file, not by channel, so two session files on one channel can reuse (channel, seq) | none found for the client path (channel.rs persistence tests not read) | |
| 7 | QAUTH freshness against a constant | PARTLY | slot_clock.rs (new), dpw_packed_gpu.rs:1192-1201 live_slot, :1927-1957 (probe skew then refresh), cli_total.rs:293-298, :935, :1006 (wall clock with RPC re-anchor) | CLI yes. Library default `slot_clock: None` (:434) keeps the constant. A worker without a slot clock still sets issued_slot = qauth.min_slot (dark-pouw-worker.cpp:341), so the check proves nothing against such a worker (min_slot is the client's own live_slot) | none found | wall extrapolation can run ahead of the chain (documented in slot_clock.rs) |
| 8 | fee binding only in CLI | OPEN | attach_tab_payer does not compare qauth.fee_per_query with payer.fee_per_query; CLI check at cli_total.rs:976-986 | n/a | CLI only | |
| 9 | claim-path prepay, unvalidated delta_ticks | OPEN | dpw_packed_gpu.rs:1318-1330 and claim loop unchanged | n/a | none | |
| 10 | worker error text verbatim | OPEN | :339-342, decode_error_msg unchanged | n/a | none | |
| 11 | onion reply length omits ML-DSA sig | FIXED | onion_transport.rs:53-70 now includes MLDSA44_SIG_LEN; test :440-476 builds a real QueryPackedCompactBinResp (with commitment_pq_sig) for four shapes | formula matches encode(): receipt + ed448 sig + 2420 + 8 + 32 + 2 + header; I did not see the rest of the test assert against encode().len() beyond line 480 | yes (encode-based, not a mirror) | |
| 12 | onion length leak / panic stall | OPEN (not re-checked in dregg-onion) | onion_transport.rs deposit unchanged in structure | n/a | | |
| 13 | DrgBinFrame alloc / reserved bytes | OPEN | binwire.rs:136 unchanged | n/a | | |
| 14 | admissibility gate dead code | OPEN | admissibility.rs unchanged; no non-test callers | n/a | | |

## Off-by-default list
- expected_mldsa44_pk_hash None: still the library default (:430); now required by attach_tab_payer and by CLI whenever a tab or --program-id is used. A run with a remote worker, no tab, no program-id still has no pin (no payment there).
- qauth None: still default; required for payment unless allow_unbacked_dev_payment.
- expected_manifest_root Some replaces per-group: OPEN.
- tab_payer None / attestation None / DirectTcp / SessionBind None / QueryPackedCompactBinResp optional bundle: unchanged.
- dsketch: unkeyed; new bank mask unauthenticated.
- slot_clock None (new option): library default is the static slot.
- allow_unbacked_dev_payment (new): default false; disables the recourse gate.

## Direct answer: can a client still pay a tick without pin / bound stream receipt / live slot?
- Without pin or qauth: only through allow_unbacked_dev_payment = true, or by calling pay_tab_tick directly (pub). The CLI cannot set either.
- Without a bound stream receipt: not through attach + query paths when qauth is Some (:1920 requires the receipt, verified against the client's own QAUTH). 
- Without a live slot: yes through the library with slot_clock None, and for any worker that has no slot clock (issued_slot copies min_slot).
