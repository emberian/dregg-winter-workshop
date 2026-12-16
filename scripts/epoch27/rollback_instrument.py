"""Add timing probes to an isolated copy of the MTP node for rollback.md."""

import sys
from pathlib import Path


def replace_once(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old, new)


def instrument(root):
    engine = root / "src/bonsai_engine.rs"
    mtp = root / "src/mtp_conveyor.rs"
    node = engine.read_text()
    conveyor = mtp.read_text()
    conveyor = replace_once(
        conveyor, "let batch_cap = max_emit.min(self.cfg.spec_tokens);",
        """let mut batch_cap = max_emit.min(self.cfg.spec_tokens);
        if std::env::var_os("ROLLBACK_CAPPED").is_some() {
            assert_eq!(self.cfg.run_cfg.chunk_w, 8);
            batch_cap = batch_cap.min(8 - self.state.pos % 8);
        }""",
    )
    start = node.index("cb.step_speculative_for_decision(")
    end = node.index("\n                    }", start)
    call = node[start:end]
    node = replace_once(
        node, call,
        """let now = std::time::Instant::now();
                        let y = """ + call + """;
                        GDN_NS.fetch_add(now.elapsed().as_nanos() as u64, std::sync::atomic::Ordering::Relaxed);
                        y""",
    )
    node += """
pub(crate) static GDN_NS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
"""
    conveyor = replace_once(
        conveyor, "let fwd = forward_tokens_speculative_mode(",
        """use crate::bonsai_engine::GDN_NS;
        use std::sync::atomic::Ordering::Relaxed;
        let before_pos = self.state.pos;
        let eager = std::env::var_os("ROLLBACK_EAGER").is_some();
        GDN_NS.store(0, Relaxed);
        let fwd = forward_tokens_speculative_mode(""",
    )
    conveyor = replace_once(
        conveyor, "SpeculativeFlush::OnDecision,",
        "if eager { SpeculativeFlush::Eager } else { SpeculativeFlush::OnDecision },",
    )
    conveyor = replace_once(
        conveyor, "self.state.rollback_speculative(fwd.checkpoint, k_acc)?;",
        """let now = std::time::Instant::now();
        self.state.rollback_speculative(fwd.checkpoint, k_acc)?;
        let resolve_ms = now.elapsed().as_secs_f64() * 1e3;
        let gdn_ms = GDN_NS.load(Relaxed) as f64 * 1e-6;
        eprintln!("decision eager={eager} pos={before_pos} width={batch_t} accepted={k_acc} gdn_ms={gdn_ms:.3} resolve_ms={resolve_ms:.3}");""",
    )
    engine.write_text(node)
    mtp.write_text(conveyor)


if __name__ == "__main__":
    instrument(Path(sys.argv[1]))
