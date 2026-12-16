//! Build the Qwen3.5 surface term, then emit a typed schedule for the portable
//! GGUF backend. Nonlinearities and state updates are opaque primitives here.
//! The trace join checks real runtime data independently of this compiler.
use catgrad::category::lang::{Object, Operation};
use catgrad::prelude::*;
use catgrad::ssa::ssa;
use catgrad_llm_models::{helpers::LLMModel, models::qwen3_5::Qwen3_5Model};
use open_hypergraphs::lax::{Hyperedge, NodeId, OpenHypergraph};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const D: usize = 5120;
const FF: usize = 17408;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Port {
    Token,
    Position,
    Row(usize),
    Rotated(usize),
    Key(usize),
    ValueCache(usize),
    Conv(usize),
    ChunkBuf(usize),
}
use Port::*;
type Label = (Option<usize>, &'static str);
type Part = (&'static str, &'static str, usize);

struct Graph {
    dag: OpenHypergraph<Port, Label>,
    projections: Vec<Value>,
    paths: Vec<String>,
}
impl Default for Graph {
    fn default() -> Self {
        Self {
            dag: OpenHypergraph::empty(),
            projections: vec![],
            paths: vec![],
        }
    }
}
fn wire_ids(v: &[NodeId]) -> Vec<usize> {
    v.iter().map(|id| id.0).collect()
}
impl Graph {
    fn source(&mut self, t: Port) -> NodeId {
        let s = self.dag.new_node(t);
        self.dag.sources.push(s);
        s
    }
    fn emit(
        &mut self,
        layer: Option<usize>,
        op: &'static str,
        x: &[(NodeId, Port)],
        y: &[Port],
    ) -> Vec<NodeId> {
        let sources = x
            .iter()
            .map(|&(id, t)| {
                assert_eq!(self.dag.hypergraph.nodes[id.0], t);
                id
            })
            .collect();
        let targets: Vec<_> = y.iter().map(|&t| self.dag.new_node(t)).collect();
        self.dag.new_edge(
            (layer, op),
            Hyperedge {
                sources,
                targets: targets.clone(),
            },
        );
        targets
    }
    fn project(
        &mut self,
        params: &BTreeSet<String>,
        layer: Option<usize>,
        kind: &str,
        input: NodeId,
        k: usize,
        parts: &[Part],
    ) -> NodeId {
        let index = self.projections.len();
        let n: usize = parts.iter().map(|x| x.2).sum();
        let names: Vec<_> = parts
            .iter()
            .map(|&(w, p, _)| {
                let (path, name) = match layer {
                    Some(i) => (
                        format!("qwen3_5.model.language_model.layers.{i}.{p}.weight"),
                        format!("blk.{i}.{w}.weight"),
                    ),
                    None => (format!("qwen3_5.{p}.weight"), format!("{w}.weight")),
                };
                assert!(params.contains(&path), "missing Catgrad parameter {path}");
                self.paths.push(path);
                name
            })
            .collect();
        let rotated = self.emit(layer, "rotate", &[(input, Row(k))], &[Rotated(k)])[0];
        let out = self.emit(layer, "project", &[(rotated, Rotated(k))], &[Row(n)])[0];
        self.projections.push(
            json!({"index":index,"layer":layer,"kind":kind,"name":names.join("+"),"names":names,
            "k":k,"n":n,"input":input.0,"rotated_input":rotated.0,"output":out.0,
            "widths":parts.iter().map(|x|x.2).collect::<Vec<_>>()}),
        );
        out
    }
}

// Check the correspondence *through* the surface graph, not only name presence.
// Propagate 401 parameter ancestry bits through Catgrad's actual SSA, recording
// complete prefixes before/after each of the two residual joins in every layer.
fn check_dependencies(
    schedule: &[catgrad::ssa::SSA<Object, Operation>],
    nodes: usize,
    prediction: NodeId,
    paths: &[String],
) -> Result<(), String> {
    type Mask = [u64; 7];
    let index: BTreeMap<_, _> = paths
        .iter()
        .enumerate()
        .map(|(i, p)| (p.as_str(), i))
        .collect();
    assert_eq!((index.len(), paths.len()), (401, 401));
    let mut seen = vec![[0u64; 7]; nodes];
    let mut joins = BTreeSet::new();
    let mut gates = BTreeSet::new();
    for edge in schedule {
        let mut mask = [0u64; 7];
        for (id, _) in &edge.sources {
            for (x, y) in mask.iter_mut().zip(seen[id.0]) {
                *x |= y;
            }
        }
        if let Operation::Declaration(p) = &edge.op {
            let path = p.to_string();
            if let Some(i) = index.get(path.as_str()) {
                mask[i / 64] |= 1 << (i % 64);
            }
            if let [(a, _), (b, _)] = &edge.sources[..] {
                if path == "tensor.add" {
                    joins.insert((seen[a.0], seen[b.0]));
                }
                if path == "tensor.mul" {
                    gates.insert((seen[a.0], seen[b.0]));
                }
            }
        }
        for (out, _) in &edge.targets {
            seen[out.0] = mask;
        }
    }
    let first = |n: usize| -> Mask {
        let mut mask = [0u64; 7];
        for i in 0..n {
            mask[i / 64] |= 1 << (i % 64);
        }
        mask
    };
    assert_eq!(
        seen[prediction.0],
        first(401),
        "head did not see every projection"
    );
    let mut from = 0;
    for i in 0..64 {
        let mid = from + if (i + 1) % 4 == 0 { 4 } else { 3 };
        for (a, b) in [(from, mid), (mid, mid + 3)] {
            let (x, y) = (first(a), first(b));
            if !joins.contains(&(x, y)) && !joins.contains(&(y, x)) {
                return Err(format!("missing residual at {a} -> {b}"));
            }
        }
        let gate = first(mid + 1);
        let mut up = first(mid);
        up[(mid + 1) / 64] |= 1 << ((mid + 1) % 64);
        if !gates.contains(&(gate, up)) && !gates.contains(&(up, gate)) {
            return Err(format!("missing gate at {mid}"));
        }
        from = mid + 3;
    }
    Ok(())
}

fn main() {
    let config = json!({"text_config":{
        "hidden_size":5120,"intermediate_size":17408,
        "num_hidden_layers":64,"num_attention_heads":24,"num_key_value_heads":4,
        "head_dim":256,"full_attention_interval":4,"linear_conv_kernel_dim":4,
        "linear_key_head_dim":128,"linear_num_key_heads":16,"linear_value_head_dim":128,
        "linear_num_value_heads":48,"rms_norm_eps":1e-6,"tie_word_embeddings":false,
        "vocab_size":248320,"rope_parameters":{"rope_theta":10000000.0,"partial_rotary_factor":0.25,"mrope_section":[11,11,10]}
    }});
    let model = Qwen3_5Model::new(&config, 4096, None, Dtype::F32).unwrap();
    let states: Vec<_> = model
        .empty_state_type()
        .into_iter()
        .map(|(dt, s)| {
            assert_eq!(dt, Dtype::F32);
            s.0
        })
        .collect();
    assert_eq!(
        states,
        [
            vec![16, 1, 4, 0, 256],
            vec![16, 1, 4, 0, 256],
            vec![48, 1, 10240, 4],
            vec![48, 1, 48, 128, 128],
            vec![1]
        ]
    );
    let mut typed = model.term().expect("Qwen3.5 hypergraph");
    typed.term.quotient().unwrap();
    assert_eq!((typed.source_type.len(), typed.target_type.len()), (8, 6));
    let nodes = typed.term.hypergraph.nodes.len();
    let prediction = typed.term.targets[0];
    let schedule = ssa(typed.term.to_strict()).expect("cyclic Qwen3.5 graph");
    // Native surface syntax uses separate projections. Read parameter paths
    // from the SSA program to choose the correct mixer at each layer.
    let mut names = BTreeSet::new();
    for edge in &schedule {
        if let Operation::Declaration(p) = &edge.op {
            names.insert(p.to_string());
        }
    }
    let mut graph = Graph::default();
    let ids = graph.source(Token);
    let pos = graph.source(Position);
    let mut x = graph.emit(None, "embed", &[(ids, Token)], &[Row(D)])[0];
    let end = graph.emit(
        None,
        "advance_position",
        &[(pos, Position), (ids, Token)],
        &[Position],
    )[0];
    let mut layers = vec![];
    let mut gdn_count = 0;
    let mut attention_count = 0;
    for i in 0..64 {
        let j = Some(i);
        let p = format!("qwen3_5.model.language_model.layers.{i}.");
        let gdn = names.contains(&format!("{p}linear_attn.in_proj_qkv.weight"));
        assert_ne!(gdn, names.contains(&format!("{p}self_attn.q_proj.weight")));
        assert_eq!(gdn, (i + 1) % 4 != 0);
        let (kind, slot, a, b, n, front, back) = if gdn {
            gdn_count += 1;
            (
                "gdn",
                gdn_count - 1,
                Conv(i),
                ChunkBuf(i),
                16384,
                vec![
                    ("attn_qkv", "linear_attn.in_proj_qkv", 10240),
                    ("attn_gate", "linear_attn.in_proj_z", 6144),
                ],
                ("ssm_out", "linear_attn.out_proj", D),
            )
        } else {
            attention_count += 1;
            (
                "attention",
                attention_count - 1,
                Key(i),
                ValueCache(i),
                14336,
                vec![
                    ("attn_q", "self_attn.q_proj", 12288),
                    ("attn_k", "self_attn.k_proj", 1024),
                    ("attn_v", "self_attn.v_proj", 1024),
                ],
                ("attn_output", "self_attn.o_proj", D),
            )
        };
        let a0 = graph.source(a);
        let b0 = graph.source(b);
        let norm = graph.emit(j, "pre_norm", &[(x, Row(D))], &[Row(D)])[0];
        let fused = graph.project(&names, j, "mixer_in", norm, D, &front);
        let mut mixer = vec![(fused, Row(n)), (a0, a), (b0, b), (pos, Position)];
        // The two unquantized alpha/beta linears use the same normalized
        // hidden state as qkv and gate. The fused PTQ answer is insufficient.
        if gdn {
            mixer.insert(0, (norm, Row(D)));
        }
        let outs = graph.emit(j, kind, &mixer, &[Row(6144), a, b]);
        graph.dag.targets.extend_from_slice(&outs[1..]);
        let out = graph.project(&names, j, "mixer_out", outs[0], 6144, &[back]);
        let mid = graph.emit(
            j,
            "mixer_residual",
            &[(x, Row(D)), (out, Row(D))],
            &[Row(D)],
        )[0];
        let norm = graph.emit(j, "post_norm", &[(mid, Row(D))], &[Row(D)])[0];
        let gate = graph.project(
            &names,
            j,
            "gate_up",
            norm,
            D,
            &[
                ("ffn_gate", "mlp.gate_proj", FF),
                ("ffn_up", "mlp.up_proj", FF),
            ],
        );
        let act = graph.emit(j, "swiglu", &[(gate, Row(2 * FF))], &[Row(FF)])[0];
        let down = graph.project(
            &names,
            j,
            "down",
            act,
            FF,
            &[("ffn_down", "mlp.down_proj", D)],
        );
        let y = graph.emit(
            j,
            "ffn_residual",
            &[(mid, Row(D)), (down, Row(D))],
            &[Row(D)],
        )[0];
        layers.push(
            json!({"index":i,"kind":kind,"slot":slot,"input":x.0,"mid":mid.0,"output":y.0,
            "state_in":[a0.0,b0.0],"state_out":[outs[1].0,outs[2].0]}),
        );
        x = y;
    }
    assert_eq!((gdn_count, attention_count), (48, 16));
    let norm = graph.emit(None, "readout_norm", &[(x, Row(D))], &[Row(D)])[0];
    let head = graph.project(
        &names,
        None,
        "head",
        norm,
        D,
        &[("output", "lm_head", 248320)],
    );
    let token = graph.emit(None, "greedy", &[(head, Row(248320))], &[Token])[0];
    graph.dag.targets.splice(0..0, [token, end]);
    check_dependencies(&schedule, nodes, prediction, &graph.paths).unwrap();
    // Negative control. Swap two identically shaped down matrices. The set
    // of parameters reaching the final head is unchanged, but the first
    // layer's FFN output should lose its required pre-join ancestry.
    let mut wrong = graph.paths;
    assert!(
        wrong[5].ends_with(".0.mlp.down_proj.weight")
            && wrong[11].ends_with(".1.mlp.down_proj.weight")
    );
    wrong.swap(5, 11);
    assert_eq!(
        check_dependencies(&schedule, nodes, prediction, &wrong),
        Err("missing residual at 3 -> 6".into())
    );
    let projections = graph.projections;
    let inputs = wire_ids(&graph.dag.sources);
    let outputs = wire_ids(&graph.dag.targets);
    let mut ops = vec![];
    let mut proj_index = 0;
    let mut live: BTreeSet<_> = inputs.iter().copied().collect();
    for step in ssa(graph.dag.to_strict()).expect("cyclic grouped plan") {
        let (layer, op) = step.op;
        let src: Vec<_> = step.sources.iter().map(|(id, _)| id.0).collect();
        let dst: Vec<_> = step.targets.iter().map(|(id, _)| id.0).collect();
        assert!(src.iter().all(|id| live.contains(id)));
        assert!(dst.iter().all(|&id| live.insert(id)));
        let mut row = json!({"op":op,"layer":layer,"inputs":src,"outputs":dst});
        if op == "project" {
            assert_eq!(projections[proj_index]["output"], dst[0]);
            row["index"] = json!(proj_index);
            proj_index += 1;
        }
        ops.push(row);
    }
    assert!(outputs.iter().all(|id| live.contains(id)));
    assert_eq!(proj_index, 257);
    println!(
        "{}",
        json!({
            "schema":1,"gguf_sha256":"e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431",
            "source":{"nodes":nodes,"edges":schedule.len(),"state_shapes":states},
            "inputs":inputs,"outputs":outputs,"token_input":ids.0,"token_output":token.0,
            "position_input":pos.0,"position_output":end.0,
            "layers":layers,"projections":&projections[..256],"head":projections[256],"ops":ops
        })
    );
}
