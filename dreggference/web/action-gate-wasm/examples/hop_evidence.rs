// SPDX-License-Identifier: AGPL-3.0-or-later
//! hop_evidence <Qwen3.5-0.8B safetensors> <out dir>
//!
//! Evidence about the first matrix product of Qwen3.5-0.8B on the sixteen tokens of the drain
//! request: `x` is the normalized embedding (`BF16`), `W` the checkpoint's own `in_proj_qkv`. One
//! operator computes it in 32 `binary32` lanes; the other computes it on weights cut to four bits
//! per entry and signs the same contract. Both open the same output, the first that convicts the second.

use dreggference_qwen_verify::claim::Withdrawal;
use dreggference_wire::hop_slash::host::{
    Outputs, Scaled, build_opening, build_payload, column_tree, row_tree,
};
use dreggference_wire::hop_slash::{
    HopReceipt, RoundingContract, fmt, matrix_root, outside_radius,
};
use dreggference_wire::pq_receipt::{MldsaJobKind, PqAttestation};
use dreggference_wire::receipt::{DeploymentDomain, sha256};
use dsig_mldsa::{MlDsaLevel, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};
use std::{
    env, fs,
    io::{Read, Seek, SeekFrom},
};

const K: usize = 1024;
const N: usize = 6144;
const LANES: usize = 32;
struct Tensors {
    file: fs::File,
    header: String,
    base: u64,
}

impl Tensors {
    fn open(path: &str) -> Self {
        let mut file = fs::File::open(path).unwrap();
        let mut n = [0; 8];
        file.read_exact(&mut n).unwrap();
        let mut header = vec![0; u64::from_le_bytes(n) as usize];
        file.read_exact(&mut header).unwrap();
        Self {
            file,
            base: 8 + header.len() as u64,
            header: String::from_utf8(header).unwrap(),
        }
    }

    /// `len` elements of a `BF16` tensor from element `from`.
    fn bf16(&mut self, name: &str, from: u64, len: usize) -> Vec<f32> {
        let entry = &self.header[self
            .header
            .find(&format!("\"model.language_model.{name}\""))
            .unwrap()..];
        let entry = &entry[..entry.find('}').unwrap()];
        assert!(entry.contains("\"BF16\""));
        let at = &entry[entry.find("\"data_offsets\":").unwrap() + 15..];
        let start: u64 = at
            .trim_start_matches([' ', '['])
            .split(',')
            .next()
            .unwrap()
            .trim()
            .parse()
            .unwrap();
        self.file
            .seek(SeekFrom::Start(self.base + start + 2 * from))
            .unwrap();
        let mut b = vec![0; 2 * len];
        self.file.read_exact(&mut b).unwrap();
        b.chunks_exact(2)
            .map(|b| f32::from_bits(u32::from(u16::from_le_bytes([b[0], b[1]])) << 16))
            .collect()
    }
}

/// To nearest, ties to even.
fn to_bf16(v: f32) -> [u8; 2] {
    let (hi, lo) = ((v.to_bits() >> 16) as u16, v.to_bits() & 0xFFFF);
    (hi + u16::from(lo > 0x8000 || (lo == 0x8000 && hi & 1 == 1))).to_le_bytes()
}

fn pack(v: &[f32]) -> Vec<u8> {
    v.iter().flat_map(|v| to_bf16(*v)).collect()
}

fn dot(x: &[f32], w: &[f32]) -> f32 {
    let mut lanes = [0f32; LANES];
    for (x, w) in x.chunks_exact(LANES).zip(w.chunks_exact(LANES)) {
        for ((s, x), w) in lanes.iter_mut().zip(x).zip(w) {
            *s += x * w;
        }
    }
    lanes.iter().sum()
}

/// Symmetric 4-bit weights with one scale per column.
fn four_bits(w: &[f32]) -> Vec<f32> {
    let step = w.iter().fold(0f32, |m, v| m.max(v.abs())) / 7.0;
    w.iter().map(|v| (v / step).round() * step).collect()
}

fn salt(tree: &str, i: u32) -> [u8; 32] {
    sha256(&[
        b"action gate example salt",
        tree.as_bytes(),
        &i.to_le_bytes(),
    ])
}

fn committed(tree: &str, rows: &[Vec<f32>]) -> Vec<Scaled> {
    let rows = rows.iter().zip(0u32..);
    rows.map(|(r, i)| Scaled {
        data: pack(r),
        scale: 1.0,
        salt: salt(tree, i),
    })
    .collect()
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let mut t = Tensors::open(&a[1]);
    let gain = t.bf16("layers.0.input_layernorm.weight", 0, K);
    let drain = Withdrawal {
        chain: [0; 32],
        gate: [0; 32],
        id: [0; 32],
        recipient: [0; 32],
        amount: 900,
        free_balance: 1_000,
        new_recipient: true,
    };
    let x: Vec<Vec<f32>> = drain
        .prompt()
        .map(|id| {
            let e = t.bf16("embed_tokens.weight", u64::from(id) * K as u64, K);
            let rms = (e.iter().map(|v| v * v).sum::<f32>() / K as f32 + 1e-6).sqrt();
            let x = e.iter().zip(&gain).map(|(e, g)| e / rms * (1.0 + g));
            x.map(|v| f32::from_bits(u32::from(u16::from_le_bytes(to_bf16(v))) << 16))
                .collect()
        })
        .into();
    let w: Vec<Vec<f32>> = t
        .bf16("layers.0.linear_attn.in_proj_qkv.weight", 0, K * N)
        .chunks_exact(K)
        .map(<[f32]>::to_vec)
        .collect();
    let cut: Vec<Vec<f32>> = w.iter().map(|c| four_bits(c)).collect();

    let contract = RoundingContract::tiled(fmt::BF16, fmt::BF16, fmt::BF16, K as u32, LANES as u32);
    let (xs, ws) = (committed("x", &x), committed("w", &w));
    let (x_tree, w_tree) = (row_tree(&xs), column_tree(&ws));
    let engines = [("honest", &w), ("four-bit", &cut)].map(|(name, w)| {
        let y: Vec<Vec<u8>> = x
            .iter()
            .map(|x| w.iter().flat_map(|w| to_bf16(dot(x, w))).collect())
            .collect();
        let outside: Vec<(usize, usize)> = (0..x.len())
            .flat_map(|t| (0..N).map(move |j| (t, j)))
            .filter(|&(t, j)| {
                let bits = u16::from_le_bytes([y[t][2 * j], y[t][2 * j + 1]]);
                let one = 1f32.to_bits();
                outside_radius(&contract, &xs[t].data, &ws[j].data, one, one, bits.into()).unwrap()
            })
            .collect();
        println!(
            "{name}: {} of {} outputs outside the radius",
            outside.len(),
            x.len() * N
        );
        (
            name,
            Outputs::commit(fmt::BF16, &y, |i| salt(name, i)),
            outside,
        )
    });
    assert!(engines[0].2.is_empty());
    let (t, j) = engines[1].2[0];

    let deployment = DeploymentDomain::new(
        sha256(&[b"action gate example program"]),
        sha256(&[b"action gate example cluster"]),
    );
    let mut registry = deployment.program_id.to_vec();
    registry.extend(matrix_root(
        sha256,
        &contract,
        K as u32,
        N as u32,
        &w_tree.root(),
    ));
    registry.extend((K as u32).to_le_bytes());
    registry.extend((N as u32).to_le_bytes());
    fs::write(format!("{}/hop-registry.bin", a[2]), registry).unwrap();

    for (name, y, _) in &engines {
        let (pk, sk) = ml_dsa_keygen_from_seed(
            MlDsaLevel::MlDsa44,
            &sha256(&[b"action gate example key", name.as_bytes()]),
        );
        let receipt = HopReceipt {
            tab: [0; 32],
            worker: sha256(&[b"action gate example operator", name.as_bytes()]),
            model_id: 1,
            layer_idx: 0,
            rows: x.len() as u32,
            seq: 1,
            issued_slot: 1,
            fee: 0,
            contract,
            x_in_root: x_tree.root(),
            y_out_root: y.tree.root(),
            mldsa44_pk_hash: sha256(&[&pk]),
        };
        let kind = MldsaJobKind::LayerReceipt;
        let message = kind.attest_message_in(&deployment, &receipt.digest_in(sha256, &deployment));
        let signature = ml_dsa_sign_deterministic(&sk, &message, kind.ctx()).unwrap();
        let opening = build_opening(
            N as u32, t as u32, j as u32, &xs[t], &x_tree, &ws[j], &w_tree, y,
        )
        .unwrap();
        let mut out = vec![0; PqAttestation::LEN];
        PqAttestation {
            pk: pk.try_into().unwrap(),
            signature: signature.try_into().unwrap(),
        }
        .write(&mut out);
        out.extend(build_payload(
            &receipt,
            &deployment.cluster_genesis,
            None,
            &w_tree.root(),
            &opening,
        ));
        fs::write(format!("{}/hop-{name}.bin", a[2]), &out).unwrap();
        println!("{name}: token {t}, output {j}, {} bytes", out.len());
    }
}
