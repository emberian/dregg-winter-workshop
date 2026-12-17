//! Small-ring loopback test. Requests must match the cold serial path byte
//! for byte, even when a warm peer waits for an entire window before replying.
use super::*;
use crate::dsketch::{DsketchWriter, WeightBinding};

#[derive(Clone, Copy)]
enum Fault {
    None,
    Hash(usize),
    Truncate,
}

pub(in crate::dpw_packed_gpu) fn cached_ptq1_fixture(
    path: &Path,
    key: &SketchMacKey,
    cfg: &DpwPackedGpuConfig,
) -> (Vec<BonsaiPtq1Weight>, Vec<[u8; 32]>) {
    let mut writer = DsketchWriter::create(path, key, &cfg.crs_seed).unwrap();
    let mut all = Vec::new();
    let mut hashes = Vec::new();
    for i in 0..96u32 {
        let mut raw_blocks = vec![0; 28 * 16];
        for (j, block) in raw_blocks.chunks_exact_mut(28).enumerate() {
            block[0] = j as u8;
            block[26..].copy_from_slice(&(0x3c00 + i as u16).to_le_bytes());
        }
        let weight = BonsaiPtq1Weight {
            name: format!("blk.{i}.w"),
            k: 128,
            n: 16,
            rotated: true,
            quant: BonsaiWeightQuant::Ptq1_0,
            raw_blocks,
        };
        let iw = quantize_ptq1_columns(&weight.raw_blocks, 128, 16, cfg.scale_mode)
            .unwrap()
            .to_int_weight(&weight.name)
            .unwrap();
        hashes.push(col_scales_sha256(&iw.col_scale));
        let (srv, mask) =
            PackedStreamServerLayer::setup(&cfg.params, &cfg.crs_seed, i.into(), &iw, 1, 64)
                .unwrap();
        let sketch =
            PackedDirectStreamSketch::build(&srv.public, &iw, &SeedSource::OsEntropy).unwrap();
        let record = PackedSketchRecord::new(srv.public, mask, sketch).unwrap();
        writer
            .append_packed(
                &weight.name,
                &record,
                WeightBinding {
                    matrix_idx: i,
                    dim_k: 128,
                    dim_n: 16,
                    w_digest: record.layer.base.w_digest,
                    w_mat_root: None,
                    manifest_path: vec![],
                },
            )
            .unwrap();
        all.push(weight);
    }
    writer.finish().unwrap();
    (all, hashes)
}

#[test]
fn cached_ptq1_windows_match_serial_and_abort_on_bad_reply() {
    let dir = tempfile::tempdir().unwrap();
    let key = SketchMacKey::from_secret(&[9; 32]);
    let path = dir.path().join("packed");
    let config = || DpwPackedGpuConfig {
        params: StreamParams::insecure_test(64),
        packed_rows: 1,
        ..Default::default()
    };
    let (all, hashes) = cached_ptq1_fixture(&path, &key, &config());
    let weights: Vec<_> = all.iter().collect();
    let pk = Ed448SigningKey::from_seed([11; 57]).verifying_key().0;
    let run = |first: usize, window: usize, miss: Option<usize>, fault: Fault| {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let hashes = hashes.clone();
        let peer = std::thread::spawn(move || {
            let (mut sock, _) = listener.accept().unwrap();
            sock.set_nodelay(true).unwrap();
            sock.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
            assert_eq!(
                read_dpw_frame_bounded(&mut sock, 128).unwrap().0,
                DPW_MSG_HELLO
            );
            let mut hello = Vec::new();
            put_wire_str(&mut hello, "window-test");
            hello.extend_from_slice(&pk);
            hello.extend_from_slice(&[0; 32]);
            let pq = [0; MLDSA44_PK_LEN];
            hello.extend_from_slice(&Sha256::digest(pq));
            hello.extend_from_slice(&pq);
            write_dpw_frame(&mut sock, DPW_MSG_OK, &hello).unwrap();
            let mut requests = Vec::new();
            let mut i = first;
            while i < 96 {
                let stop = match miss {
                    Some(m) if m == i => i + 1,
                    Some(m) if i < m => (i + window).min(m),
                    _ => (i + window).min(96),
                };
                for j in i..stop {
                    let (op, buf) = read_dpw_frame_bounded(&mut sock, 1024).unwrap();
                    assert_eq!(op, DPW_MSG_REGISTER_PACKED_GROUP);
                    let mut at = 0;
                    assert_eq!(read_u64_le(&buf, &mut at).unwrap(), (j - first + 1) as u64);
                    assert_eq!(read_u64_le(&buf, &mut at).unwrap(), j as u64);
                    requests.push(buf);
                }
                while i < stop {
                    let mut reply = (i as f64).to_le_bytes().to_vec();
                    reply.extend_from_slice(&hashes[i]);
                    if matches!(fault, Fault::Hash(j) if i == j) {
                        reply[8] ^= 1;
                        write_dpw_frame(&mut sock, DPW_MSG_OK, &reply).unwrap();
                        return requests;
                    }
                    if i == 95 && matches!(fault, Fault::Truncate) {
                        let mut frame = Vec::new();
                        write_dpw_frame(&mut frame, DPW_MSG_OK, &reply).unwrap();
                        sock.write_all(&frame[..frame.len() - 1]).unwrap();
                        return requests;
                    }
                    write_dpw_frame(&mut sock, DPW_MSG_OK, &reply).unwrap();
                    i += 1;
                }
            }
            requests
        });
        let stream = TcpStream::connect(addr).unwrap();
        let mut client = DpwPackedGpuClient::from_stream_pinned(stream, pk, config()).unwrap();
        client.load_dsketch(&path, &key).unwrap();
        let out =
            client.register_cached_ptq1_batch(&weights[first..], first as u32, dir.path(), window);
        let requests = peer.join().unwrap();
        if matches!(fault, Fault::None) {
            let out = out.unwrap();
            assert_eq!(out.len(), 96 - first);
            for (j, (summary, hit)) in out.iter().enumerate() {
                let i = j + first;
                assert_eq!(summary.remote_setup_ms, i as f64);
                assert_eq!(*hit, window != 1 && miss != Some(i));
                assert_eq!(
                    client.registered_group_ids(&weights[i].name),
                    Some((i as u32, (j + 1) as u64))
                );
            }
            assert_eq!(client.stats().dsketch_hits, (96 - first) as u64);
            assert!(client.groups.values().all(|g| matches!(g.verifier, RegisteredVerifier::Indexed { .. })));
            assert_eq!(client.stats().dsketch_projection_reads, 0);
        } else {
            assert!(out.is_err());
            assert!(client.ensure_connected().is_err());
            assert!(client.groups.is_empty());
            assert_eq!(client.stats().dsketch_hits, 0);
            assert_eq!(client.stats().staged_ksks, 0);
            assert_eq!(client.stats().tab_ticks_released, 0);
        }
        requests
    };
    let serial = run(0, 1, None, Fault::None);
    assert_eq!(run(0, 16, None, Fault::None), serial);
    std::fs::write(dir.path().join("registration-7"), b"corrupt").unwrap();
    assert_eq!(run(0, 16, Some(7), Fault::None), serial);
    run(48, 16, None, Fault::None);
    for i in [0, 15, 95] {
        run(0, 16, None, Fault::Hash(i));
    }
    run(0, 16, None, Fault::Truncate);
}
