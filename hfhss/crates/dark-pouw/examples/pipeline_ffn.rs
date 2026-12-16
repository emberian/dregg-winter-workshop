// SPDX-License-Identifier: AGPL-3.0-or-later
//! Matched public FFN benchmark. On Unix with Vulkan and glslc in PATH,
//! run pipeline_ffn [repetitions=3] [verifier_threads=available].
//! Compare resident clear FP32 against the same three blocks under Fast30,
//! counting synchronized wall time through output download and private checks.
//! Plaintext GPU execution is an optimized control, not a Bonsai decoder.
//! The verifier checks an immutable prefix before accepting its successor.
//! The evaluator receives no feedback or challenge during execution.

#[cfg(not(unix))]
fn main() -> Result<(), String> {
    Err("Vulkan requires Unix".into())
}

#[cfg(unix)]
fn main() -> Result<(), String> {
    bench::run()
}

#[cfg(unix)]
mod bench {
    use dark_pouw::{
        c127_bootstrap::IndCpaDBoundary,
        c127_coeff_gemm::{CkksChannelCt, CkksEngine},
        c127_gpu::GpuFhe,
        c127_gpu_uplift::{DevCt, DevFfnWeights, GpuCkks},
        single_server_fhe::{
            AccuracyMetrics, EphemeralSessionClient, GatedFfnWeights, ProfilePolicy,
            SingleServerEvaluator, SingleServerProfile, TransformerLayerWeights,
        },
        vulkan_ffi::{GpuBuffer, VkCompute},
        xof::SeedSource,
    };
    use std::{
        io::Write,
        process::{Command, Stdio},
        sync::mpsc,
        thread,
        time::Instant,
    };

    const D: usize = 64;
    const F: usize = 128;
    const S: usize = 9216;
    const L: usize = 3;

    fn ms(t: Instant) -> f64 {
        t.elapsed().as_secs_f64() * 1e3
    }
    fn median(mut values: Vec<f64>) -> f64 {
        values.sort_by(f64::total_cmp);
        (values[values.len() / 2] + values[(values.len() - 1) / 2]) * 0.5
    }

    // 64 output channels × 64 positions, 4×4 register tiles per thread.
    // Gate/up share one tiled input read and store only the activated product.
    // Down fuses the residual addition. Float weights and biases stay resident.
    const CLEAR: &str = r#"
#version 450
layout(local_size_x=16,local_size_y=16) in;
layout(set=0,binding=0,std430) readonly buffer X { vec4 x[]; };
layout(set=0,binding=1,std430) readonly buffer W { vec4 w[]; };
layout(set=0,binding=2,std430) readonly buffer V { vec4 v[]; };
layout(set=0,binding=3,std430) readonly buffer B { vec4 b[]; };
layout(set=0,binding=4,std430) readonly buffer C { vec4 c[]; };
layout(set=0,binding=5,std430) readonly buffer R { vec4 r[]; };
layout(set=0,binding=6,std430) writeonly buffer Y { vec4 y[]; };
layout(push_constant) uniform Params {uint output_width; uint inner; uint n4; uint gate;} pc;
shared vec4 sx[16][17], sw[16][17], sv[16][17];
void main(){
    uint i=gl_LocalInvocationID.x, j=gl_LocalInvocationID.y;
    uint col=gl_GlobalInvocationID.x, row=gl_GlobalInvocationID.y;
    vec4 bias=b[row], other=c[row];
    vec4 u[4], z[4];
    for(int a=0;a<4;a++){u[a]=vec4(bias[a]);z[a]=vec4(other[a]);}
    for(uint k=0;k<pc.inner;k+=16){
        uint loc=(k+j)*(pc.output_width/4)+gl_WorkGroupID.y*16+i;
        sx[j][i]=x[(k+j)*pc.n4+col];
        sw[j][i]=w[loc];
        if(pc.gate!=0) sv[j][i]=v[loc];
        barrier();
        for(int t=0;t<16;t++){
            vec4 val=sx[t][i], wu=sw[t][j];
            for(int a=0;a<4;a++)u[a]=fma(val,vec4(wu[a]),u[a]);
            if(pc.gate!=0){
                vec4 wv=sv[t][j];
                for(int a=0;a<4;a++)z[a]=fma(val,vec4(wv[a]),z[a]);
            }
        }
        barrier();
    }
    for(uint a=0;a<4;a++){
        uint idx=(4*row+a)*pc.n4+col;
        y[idx]=(pc.gate!=0)?u[a]*z[a]:u[a]+r[idx];
    }
}
"#;

    fn shader() -> Result<Vec<u32>, String> {
        let mut cmd = Command::new("glslc")
            .args([
                "--target-env=vulkan1.2",
                "-fshader-stage=compute",
                "-O",
                "-o",
                "-",
                "-",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("need glslc: {e}"))?;
        cmd.stdin
            .take()
            .unwrap()
            .write_all(CLEAR.as_bytes())
            .map_err(|e| e.to_string())?;
        let output = cmd.wait_with_output().map_err(|e| e.to_string())?;
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr).into_owned());
        }
        Ok(output
            .stdout
            .chunks_exact(4)
            .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
            .collect())
    }
    fn upload(g: &mut VkCompute, xs: impl Iterator<Item = f32>) -> Result<GpuBuffer, String> {
        let bytes = xs.flat_map(f32::to_le_bytes).collect::<Vec<_>>();
        let buf = g.alloc(bytes.len() as u64)?;
        g.upload(&buf, &bytes)?;
        Ok(buf)
    }

    fn clear_gpu(
        layers: &[TransformerLayerWeights],
        x: &[f64],
        reference: &[f64],
        device: &str,
    ) -> Result<f64, String> {
        let mut vk = VkCompute::open(true)?;
        assert_eq!(vk.device_name, device);
        let pipe = vk.add_pipeline(&shader()?, 7, 16)?;
        let mut buffers = vec![upload(&mut vk, x.iter().map(|&v| v as f32))?];
        for _ in 0..L {
            buffers.push(vk.alloc((4 * F * S) as u64)?);
            buffers.push(vk.alloc((4 * D * S) as u64)?);
        }
        let mut params = Vec::new();
        for l in layers {
            let w = &l.ffn;
            for mat in [&w.w1_i8, &w.w2_i8, &w.w_out_i8] {
                params.push(upload(
                    &mut vk,
                    mat.iter().map(|&a| (a as f64 / w.w_quant) as f32),
                )?);
            }
            for bias in [&w.b1, &w.b2, &w.b_out] {
                params.push(upload(
                    &mut vk,
                    bias.as_ref().unwrap().iter().map(|&a| a as f32),
                )?);
            }
        }
        let mut result = vec![0; 4 * D * S];
        let mut compute = vec![];
        let mut wall = vec![];
        for trial in 0..23 {
            let t = Instant::now();
            vk.begin_batch()?;
            for i in 0..L {
                let p = &params[6 * i..];
                let prev = &buffers[2 * i];
                let mid = &buffers[2 * i + 1];
                let next = &buffers[2 * i + 2];
                let push = |out: usize, in_: usize, gate: usize| {
                    [out, in_, S / 4, gate]
                        .into_iter()
                        .flat_map(|v| (v as u32).to_le_bytes())
                        .collect::<Vec<_>>()
                };
                vk.run_rw(
                    pipe,
                    &[prev, &p[0], &p[1], &p[3], &p[4], prev, mid],
                    1 << 6,
                    &push(F, D, 1),
                    [(S / 64) as u32, (F / 64) as u32, 1],
                )?;
                vk.run_rw(
                    pipe,
                    &[mid, &p[2], &p[2], &p[5], &p[5], prev, next],
                    1 << 6,
                    &push(D, F, 0),
                    [(S / 64) as u32, (D / 64) as u32, 1],
                )?;
            }
            vk.end_batch()?;
            let eval = ms(t);
            vk.download(buffers.last().unwrap(), &mut result)?;
            if trial >= 3 {
                compute.push(eval);
                wall.push(ms(t));
            }
        }
        let got: Vec<f64> = result
            .chunks_exact(4)
            .map(|b| f32::from_le_bytes(b.try_into().unwrap()) as f64)
            .collect();
        let accuracy = AccuracyMetrics::compute(&got, reference);
        assert!(
            got.iter().all(|v| v.is_finite())
                && accuracy.max_abs_err < 1e-5
                && accuracy.cosine_similarity > 0.99999
        );
        for buf in buffers.into_iter().chain(params) {
            vk.free(buf);
        }
        let total = median(wall);
        println!("clear_fp32_gpu_ms={:.4} clear_fp32_readback_wall_ms={total:.4} clear_max_abs_err={:.3e}",median(compute),accuracy.max_abs_err);
        Ok(total)
    }

    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Mode {
        Bare,
        Serial,
        Overlap,
    }

    type Trace = Vec<CkksChannelCt>;
    struct Trial {
        states: Trace,
        wall: f64,
        gpu: f64,
        readback: f64,
        check: f64,
        concurrency: f64,
    }
    fn encrypted(
        g: &mut GpuFhe<'_>,
        dev: &GpuCkks<'_, '_>,
        input: &DevCt,
        weights: &[DevFfnWeights],
        checker: &SingleServerEvaluator<'_>,
        ct: &CkksChannelCt,
        layers: &[TransformerLayerWeights],
        mode: Mode,
    ) -> Result<Trial, String> {
        let start = Instant::now();
        let mut gpu = 0.;
        let mut readback = 0.;
        let mut submits = Vec::new();
        let mut checks = Vec::new();
        let states = thread::scope(|scope| -> Result<Trace, String> {
            let (tx, rx) = mpsc::channel::<CkksChannelCt>();
            let mut batch = Vec::with_capacity(L);
            let worker = scope.spawn(move || -> Result<(Trace, Vec<(f64, f64)>), String> {
                let mut states = Trace::with_capacity(L);
                let mut times = vec![];
                for l in layers {
                    let y = rx.recv().map_err(|e| e.to_string())?;
                    if mode == Mode::Bare {
                        states.push(y);
                        break;
                    }
                    let t = ms(start);
                    checker.verify_ffn_stack(
                        states.last().unwrap_or(ct),
                        std::slice::from_ref(l),
                        std::slice::from_ref(&y),
                    )?;
                    times.push((t, ms(start)));
                    states.push(y);
                }
                Ok((states, times))
            });
            if mode != Mode::Overlap {
                g.begin_batch()?;
            }
            for w in weights {
                if mode == Mode::Overlap {
                    g.begin_batch()?;
                }
                let out = dev.eval_ffn_layer(g, batch.last().unwrap_or(input), w, 1)?;
                if mode == Mode::Overlap {
                    let begin = ms(start);
                    gpu += g.end_batch()?.gpu_ms;
                    submits.push((begin, ms(start)));
                    let t = Instant::now();
                    let y = dev.download_ct(g, &out)?;
                    readback += ms(t);
                    tx.send(y).map_err(|_| "verifier stopped")?;
                }
                batch.push(out);
            }
            if mode != Mode::Overlap {
                gpu = g.end_batch()?.gpu_ms;
                let t = Instant::now();
                let outputs = if mode == Mode::Bare {
                    &batch[L - 1..]
                } else {
                    &batch[..]
                };
                let ys = outputs
                    .iter()
                    .map(|v| dev.download_ct(g, v))
                    .collect::<Result<Vec<_>, _>>()?;
                readback = ms(t);
                for y in ys {
                    tx.send(y).map_err(|_| "verifier stopped")?;
                }
            }
            drop(tx);
            for state in batch {
                dev.free_ct(g, state);
            }
            let (states, times) = worker.join().map_err(|_| "verifier panic")??;
            checks = times;
            Ok(states)
        })?;
        let wall = ms(start);
        let check = checks.iter().map(|(a, b)| b - a).sum();
        // Host intervals of actively checking while blocked on GPU fences.
        // This is not a device-utilization measurement.
        let mut concurrency = 0.;
        for &(a, b) in &checks {
            for &(c, d) in &submits {
                concurrency += (b.min(d) - a.max(c)).max(0.);
            }
        }
        Ok(Trial {
            states,
            wall,
            gpu,
            readback,
            check,
            concurrency,
        })
    }

    pub fn run() -> Result<(), String> {
        let reps = std::env::args()
            .nth(1)
            .map(|s| s.parse::<usize>())
            .transpose()
            .map_err(|e| e.to_string())?
            .unwrap_or(3);
        assert!((1..=100).contains(&reps));
        let available = thread::available_parallelism().map_or(1, usize::from);
        let workers = std::env::args()
            .nth(2)
            .map(|s| s.parse::<usize>())
            .transpose()
            .map_err(|e| e.to_string())?
            .unwrap_or(available);
        if workers == 0 || workers > available || std::env::args().len() > 3 {
            return Err("invalid verifier worker count or extra argument".into());
        }
        dark_pouw::par::set_num_threads(workers);
        let profile = SingleServerProfile::standard128_3layer_ffn();
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        assert_eq!(eng.enc.slot_count(), S);
        let layers: Vec<_> = (0..L)
            .map(|i| TransformerLayerWeights {
                attn: None,
                ffn: GatedFfnWeights::deterministic(
                    D,
                    F,
                    96.,
                    1,
                    true,
                    format!("bench-3ffn-l{i}").as_bytes(),
                ),
            })
            .collect();
        let mut st = 0x1024_0004u64;
        let x: Vec<_> = (0..D * S)
            .map(|_| {
                st = st
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                (((st >> 33) as i64 % 1001) - 500) as f64 / 1000. * 0.5
            })
            .collect();
        let source = SeedSource::OsEntropy;
        let t = Instant::now();
        let (client, keys) =
            EphemeralSessionClient::new(&eng, profile, ProfilePolicy::ProductionOnly, 1, &source)?;
        let ct = client.encrypt_input(&x, D, eng.enc.seq_cap(), &source);
        let key_input = ms(t);
        let checker = SingleServerEvaluator::new(&eng, &keys, 1);
        let clear = layers
            .iter()
            .fold(x.clone(), |v, l| l.forward_clear(&v, eng.enc.seq_cap()));
        let mut g = GpuFhe::new(&ring)?;
        println!(
            "device={} threads={} slots={S} layers={L} keygen_encrypt_ms={key_input:.3}",
            g.device_name(),
            dark_pouw::par::num_threads()
        );
        let clear_ms = clear_gpu(&layers, &x, &clear, g.device_name())?;
        let mut dev = GpuCkks::new(&mut g, &eng, &keys)?;
        dev.set_bias_cache_limit(1 << 20)?;
        let input = dev.upload_ct(&mut g, &ct)?;
        let params = layers
            .iter()
            .map(|l| dev.upload_ffn(&mut g, &l.ffn))
            .collect::<Result<Vec<_>, _>>()?;
        let mut run = |mode| encrypted(&mut g, &dev, &input, &params, &checker, &ct, &layers, mode);
        let anchor = run(Mode::Serial)?.states;
        println!(
            "wire_bytes={:?}",
            anchor
                .iter()
                .map(|s| s.ct.wire_bytes(&ring))
                .collect::<Vec<_>>()
        );
        let mut results: [Vec<f64>; 3] = std::array::from_fn(|_| Vec::new());
        let modes = [Mode::Bare, Mode::Serial, Mode::Overlap];
        for rep in 0..reps {
            for off in 0..3 {
                let idx = (rep + off) % 3;
                let m = modes[idx];
                let trial = run(m)?;
                let count = if m == Mode::Bare { 1 } else { L };
                assert_eq!(trial.states.len(), count);
                for (y, x) in trial.states.iter().zip(&anchor[L - count..]) {
                    if y.meta() != x.meta() || y.ct.a != x.ct.a || y.ct.b != x.ct.b {
                        return Err("GPU result changed".into());
                    }
                }
                println!("rep={rep} mode={m:?} wall_ms={:.3} gpu_ms={:.3} readback_ms={:.3} check_ms={:.3} concurrent_fence_ms={:.3} vs_clear={:.1}",trial.wall,trial.gpu,trial.readback,trial.check,trial.concurrency,trial.wall/clear_ms);
                results[idx].push(trial.wall);
            }
        }
        let [bare, serial, overlap] = results.map(median);
        println!("median_bare_wall_ms={bare:.3} median_serial_ms={serial:.3} median_overlap_ms={overlap:.3} speedup={:.4} vs_bare={:.4} bare_vs_clear={:.1} checked_vs_clear={:.1}",serial/overlap,overlap/bare,bare/clear_ms,overlap/clear_ms);
        for p in params {
            dev.free_ffn(&mut g, p);
        }
        dev.free_ct(&mut g, input);
        dev.free(&mut g);
        let mut wrong = anchor[1].clone();
        let j = wrong.level() - 1;
        let z = wrong.ct.a[j].last_mut().unwrap();
        *z = (*z + 1) % ring.pr[j].p;
        assert!(checker
            .verify_ffn_stack(&anchor[0], &layers[1..2], std::slice::from_ref(&wrong))
            .is_err());
        // An independent checked receipt consumes the session. This extra
        // differential control runs outside the per-mode timing loops.
        let checked = client.check_ffn_stack(&ct, &keys, &layers, &anchor)?;
        let t = Instant::now();
        let slots = checked.decrypt_once(IndCpaDBoundary::OneShotEphemeral, &source)?;
        let dec = ms(t);
        let acc = AccuracyMetrics::compute(&slots, &clear);
        assert!(
            slots.iter().all(|v| v.is_finite())
                && acc.max_abs_err < 0.01
                && acc.cosine_similarity > 0.9999
        );
        println!(
            "PASS changed_middle_word=rejected decrypt_ms={dec:.3} max_abs_err={:.6e}",
            acc.max_abs_err
        );
        Ok(())
    }
}
