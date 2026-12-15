//! Lab only. A joint call address space, with the original columns and a public
//! width coordinate. No auxiliary witness for zero extension or width tags.
//! This exercises routing and estimates hidden messages, not a new proof format.
use super::*;
use dsig_slab::hidden::HiddenShape;

// Reserve gamma[0] for the known, nonzero width embedded in the binary
// extension. This coordinate never reads a witness word. A zero-padded
// 8-word record and its 9-word extension cannot share a tagged tuple.
fn tag(width: usize) -> BinExt {
    (0..usize::BITS as usize)
        .filter(|&i| width >> i & 1 != 0)
        .fold(BinExt::ZERO, |sum, i| sum ^ BinExt::basis(i))
}

fn selector(point: &[BinExt], slot: usize) -> BinExt {
    point
        .iter()
        .enumerate()
        .fold(BinExt::ONE, |acc, (i, &r)| acc * (r ^ BinExt::from_bit(slot >> i & 1 == 0)))
}

struct VirtualCalls {
    parts: Vec<TargetPart>,
    first: Vec<usize>,
    chunks: Vec<usize>,
    // Segment, lane variables, stride variables, port widths in call order.
    hosts: Vec<(SegId, usize, usize, Vec<usize>)>,
}

impl VirtualCalls {
    fn plan(prog: &SemVmProgram, layout: &Layout, entry: &EntrySystem, links: &[PointerLinkCo]) -> Self {
        let parts: Vec<_> = links.iter().flat_map(|co| co.target.parts.iter().cloned()).collect();
        // Only reuse placement. PointerLinkCo itself requires equal physical widths.
        let (bits, first) = LinkTarget::records(parts.clone()).placement();
        let chunks = PointerLinkCo::chunk_widths(bits).unwrap();
        let widths: BTreeSet<_> = parts.iter().map(|p| p.columns.len()).collect();
        let mut hosts = BTreeMap::new();
        for h in links.iter().flat_map(|co| &co.hosts) {
            hosts.entry(h.seg.0).or_insert_with(|| {
                let ports = if layout.segment(h.seg).name == "entry" {
                    &entry.exec_ports
                } else {
                    &prog.regions[layout
                        .segment(h.seg)
                        .name
                        .strip_prefix('r')
                        .unwrap()
                        .parse::<usize>()
                        .unwrap()]
                    .exec_ports
                };
                let order = ports
                    .iter()
                    .map(|p| p.val_words.len())
                    .filter(|w| widths.contains(w))
                    .collect();
                (h.seg, h.lane_vars, h.stride_vars, order)
            });
        }
        Self {
            parts,
            first,
            chunks,
            hosts: hosts.into_values().collect(),
        }
    }

    // Part placements are aligned subcubes. The low lane variables
    // disappear exactly because the width is constant across a part.
    fn target_tag(&self, point: &[BinExt]) -> BinExt {
        self.parts.iter().zip(&self.first).fold(BinExt::ZERO, |acc, (p, &base)| {
            acc ^ tag(p.columns.len()) * selector(&point[p.entry_vars..], base >> p.entry_vars)
        })
    }

    /// Resolve only enabled reads. A missing active target remains an empty-table
    /// obligation in adjacent_co. A pointer into a padding slot never resolves.
    fn resolve(&self, sigma: usize, width: usize) -> Option<(SegId, usize)> {
        self.parts.iter().zip(&self.first).find_map(|(p, &base)| {
            let lane = sigma.checked_sub(base)?;
            (lane < (1 << p.entry_vars) && width == p.columns.len()).then_some((p.seg, lane))
        })
    }

    /// Same accounting as PointerLinkCo::hidden_shape. A target part reveals
    /// only its actual coordinates. A mixed host must pay its *widest* port
    /// because the final port evaluation is off cube. The tag is known from
    /// the port selector and width list, so needs no witness or masked send.
    fn cost(&self, layout: &Layout) -> (HiddenShape, usize) {
        let d = self.chunks.len();
        let mut sends = 2 + 2 * self.chunks.iter().sum::<usize>();
        for p in &self.parts {
            sends += p.columns.len() + 2 * (layout.segment(p.seg).vars - p.entry_vars) + 1;
        }
        let mut ptr_words = 0;
        for (_, lv, stride, widths) in &self.hosts {
            let pv = widths.len().next_power_of_two().trailing_zeros() as usize;
            ptr_words += 1 << (pv + lv);
            sends += 2 + (pv + lv) * (d + 2) + 1 + widths.iter().max().unwrap() + 2 * d + 2 * stride + 1 + 13;
        }
        (
            HiddenShape {
                sends,
                products: 1 + 2 * d * self.hosts.len(),
            },
            ptr_words,
        )
    }
}

fn check_tags(plan: &VirtualCalls) {
    let check = |mut dense: Vec<BinExt>, expected: &dyn Fn(&[BinExt]) -> BinExt| {
        let point: Vec<_> = (0..dense.len().ilog2()).map(|i| BinExt::basis(i as usize + 17)).collect();
        for &r in &point {
            dense = dense.chunks_exact(2).map(|v| v[0] ^ r * (v[0] ^ v[1])).collect();
        }
        assert_eq!(expected(&point), dense[0]);
    };
    let mut table = vec![BinExt::ZERO; 1 << plan.chunks.iter().sum::<usize>()];
    for (p, &base) in plan.parts.iter().zip(&plan.first) {
        table[base..base + (1 << p.entry_vars)].fill(tag(p.columns.len()));
    }
    check(table, &|point| plan.target_tag(point));
    for (_, _, _, widths) in &plan.hosts {
        let mut ports: Vec<_> = widths.iter().copied().map(tag).collect();
        ports.resize(ports.len().next_power_of_two(), BinExt::ZERO);
        check(ports, &|point| {
            widths
                .iter()
                .enumerate()
                .fold(BinExt::ZERO, |acc, (i, &w)| acc ^ selector(point, i) * tag(w))
        });
    }
}

#[test]
fn fixed_point_virtual_width_routing() {
    let prog = crate::fixed_point_recursion::fixed_point_semvm_verifier_program().unwrap();
    for lv in [0, 3] {
        // Synthetic activation counts on the actual verifier book. These are
        // routing geometries, not claims that an execution has this shape.
        let shape = SemTraceShape {
            region_lane_vars: vec![Some(lv); prog.regions.len()],
            arena: None,
            hash_log_instances: None,
            intmul_log_n: None,
            akita_pad: false,
            tiles: None,
        };
        let ZkPlan { layout, entry } = prog.build_zk_systems_and_layout(&shape, false).unwrap();
        let links: Vec<_> = prog
            .exec_widths()
            .into_iter()
            .filter_map(|w| prog.build_zk_link(LinkKind::Exec(w), &layout, &entry, &shape).unwrap())
            .collect();
        assert!(links.len() > 1);
        let joint = VirtualCalls::plan(prog, &layout, &entry, &links);
        check_tags(&joint);
        let mut stock = HiddenShape { sends: 0, products: 0 };
        let mut stock_words = 0;
        let mut pointers = BTreeSet::new();
        let mut part = 0;
        for co in &links {
            let natural = VirtualCalls::plan(prog, &layout, &entry, std::slice::from_ref(co));
            let (cost, words) = natural.cost(&layout);
            assert_eq!(cost, co.hidden_shape(&layout));
            stock.sends += cost.sends;
            stock.products += cost.products;
            stock_words += words;
            for h in &co.hosts {
                let mixed = joint.hosts.iter().find(|v| v.0 == h.seg).unwrap();
                assert_eq!(mixed.3.iter().filter(|&&w| w == co.target.columns()).count(), h.ports.len());
            }
            for (p, &base) in co.target.parts.iter().zip(&co.target.placement().1) {
                for lane in 0..1 << p.entry_vars {
                    let sigma = joint.first[part] + lane;
                    assert!(pointers.insert(PointerLinkCo::encode_pointer(&joint.chunks, sigma)));
                    assert_eq!(
                        joint.resolve(sigma, p.columns.len()),
                        natural.resolve(base + lane, p.columns.len())
                    );
                    assert_eq!(joint.resolve(sigma, p.columns.len() + 1), None);
                }
                part += 1;
            }
        }
        let (merged, words) = joint.cost(&layout);
        assert_eq!(joint.resolve(pointers.len(), RECORD_WORDS), None);
        eprintln!(
            "virtual calls lv={lv} links={} hosts={}->{} chunks={:?} ptr_words={stock_words}->{words} stock={stock:?} merged={merged:?} mask_slots={}->{}",
            links.len(),
            links.iter().map(|co| co.hosts.len()).sum::<usize>(),
            joint.hosts.len(),
            joint.chunks,
            stock.slots(),
            merged.slots()
        );
    }
}
