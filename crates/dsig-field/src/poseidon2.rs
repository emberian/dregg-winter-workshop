//! Width-16 Poseidon2 over the base field, with the constants and S-box
//! trace order used by the commitment and circuit implementations.

use crate::Fp;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

pub const WIDTH: usize = 16;
pub const RATE: usize = 12;
pub const RF_HALF: usize = 4;
pub const RP: usize = 22;

pub struct RoundConsts {
    pub ext_init: [[Fp; WIDTH]; RF_HALF],
    pub internal: [Fp; RP],
    pub ext_term: [[Fp; WIDTH]; RF_HALF],
}

/// The round constants, drawn once from the `XofRng` stream seeded with
/// `b"dsig-dark-coord/poseidon2-rc-v2!"` and pinned by `tests::consts_match_xof_stream`.
const RC_TABLE: RoundConsts = RoundConsts {
    ext_init: [
        [Fp::new(165747798327160891), Fp::new(189697386920234242), Fp::new(1027097398859407951), Fp::new(515908736440357430), Fp::new(385327864917403796), Fp::new(1046730726976998375), Fp::new(477612574488011614), Fp::new(614817664857235695), Fp::new(1117311447947780063), Fp::new(1302525716841528511), Fp::new(1437819158946219262), Fp::new(2039893007032765153), Fp::new(1976100707059502547), Fp::new(880224063211876231), Fp::new(1317676529012886595), Fp::new(1576808437674858879)],
        [Fp::new(128621597224110465), Fp::new(1013087491866279390), Fp::new(82012154107495855), Fp::new(373982940740602859), Fp::new(437536667027610965), Fp::new(871924372439150390), Fp::new(1321449215903918164), Fp::new(246841945342649539), Fp::new(781003854810844675), Fp::new(345445560366393005), Fp::new(1346358036905030460), Fp::new(1579323178561886406), Fp::new(1330614606788698003), Fp::new(308601857062236653), Fp::new(26519999913915316), Fp::new(255112244064604144)],
        [Fp::new(970432538414307017), Fp::new(1340360955772992860), Fp::new(994311485117255325), Fp::new(497722909129843967), Fp::new(522703936037041931), Fp::new(594517904169614026), Fp::new(269153596776311180), Fp::new(886525478285957623), Fp::new(1655789024746401239), Fp::new(2008049605973991628), Fp::new(1496687687243840398), Fp::new(753799818154647964), Fp::new(1515371360145316889), Fp::new(669598751049841019), Fp::new(33806453873282831), Fp::new(1885150803368004308)],
        [Fp::new(1316917966567050213), Fp::new(2104225103497747105), Fp::new(749139770445995979), Fp::new(1516538391756893231), Fp::new(1683775767687137311), Fp::new(480796789717479942), Fp::new(756216838536761395), Fp::new(825383839945333776), Fp::new(2281638654326286761), Fp::new(790661383019167529), Fp::new(2095838451796180246), Fp::new(467854188532505749), Fp::new(140599492379897753), Fp::new(461216969138235536), Fp::new(2281532180540363788), Fp::new(582345324264694562)],
    ],
    internal: [Fp::new(484977991717872751), Fp::new(415390100080452977), Fp::new(1916115499016163424), Fp::new(2069521710456541098), Fp::new(1148096516540722416), Fp::new(1853777079922799664), Fp::new(1005672476513178870), Fp::new(299859311163081028), Fp::new(2282538528258148835), Fp::new(1893609483745579148), Fp::new(184109857549008620), Fp::new(1622411357847928088), Fp::new(709169658965000610), Fp::new(446181046358303093), Fp::new(1768552021254583551), Fp::new(1515733617085908872), Fp::new(617777823377104155), Fp::new(202542557581410742), Fp::new(1841818727312056706), Fp::new(1643076272173482531), Fp::new(101859001686454456), Fp::new(109607564867618283)],
    ext_term: [
        [Fp::new(1785862108681341036), Fp::new(2286722538337399977), Fp::new(1635852928201826088), Fp::new(92872254987400553), Fp::new(1928710128794410327), Fp::new(729414057746732302), Fp::new(687820373038750340), Fp::new(1917316832055774078), Fp::new(314667945833193613), Fp::new(1164908778487720387), Fp::new(220880989163351056), Fp::new(1594895368270881741), Fp::new(821772699512899206), Fp::new(523005639626306907), Fp::new(1829098114194812645), Fp::new(861623351161914326)],
        [Fp::new(825687847640477700), Fp::new(1193522811860744083), Fp::new(987336361911783319), Fp::new(475640753491719418), Fp::new(592290568784587012), Fp::new(1470970439287980710), Fp::new(734391498669588593), Fp::new(1603967924838630219), Fp::new(1745664146645863872), Fp::new(1093304584411736497), Fp::new(434998709365729459), Fp::new(179812178896183256), Fp::new(120274584906139071), Fp::new(2077856704394822193), Fp::new(2131855245731154071), Fp::new(1873228983014596436)],
        [Fp::new(293506335715145744), Fp::new(1792383918550802144), Fp::new(578923881678153833), Fp::new(619249626949621315), Fp::new(1216111282005796521), Fp::new(419164297473637703), Fp::new(1628733019259713756), Fp::new(954191810420243269), Fp::new(1069340983252872214), Fp::new(124076166556304101), Fp::new(1559268771777510553), Fp::new(1070010719272176437), Fp::new(1955837332742326245), Fp::new(444478206718843448), Fp::new(1299563904574034679), Fp::new(859922430331700307)],
        [Fp::new(145776793006863192), Fp::new(1945817393831649618), Fp::new(44999661838260978), Fp::new(975549034916837420), Fp::new(299273245037369870), Fp::new(1388459083645096725), Fp::new(977837919379990892), Fp::new(1743054250618257639), Fp::new(584144454738578155), Fp::new(1039928429351970698), Fp::new(1315282148660104623), Fp::new(123027098031887149), Fp::new(2259922205238333826), Fp::new(1470605346840089286), Fp::new(940778075097377003), Fp::new(1413277062889286651)],
    ],
};

pub fn consts() -> &'static RoundConsts {
    &RC_TABLE
}

/// Apply the standard `4 x 4` Poseidon2 MDS block `[[5,7,1,3],[4,6,1,1],[1,3,5,7],[1,1,4,6]]`.
#[inline]
fn mds4<T>(x: &mut [T; 4])
where
    T: Clone + core::ops::Add<Output = T>,
{
    let t0 = x[0].clone() + x[1].clone();
    let t1 = x[2].clone() + x[3].clone();
    let t2 = x[1].clone() + x[1].clone() + t1.clone();
    let t3 = x[3].clone() + x[3].clone() + t0.clone();
    let t4 = t1.clone() + t1;
    let t4 = t4.clone() + t4 + t3.clone();
    let t5 = t0.clone() + t0;
    let t5 = t5.clone() + t5 + t2.clone();
    let t6 = t3 + t5.clone();
    let t7 = t2 + t4.clone();
    x[0] = t6;
    x[1] = t5;
    x[2] = t7;
    x[3] = t4;
}

/// External `16 x 16` MDS layer `circ(2*M4, M4, M4, M4)`.
fn mat_external<T>(s: &mut [T; WIDTH])
where
    T: Clone + core::ops::Add<Output = T>,
{
    for chunk in s.chunks_exact_mut(4) {
        let mut b = [chunk[0].clone(), chunk[1].clone(), chunk[2].clone(), chunk[3].clone()];
        mds4(&mut b);
        chunk.clone_from_slice(&b);
    }
    let sums: [T; 4] = core::array::from_fn(|j| {
        s[j].clone() + s[4 + j].clone() + s[8 + j].clone() + s[12 + j].clone()
    });
    for i in 0..WIDTH {
        s[i] = s[i].clone() + sums[i % 4].clone();
    }
}

/// Internal `16 x 16` diffusion `M_I = 1 + diag(V)` with distinct powers of two (`det != 0 mod p`).
fn mat_internal_fp(s: &mut [Fp; WIDTH]) {
    let sum: Fp = s.iter().copied().sum();
    s[0] = sum - s[0] - s[0]; // diag -2: sum + (-2)*s[0]
    for (i, slot) in s.iter_mut().enumerate().skip(1) {
        *slot = sum + *slot * Fp::new(1u64 << (i - 1));
    }
}

pub const SBOXES: usize = 2 * RF_HALF * WIDTH + RP;

pub fn permute_fp(s: &mut [Fp; WIDTH]) {
    permute(s, |_| {});
}

#[cfg(feature = "alloc")]
pub fn permute_fp_traced(s: &mut [Fp; WIDTH], sboxes: &mut Vec<Fp>) {
    permute(s, |v| sboxes.push(v));
}

/// Width-16 `Poseidon2` 12-to-4 compression with 4 zero capacity limbs.
pub fn compress(input: &[Fp; RATE]) -> [Fp; 4] {
    let mut s = [Fp::ZERO; WIDTH];
    s[..RATE].copy_from_slice(input);
    permute_fp(&mut s);
    [s[0], s[1], s[2], s[3]]
}

/// All `SBOXES` round constants in application order (`ext_init`, `internal`, `ext_term`).
#[cfg(feature = "alloc")]
pub fn round_constants() -> Vec<Fp> {
    let rc = consts();
    let mut out = Vec::with_capacity(SBOXES);
    out.extend(rc.ext_init.iter().flatten());
    out.extend(rc.internal.iter());
    out.extend(rc.ext_term.iter().flatten());
    out
}

/// Trace a batch of zero-capacity rate inputs (`[Fp; RATE]` per row) into `SBOXES` transposed
/// column vectors aligned with [`sbox_columns`].
#[cfg(feature = "alloc")]
pub fn trace_sbox_columns(inputs: &[[Fp; RATE]]) -> Vec<Vec<Fp>> {
    let mut cols: Vec<Vec<Fp>> = (0..SBOXES).map(|_| Vec::with_capacity(inputs.len())).collect();
    let mut trace = Vec::with_capacity(SBOXES);
    for input in inputs {
        let mut s = [Fp::ZERO; WIDTH];
        s[..RATE].copy_from_slice(input);
        trace.clear();
        permute_fp_traced(&mut s, &mut trace);
        for (col, &v) in cols.iter_mut().zip(&trace) {
            col.push(v);
        }
    }
    cols
}

fn permute(s: &mut [Fp; WIDTH], mut record: impl FnMut(Fp)) {
    let rc = consts();
    mat_external(s);
    for r in 0..RF_HALF {
        for i in 0..WIDTH {
            let x = s[i] + rc.ext_init[r][i];
            s[i] = x * x * x;
            record(s[i]);
        }
        mat_external(s);
    }
    for r in 0..RP {
        let x = s[0] + rc.internal[r];
        s[0] = x * x * x;
        record(s[0]);
        mat_internal_fp(s);
    }
    for r in 0..RF_HALF {
        for i in 0..WIDTH {
            let x = s[i] + rc.ext_term[r][i];
            s[i] = x * x * x;
            record(s[i]);
        }
        mat_external(s);
    }
}

#[cfg(feature = "std")]
pub fn sbox_columns() -> &'static [String] {
    use std::sync::OnceLock;
    static COLS: OnceLock<Vec<String>> = OnceLock::new();
    COLS.get_or_init(|| {
        let mut names = Vec::with_capacity(SBOXES);
        for r in 0..RF_HALF {
            for i in 0..WIDTH {
                names.push(format!("f{r}_{i}"));
            }
        }
        for r in 0..RP {
            names.push(format!("p{r}"));
        }
        for r in 0..RF_HALF {
            for i in 0..WIDTH {
                names.push(format!("g{r}_{i}"));
            }
        }
        names
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rng::XofRng;

    /// `RC_TABLE` is exactly the `XofRng` stream seeded with the v2 domain string: the table is
    /// a compile-time copy of the stream, never a hand-edited one.
    #[test]
    fn consts_match_xof_stream() {
        let mut rng = XofRng::from_seed(*b"dsig-dark-coord/poseidon2-rc-v2!");
        let want = RoundConsts {
            ext_init: core::array::from_fn(|_| core::array::from_fn(|_| rng.fp())),
            internal: core::array::from_fn(|_| rng.fp()),
            ext_term: core::array::from_fn(|_| core::array::from_fn(|_| rng.fp())),
        };
        let got = consts();
        assert_eq!(got.ext_init, want.ext_init);
        assert_eq!(got.internal, want.internal);
        assert_eq!(got.ext_term, want.ext_term);
    }

    #[test]
    fn compress_and_trace_match_known_answer_vector() {
        let input: [Fp; RATE] = core::array::from_fn(|i| Fp::new(i as u64 + 1));
        let digest = compress(&input);
        assert_eq!(
            digest.map(Fp::value),
            [906882944078304346, 485323831055847716, 2135443702795363075, 887161628451085632]
        );
        let cols = trace_sbox_columns(&[input, [Fp::ZERO; RATE]]);
        assert_eq!(cols.len(), SBOXES);
        assert_eq!(sbox_columns().len(), SBOXES);
        assert_eq!(round_constants().len(), SBOXES);
        assert!(cols.iter().all(|c| c.len() == 2));
    }
}

