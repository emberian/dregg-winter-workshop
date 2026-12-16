//! Multi-theorem delivery from a pinned snapshot. Conditional sidecars
//! are discharged here, never inserted into the closed repository.
use super::*;
use interface::EIGHT;
use planner::{Cost, Objective::Bytes, Plan, Rule, Step, replay, search};

const MAX_PACKET: usize = 64 << 20;
const MAX_ROOTS: usize = 16;
const MAGIC: &[u8] = b"PPACK001";
const ROW_HEADER: usize = 1 + 32 + 1 + 4;
type Action = Rule<Key, ()>;

fn theorem(goal: dsig_binfield::BinDigest) -> Key {
    identity::theorem(&prime::prime_claim(goal, &[]))
}

fn request(names: &str) -> Res<Vec<Key>> {
    let roots = names
        .split(',')
        .map(|s| {
            let bounds: &[u32] = match s {
                "left" => &[2026],
                "right" => &[2033],
                "pair" => &[2026, 2033],
                "eight" => &EIGHT,
                other => return key(other),
            };
            Ok(theorem(prime::requested_goal(bounds)))
        })
        .collect::<Res<Vec<_>>>()?;
    if roots.len() > MAX_ROOTS {
        return Err("too many requests".into());
    }
    Ok(roots)
}

struct Recipe {
    file: &'static str,
    claim: Claim,
    inputs: Vec<Key>,
}

impl Recipe {
    // Hints only. The receiver always rechecks the referenced bytes.
    fn index(&self, cache: &Path) -> std::path::PathBuf {
        let permit = identity::permit(&self.claim, &self.claim.budgets[0]);
        cache.join("conditional").join(hex(&permit))
    }
}

fn recipes() -> Res<Vec<Recipe>> {
    let projection = |bound| {
        interface::local(
            &interface::projection_input(false)?.0.finish(),
            prime::requested_goal(&[bound]),
            interface::budget(false),
        )
    };
    let pair = [2026, 2033];
    let join = interface::local(
        &interface::join_input(&pair).finish(),
        prime::requested_goal(&pair),
        interface::budget(true),
    )?;
    Ok([
        ("left.zolean", projection(2026)?),
        ("right.zolean", projection(2033)?),
        ("join.zolean", join),
        ("linked-2026-2033.zolean", interface::link(7)?),
    ]
    .into_iter()
    .map(|(file, (claim, premises))| Recipe {
        file,
        claim,
        inputs: premises.into_iter().map(theorem).collect(),
    })
    .collect())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Route {
    Whole,
    Coded,
    Auto,
}

struct Request<'a> {
    policy: &'a Policy,
    release: Release,
    recipes: Vec<Recipe>,
    route: Route,
    cache: &'a Path,
    roots: Vec<Key>,
    header: Vec<u8>,
    limit: usize,
}

fn cached(cache: &Path, digest: &Key) -> Res<Vec<u8>> {
    let bytes = read(&cache.join(hex(digest)), 8 << 20)?;
    if sha256(&bytes) != *digest {
        return Err("damaged cached receipt".into());
    }
    Ok(bytes)
}

impl Request<'_> {
    // The package cannot provide its own import list or theorem names.
    // A step is usable only after its exact receipt and all imports pass.
    fn action(&self, kind: u8, digest: Key, receipt: &[u8], size: usize) -> Res<Action> {
        let (name, output, inputs) = if kind == 0 {
            let (output, _) = self.policy.verify(receipt)?;
            if !self
                .release
                .rows
                .iter()
                .any(|r| (r.claim, r.receipt) == (output, digest))
            {
                return Err("closed proof outside pinned snapshot".into());
            }
            ("closed", output, vec![])
        } else {
            let r = self
                .recipes
                .get(kind as usize - 1)
                .ok_or("unknown recipe")?;
            r.claim
                .verify(receipt)
                .map_err(|e| format!("{}: {e:?}", r.file))?;
            (r.file, theorem(r.claim.goal), r.inputs.clone())
        };
        Ok(Action {
            name,
            output,
            inputs,
            requires: vec![],
            cost: Cost {
                bytes: size as u64,
                produce_us: Some(0),
                verify_us: None,
            },
        })
    }

    fn offer(&self, kind: u8, receipt: &[u8]) -> Res<(Action, Vec<u8>)> {
        let digest = sha256(receipt);
        let (tag, body) = if cached(self.cache, &digest).is_ok() {
            (0, vec![])
        } else if self.route == Route::Whole {
            (1, receipt.to_vec())
        } else {
            let coded = da::delta(self.cache, receipt)?;
            if self.route == Route::Auto && receipt.len() <= coded.len() {
                (1, receipt.to_vec())
            } else {
                (2, coded)
            }
        };
        let mut row = vec![kind];
        row.extend(digest);
        row.push(tag);
        row.extend((body.len() as u32).to_be_bytes());
        row.extend(body);
        Ok((self.action(kind, digest, receipt, row.len())?, row))
    }

    fn pack(&self, dir: &Path, sidecars: &Path) -> Res<Vec<u8>> {
        // Only one candidate is needed for equivalent verified rules with
        // identical *ordered* imports. Distinct input sets stay in the race.
        let mut offers = BTreeMap::<_, (Action, Vec<u8>)>::new();
        let mut consider =
            |kind, receipt: Res<Vec<u8>>| match receipt.and_then(|b| self.offer(kind, &b)) {
                Ok((rule, row)) => {
                    let key = (rule.output, rule.inputs.clone());
                    if offers
                        .get(&key)
                        .is_none_or(|(_, old)| row.len() < old.len())
                    {
                        offers.insert(key, (rule, row));
                    }
                    true
                }
                Err(e) => {
                    eprintln!("skip candidate {kind}: {e}");
                    false
                }
            };
        let mut needed: BTreeSet<_> = self.roots.iter().copied().collect();
        // Reverse topological order of the verifier's fixed recipes.
        for (index, r) in self.recipes.iter().enumerate().rev() {
            if needed.contains(&theorem(r.claim.goal)) {
                let kind = index as u8 + 1;
                let mut retained = vec![];
                if let Ok(files) = fs::read_dir(r.index(self.cache)) {
                    for entry in files.flatten().take(MAX_RECORDS) {
                        if let Ok(id) = key(&entry.file_name().to_string_lossy()) {
                            retained.push(id);
                        }
                    }
                }
                retained.sort();
                let path = sidecars.join(r.file);
                if retained
                    .iter()
                    .any(|id| consider(kind, cached(self.cache, id)))
                    || (path.exists() && consider(kind, read(&path, 8 << 20)))
                {
                    needed.extend(&r.inputs);
                }
            }
        }
        for r in self
            .release
            .rows
            .iter()
            .filter(|r| needed.contains(&r.claim))
        {
            let receipt = cached(self.cache, &r.receipt)
                .or_else(|_| da::recover_with_cache(dir, self.cache, r.da));
            consider(
                0,
                receipt.and_then(|b| {
                    if sha256(&b) == r.receipt {
                        Ok(b)
                    } else {
                        Err("wrong recovered digest".into())
                    }
                }),
            );
        }
        let (rules, rows): (Vec<_>, Vec<_>) = offers.into_values().unzip();
        let limit = (self.limit - self.header.len()) as u64;
        let found = search(&rules, &self.roots, &[], Bytes, limit);
        let plan = found
            .ranked
            .first()
            .ok_or("no verified plan within byte limit")?;
        replay(plan, &rules, &self.roots, &[], Bytes, limit)?;
        let mut packet = self.header.clone();
        for step in &plan.steps {
            packet.extend(&rows[step.rule]);
        }
        if packet.len() != self.header.len() + plan.cost.bytes as usize {
            return Err("packet accounting mismatch".into());
        }
        Ok(packet)
    }

    fn verify(&self, packet: &[u8]) -> Res<Vec<(u8, Key, Vec<u8>)>> {
        let mut input = packet
            .strip_prefix(self.header.as_slice())
            .ok_or("wrong release, route or request")?;
        let mut rules = vec![];
        let mut steps = vec![];
        let mut ranks = BTreeMap::new();
        let mut checked = vec![];
        while !input.is_empty() {
            if rules.len() >= self.roots.len() + self.recipes.len() {
                return Err("too many steps".into());
            }
            let (head, rest) = input.split_at_checked(ROW_HEADER).ok_or("truncated row")?;
            let digest: Key = head[1..33].try_into().unwrap();
            let len = u32::from_be_bytes(head[34..38].try_into().unwrap()) as usize;
            let (body, rest) = rest.split_at_checked(len).ok_or("truncated payload")?;
            input = rest;
            let bytes = match head[33] {
                0 if len == 0 => cached(self.cache, &digest)?,
                1 if self.route != Route::Coded && len <= 8 << 20 => body.to_vec(),
                2 if self.route != Route::Whole => da::apply_delta(self.cache, body)?,
                _ => return Err("wrong delivery mode or size".into()),
            };
            if sha256(&bytes) != digest {
                return Err("receipt digest mismatch".into());
            }
            let rule = self.action(head[0], digest, &bytes, head.len() + len)?;
            let imports = rule
                .inputs
                .iter()
                .map(|k| ranks.get(k).copied().ok_or("missing or forward premise"))
                .collect::<Result<Vec<_>, _>>()?;
            if ranks.insert(rule.output, rules.len()).is_some() {
                return Err("duplicate theorem".into());
            }
            steps.push(Step {
                rule: rules.len(),
                imports,
            });
            println!(
                "rank={} {} receipt={} mode={} bytes={}",
                rules.len(),
                rule.name,
                hex(&digest),
                head[33],
                len
            );
            rules.push(rule);
            checked.push((head[0], digest, bytes));
        }
        let roots = self
            .roots
            .iter()
            .map(|k| ranks.get(k).copied().ok_or("missing target"))
            .collect::<Result<Vec<_>, _>>()?;
        let bytes = (packet.len() - self.header.len()) as u64;
        let plan = Plan {
            steps,
            roots,
            cost: Cost {
                bytes,
                produce_us: Some(0),
                verify_us: None,
            },
            score: bytes.into(),
        };
        replay(
            &plan,
            &rules,
            &self.roots,
            &[],
            Bytes,
            (self.limit - self.header.len()) as u64,
        )?;
        Ok(checked)
    }
}

pub(super) fn run(dir: &Path, policy: &Policy, cmd: &str, args: &[String]) -> Res<()> {
    let [head, names, route, cache, file, tail @ ..] = args else {
        return Err(
            "pack|receive HEAD GOALS whole|coded|auto CACHE FILE [SIDECARS for pack] [LIMIT]"
                .into(),
        );
    };
    let (sidecars, tail) = if cmd == "pack" {
        let (path, rest) = tail.split_first().ok_or("expected sidecar directory")?;
        (Some(Path::new(path)), rest)
    } else {
        (None, tail)
    };
    let limit = match tail {
        [] => MAX_PACKET,
        [n] => n
            .parse::<usize>()
            .map_err(|_| "expected byte limit")?
            .min(MAX_PACKET),
        _ => return Err("unexpected arguments".into()),
    };
    let head = key(head)?;
    let route = match route.as_str() {
        "whole" => Route::Whole,
        "coded" => Route::Coded,
        "auto" => Route::Auto,
        _ => return Err("expected whole, coded or auto".into()),
    };
    let roots = request(names)?;
    let header = [
        MAGIC,
        &head,
        &[route as u8, roots.len() as u8],
        &roots.concat(),
    ]
    .concat();
    if header.len() > limit {
        return Err("header exceeds byte limit".into());
    }
    let req = Request {
        policy,
        release: Release::load(dir, policy.root, head)?,
        recipes: recipes()?,
        route,
        cache: Path::new(cache),
        roots,
        header,
        limit,
    };
    let file = Path::new(file);
    let packet = if let Some(path) = sidecars {
        req.pack(dir, path)?
    } else {
        read(file, limit)?
    };
    let checked = req.verify(&packet)?;
    if sidecars.is_some() {
        put(file, &packet)?;
    } else {
        for &(kind, id, ref bytes) in &checked {
            put(&req.cache.join(hex(&id)), bytes)?;
            if kind != 0 {
                let index = req.recipes[kind as usize - 1].index(req.cache);
                put(&index.join(hex(&id)), &[])?;
            }
        }
    }
    println!(
        "verified {names} checks={} payload={} packet={}",
        checked.len(),
        checked.iter().map(|(_, _, b)| b.len()).sum::<usize>(),
        packet.len()
    );
    Ok(())
}
