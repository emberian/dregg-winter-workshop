//! Public specialization of immutable Arena traffic across activations.
use super::{Frame, L, SemEffect, StepError, WordSystem};

/// One item for each Arena operation in depth-first effect order.
/// Padding cells are implicit. No cell payloads come from the schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Off,
    Read(u64),
    Alloc,
}

const BAD_ROUTE: StepError = StepError::BadStatement("invalid Arena call route");

// A parent's continuation sees allocations in its children, but the
// child cannot read records allocated by the continuation.
fn visit<'a>(frames: &'a [Frame<'a>], id: usize, order: &mut Vec<(&'a Frame<'a>, &'a SemEffect)>) {
    let f = &frames[id];
    for (i, e) in f.region.effects.iter().enumerate() {
        if let SemEffect::Call(_) = e {
            if let Some(c) = f.children[i] {
                visit(frames, c, order);
            }
        } else {
            order.push((f, e));
        }
    }
}

pub(super) fn wire(
    frames: &[Frame<'_>],
    system: &mut WordSystem,
    image: &[u64],
    route: &[Access],
) -> Result<(), StepError> {
    let mut order = Vec::new();
    visit(frames, 0, &mut order);
    if order.len() != route.len() {
        return Err(BAD_ROUTE);
    }
    let initial = image.len() / 2;
    let mut suffix: Vec<[L; 2]> = Vec::new();
    let z = L::zero();
    for ((frame, e), &op) in order.into_iter().zip(route) {
        let mut bind =
            |i, expr: &L| system.push_lin(&z, &z, &L::word(frame.base + i).xor_with(expr));
        let on = op != Access::Off;
        let enable = L::from_const(if on { u64::MAX } else { 0 });
        if on {
            bind(frame.region.en_word, &enable);
        }
        match e {
            SemEffect::Read(p) => {
                bind(p.en_word, &enable);
                let [x, y] = match op {
                    Access::Off => [L::zero(), L::zero()],
                    Access::Read(a) => {
                        bind(p.addr_word, &L::from_const(a));
                        let i = usize::try_from(a).map_err(|_| BAD_ROUTE)?;
                        if i < initial {
                            [L::from_const(image[2 * i]), L::from_const(image[2 * i + 1])]
                        } else {
                            suffix.get(i - initial).ok_or(BAD_ROUTE)?.clone()
                        }
                    }
                    _ => return Err(BAD_ROUTE),
                };
                bind(p.fst_word, &x);
                bind(p.snd_word, &y);
            }
            SemEffect::Alloc {
                en_word,
                ptr_word,
                cells,
            } => {
                bind(*en_word, &enable);
                match op {
                    Access::Off => bind(*ptr_word, &z),
                    Access::Alloc => {
                        while !(initial + suffix.len()).is_multiple_of(cells.len()) {
                            suffix.push([L::zero(), L::zero()]);
                        }
                        for &[addr, x, y] in cells {
                            bind(addr, &L::from_const((initial + suffix.len()) as u64));
                            suffix.push([L::word(frame.base + x), L::word(frame.base + y)]);
                        }
                    }
                    _ => return Err(BAD_ROUTE),
                }
            }
            _ => return Err(BAD_ROUTE),
        }
    }
    Ok(())
}
