//! Deterministic public fixtures. The article and request come from
//! the local reader, never from an issuer-supplied packet.
use dsig_sheetpan::StepError;
use panzk_zkvm::{
    word_ivc::arena::projection::{GroupCost, ObservationSet},
    zkhol::Dag,
    zolean::{HolTheory, hol_input_image},
};
use std::{fs, io::Write};

pub struct Request {
    pub export: usize,
    selection: Selection,
    mode: Mode,
}

enum Selection {
    Range(usize, usize),
    List(Vec<usize>),
    All,
}

enum Mode {
    Plan,
    Produce(String),
    Check(String),
}

impl Request {
    pub fn parse(cmd: &str, args: &mut impl Iterator<Item = String>) -> Self {
        let export = args.next().expect("export index").parse().unwrap();
        let start = args.next().expect("indices");
        let selection = match cmd {
            "--prove-env" | "--verify-env" => Selection::Range(
                start.parse().unwrap(),
                args.next().expect("entry count").parse().unwrap(),
            ),
            _ if start == "all" => Selection::All,
            _ => Selection::List(
                start
                    .split(',')
                    .map(|s| s.parse().expect("expected comma-separated indices"))
                    .collect(),
            ),
        };
        let mode = match cmd {
            "--plan-env" => Mode::Plan,
            "--prove-env" | "--pack-env" => Mode::Produce(args.next().expect("fresh output path")),
            _ => Mode::Check(args.next().expect("receipt path")),
        };
        Self {
            export,
            selection,
            mode,
        }
    }

    pub fn run(self, dag: &Dag) -> Result<(), StepError> {
        let image = hol_input_image(dag, &HolTheory::from_dag(dag), dag.steps.len() - 1, &[])
            .expect("build HOL input");
        let count = image.environment_len();
        let indices: Vec<_> = match self.selection {
            Selection::Range(first, n) if n <= count.saturating_sub(first) => {
                (first..first + n).collect()
            }
            Selection::Range(..) => return Err(StepError::BadStatement("outside environment")),
            Selection::List(ids) => ids,
            Selection::All => (0..count).collect(),
        };
        let request = ObservationSet::new(&indices, |i| image.environment(i))?;
        println!(
            "export={} requested={} distinct={} environment={count}",
            self.export,
            indices.len(),
            request.distinct()
        );
        match self.mode {
            Mode::Plan => report(&request.plan()?),
            Mode::Produce(path) => {
                // Keep the original deterministic first seed for the one-group fixture.
                let mut next = [69; 32];
                let mut rng = dsig_field::rng::XofRng::from_seed(next);
                let (packet, costs) = request.prove(|| {
                    let s = next;
                    rng.fill(&mut next);
                    s
                })?;
                fs::File::create_new(path)
                    .unwrap()
                    .write_all(&packet)
                    .unwrap();
                report(&costs);
                println!("wrote {} bytes", packet.len());
            }
            Mode::Check(path) => {
                let packet = fs::read(path).expect("read receipt file");
                let answers = request.verify(&packet)?;
                println!("verified {} bytes", packet.len());
                for (i, state) in indices.iter().zip(answers) {
                    println!("environment[{i}] = {state:?}");
                }
            }
        }
        Ok(())
    }
}

fn report(costs: &[GroupCost]) {
    println!(
        "receipts={} registrations={}",
        costs.len(),
        costs.iter().map(|c| c.registrations).sum::<usize>()
    );
    for (i, cost) in costs.iter().enumerate() {
        println!(
            "group={i} observations={} words={} rows={} program_words={}",
            cost.observations, cost.words, cost.rows, cost.program_words
        );
    }
}
