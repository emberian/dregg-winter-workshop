// SPDX-License-Identifier: AGPL-3.0-or-later
//! Arguments shared between the node CLI and the network rehearsal driver.
use std::path::PathBuf;
use clap::Subcommand;
use serde::Serialize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, clap::ValueEnum)]
#[serde(rename_all = "kebab-case")]
pub enum Part {
    /// All of a settlement but the transaction that settles.
    Settlement,
    /// A member's vote.
    Vote,
    /// A prover's proof.
    Proof,
}

impl Part {
    /// The line of a log that says it of `batch`. `more` is what else there is to say.
    pub fn line(self, batch: u64, more: &str) -> String {
        format!("{}{batch}{more}", self.words())
    }

    fn words(self) -> &'static str {
        match self {
            Part::Settlement => "amid the settlement of batch ",
            Part::Vote => "amid the votes on batch ",
            Part::Proof => "amid the proofs of batch ",
        }
    }

    /// The batch, if `line` is such a line.
    pub fn batch(self, line: &str) -> Option<u64> {
        let after = line.split_once(self.words())?.1;
        after[..after.find(|c: char| !c.is_ascii_digit()).unwrap_or(after.len())].parse().ok()
    }
}

#[derive(Clone, Copy, Debug, clap::Args)]
pub struct RunArgs {
    /// Which faults there are, and when: the same number gives the same ones. Without it one is drawn, and printed.
    #[arg(long)]
    pub seed: Option<u64>,
    /// How long the network is used.
    #[arg(long, default_value_t = 20)]
    pub minutes: u64,
    /// How many people use it at a time. Each opens two accounts, pays in, pays on and takes lamports out, and then the next one comes.
    #[arg(long, default_value_t = 4)]
    pub people: u32,
    /// Nothing is broken on purpose.
    #[arg(long)]
    pub calm: bool,
    /// It goes on past its minutes until every fault of the seed has been there. How many are is then no matter of how busy the machines were.
    #[arg(long)]
    pub every_fault: bool,
    /// Then the operator is gone for good: the slots pass, a stranger freezes the vault, and everybody leaves with what `follower-0` kept.
    #[arg(long)]
    pub to_the_end: bool,
    /// Beside the faults of the seed, one node each is killed in the middle of a batch: whoever settles, when all but the settlement itself is with Solana; a member that has voted; a prover that has proved.
    #[arg(long)]
    pub amid: bool,
    /// People bring no private orders. What such a run says is of everything else, and its result names what they left out.
    #[arg(long)]
    pub no_private_orders: bool,
    /// The slots of Solana within which whatever is owed has to come, where the vault's own lease and window are longer. It is this rehearsal's bound, and no rule of the protocol.
    #[arg(long, default_value_t = 1_500)]
    pub within: u64,
}

#[derive(Clone, Debug, clap::Args)]
pub struct TurnArgs {
    /// This producer takes half of its stake back before the turn. The epoch after the next is drawn without it.
    #[arg(long)]
    pub unstake: Option<String>,
    /// This node is away over the turn.
    #[arg(long)]
    pub away: Option<String>,
    /// Batches of the new epoch that have to be settled.
    #[arg(long, default_value_t = 4)]
    pub batches: u64,
}

#[derive(Debug, Subcommand)]
pub enum RehearseCmd {
    /// Run two independent custody books and one certified arbiter in this process.
    AtomicVaults,
    /// Make the network of a plan and wait until each of its nodes can do its work and every machine reaches it.
    Up {
        #[arg(long)]
        plan: PathBuf,
    },
    /// Make the network of a plan, have people use it while things break as a seed says and `watch` stands over it, and take it down.
    Run {
        #[arg(long)]
        plan: PathBuf,
        #[command(flatten)]
        how: RunArgs,
    },
    /// The same with a network that `up` made, which stays afterwards.
    Use {
        #[arg(long)]
        plan: PathBuf,
        #[command(flatten)]
        how: RunArgs,
    },
    /// Stop every process of a plan's network on every machine, keep the logs, and remove all else. Also after an `up` that failed, and as often as you like.
    Down {
        #[arg(long)]
        plan: PathBuf,
    },
    /// Between two uses of a network of producers: Solana goes on past the turn of the stakes' epoch, some nine days later, and the network has to go on in the new one.
    Turn {
        #[arg(long)]
        plan: PathBuf,
        #[command(flatten)]
        how: TurnArgs,
    },
    /// Pass requests to Solana on, each so many milliseconds later as the file `ms` says at the time.
    #[command(hide = true)]
    Far {
        #[arg(long)]
        bind_addr: String,
        #[arg(long)]
        to: String,
        #[arg(long)]
        ms: PathBuf,
    },
    /// Kill the first of these nodes of this machine that says that it is in the middle of a batch, and say which it was.
    #[command(hide = true)]
    Amid {
        #[arg(long)]
        root: PathBuf,
        #[arg(long)]
        part: Part,
        #[arg(long)]
        within_s: u64,
        nodes: Vec<String>,
    },
}
