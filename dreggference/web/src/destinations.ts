import { labTools } from "./lab-tools";
import { flows } from "./flows/records";
import { cases } from "./flows/recovery";

export type Destination = { label:string; note:string; path:string; kind:string; icon:string; terms?:string };
const entry=(kind:string,icon:string)=>(path:string,label:string,note:string,terms=""):Destination=>
  ({label,note,path,kind,icon,terms});
const image=entry("Walkthrough","image"),page=entry("Experiment","workshop");
const wallet=entry("Wallet","wallet"), compute=entry("Inference","compute");
const log=entry("Activity","activity"), verify=entry("Proofs","verify");
const runs=flows.flatMap(flow=>flow.runs.map(run=>({
  kind:"Recorded run", icon:"runs",label:flow.title+" · "+run.name,note:run.outcome,
  path:"protocol/"+flow.id+"/"+run.id, terms:[flow.platform,flow.method,flow.id,...flow.actors].join(" ")
})));
export const destinations:Destination[]=[
  entry("Desk","activity")("desk","Desk","The live bench: readouts, the ledger, a proof to check here, and every object.","home start about overview glossary"),
  entry("Names","names")("names","Names","Claim a name and look one up privately in the lab directory.","naming oblivious directory EpochPIR register lookup principal"),
  entry("Grants","grants")("grants","Grant bench","Mint a grant, narrow it, hand it on and present it; refusals name the clause.","authmesh capability delegation attenuate budget expiry bushel"),
  entry("Agent","agent")("agent","Operatorless agent","Send mail to a shared agent and watch it think, pay from its vault and refuse steps outside its rules.","CommonsMind poa treasury wakeup epoch grant"),
  entry("Interchain","interchain")("interchain","Interchain journeys","Follow a payment on one chain becoming an effect on the other, and check the evidence here.","cross-chain Solana Ethereum bridge solver escrow"),
  wallet("solana2","Solana²","Swap shielded notes against a public pool with a proof your browser makes, and check a batch as a light client.","SolanaSquared cipherclerk shielded swap stealth ZODA light client"),
  verify("proofs","Proof gallery","Every proof artifact: verify it here, or read its recorded measurement.","recursion zkVM WETH9 SPL bank hash lattice JoinSplit"),
  ...labTools.map(t=>page("lab/"+t.path,t.label,t.description,t.group+" "+t.path+(t.path==="exchange"?" private swap bilateral RFQ":""))),
  image("image/inference","Bonsai · Layer selector","Follow a token through 24 layers and 96 projections.","compute neural network"),
  image("image/inference/simd","CPU · SIMD","Change eight inputs and follow 64 columns of Bonsai weights.","parallel scan processor"),
  image("image/inference/gpu","WebGPU checks","Trace a thread through the buyer’s private checks.","shader parallel GPU"),
  image("image/inference/copper","Patch bay","Follow live object links through copper traces or cables.","relations buchla"),
  image("image/history","Payment sequencer","Recorded locally: replay 32 calls and compare the resulting proofs.","sheetpan recursion"),
  image("image/payword","PayWord close","Recorded on this deployment: a PayWord channel's closing proof and settlement.","payword channel"),
  image("image/transfer","Private transfer","Recorded on this deployment: the statement, proof and receipt of a Solana payment."),
  image("image/swap","Swap","Recorded on this deployment: order funding and the fill in the pool.","solana trade"),
  image("image/sepolia","Sepolia payment","Recorded on Sepolia: an ETH deposit, transfer, publication and both exits.","ethereum"),
  image("image/pool","Live pool","The current deployment's Solana pool and recent operations, read live."),
  wallet("wallet","Solana wallet","Open your Devnet portfolio and scan notes."),
  wallet("receive","Receive a payment","Copy your Solana receiving descriptor."),
  wallet("send","Send a payment","Send a private note on Solana Devnet."),
  wallet("exit","Withdraw to a Solana wallet","Prove a withdrawal from Pool5 to a public Devnet address.","exit unshield payout"),
  wallet("swap","Swap tokens","Exchange test assets on Solana Devnet.","trade"),
  wallet("faucet","Devnet faucet","Fund a test balance."),
  wallet("recover","Recover a wallet payment","Check saved sends and orders on Solana.","pending lost"),
  wallet("sepolia","Ethereum wallet · Sepolia (experimental)","Send test ETH as encrypted notes. Gas payments are public.","shielded deposit receive withdraw publish root"),
  compute("buy","Bonsai inference · Solana Devnet","Pay with test SOL for a worker to compute on your encrypted data.","AI browser confidential"),
  compute("buy/native","Bonsai inference · on your machine","Run an encrypted order from a local host (Native R1) or read its receipt.","D12 worker payment refund GPU voucher 96 projections R1 native local"),
  compute("buy/ethereum","Bonsai inference · Ethereum Sepolia","The same purchase paid in test ETH. The payment is public.","AI browser unshielded billing confidential"),
  compute("gate","Action gate","Check here the proof that a model cleared or flagged a bridge withdrawal, then change a byte.","ERC-8551 Qwen verifiable inference receipt withdrawal screening slash claim digest"),
  log("activity","Solana transactions","Recent pool operations and fees on Solana Devnet."),
  log("activity/ethereum","Sepolia transactions","Recent vault and inference escrow transactions.","ETH Ethereum"),
  log("network","Deployment","The programs, contracts, pool and RPC endpoints this page talks to.","network addresses program verifier"),
  verify("verify","Check a receipt","Check a signed replay notice or a Native R1 receipt on this device.","calltree payment evidence offline R1 encrypted receipt signed replay"),
  verify("explorer","Inspect a Solana transaction","Read a transaction's public statement and replay its proof.","explorer"),
  verify("ethereum","Ethereum proofs","Verifier gas and calldata from local Anvil runs, and the archived Sepolia wallet test.","Sepolia EVM explorer"),
  entry("Interchain","interchain")("verify/finality","Check chain finality","Verify an Ethereum transfer, a test escrow or two frozen Solana banks in this browser, on recorded captures.","Fulu Votor committee consensus receipt"),
  verify("protocol","All recorded runs","Search and check the measured results of earlier experiments.","research archive"),
  verify("protocol/recover","Recovery cases","Browse interruptions and recovery by participant.","research"),
  ...runs,
  ...cases.map(([role,flow,run,label,note])=>entry("Recovery · "+role,"recover")(
    "protocol/recover/"+flow+"/"+run,label,note,"recovery "+role+" "+flow)),
];
