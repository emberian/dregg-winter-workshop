import { labTools } from "./lab-tools";
import { flows } from "./flows/records";
import { cases } from "./flows/recovery";

export type Destination = { label:string; note:string; path:string; kind:string; icon:string; terms?:string };
const entry=(kind:string,icon:string)=>(path:string,label:string,note:string,terms=""):Destination=>
  ({label,note,path,kind,icon,terms});
const image=entry("Walkthrough","image"),page=entry("Tool","workshop");
const wallet=entry("Wallet","wallet"), compute=entry("Compute","compute");
const log=entry("Activity","activity"), verify=entry("Verify","verify");
const runs=flows.flatMap(flow=>flow.runs.map(run=>({
  kind:"Recorded run", icon:"runs",label:flow.title+" · "+run.name,note:run.outcome,
  path:"protocol/"+flow.id+"/"+run.id, terms:[flow.platform,flow.method,flow.id,...flow.actors].join(" ")
})));
export const counts=[labTools.length,runs.length,cases.length];
export const destinations:Destination[]=[
  entry("Home","explorer")("home","Home","What this site is, what you can do and which deployment it talks to.","start about overview glossary"),
  entry("Agent","agent")("agent","Operatorless agent","Post mail to a shared agent and watch its treasury rules and signed thoughts.","CommonsMind poa treasury wakeup"),
  ...labTools.filter(t=>t.path!=="poa").map(t=>page("lab/"+t.path,t.label,t.description,t.group+" "+t.path+(t.path==="exchange"?" private swap bilateral RFQ":""))),
  image("image/inference","Bonsai · Layer selector","Follow a token through 24 layers and 96 projections.","compute neural network"),
  image("image/inference/simd","CPU · SIMD","Change eight inputs and follow 64 columns of Bonsai weights.","parallel scan processor"),
  image("image/inference/gpu","WebGPU checks","Trace a thread through the buyer’s private checks.","shader parallel GPU"),
  image("image/inference/copper","Patch bay","Follow live object links through copper traces or cables.","relations buchla"),
  image("image/history","Payment sequencer","Recorded locally: replay 32 calls and compare the resulting proofs.","sheetpan recursion"),
  image("image/browser","Browser settlement","Recorded: the Solana payment for one encrypted-inference token.","payword compute"),
  image("image/transfer","Private transfer","Recorded: the statement, proof and receipt of a Solana payment."),
  image("image/swap","Funded swap","Recorded: order funding and the final swap in the pool.","solana trade"),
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
  log("activity","Solana transactions","Recent pool operations and fees on Solana Devnet."),
  log("activity/ethereum","Sepolia transactions","Recent vault and inference escrow transactions.","ETH Ethereum"),
  log("network","Deployment","The programs, contracts, pool and RPC endpoints this page talks to.","network addresses program verifier"),
  verify("verify","Check a receipt","Check a signed replay notice or a Native R1 receipt on this device.","calltree payment evidence offline R1 encrypted receipt signed replay"),
  verify("explorer","Inspect a Solana transaction","Read a transaction's public statement and replay its proof.","explorer"),
  verify("ethereum","Ethereum proofs","Verifier gas and calldata from local Anvil runs, and the archived Sepolia wallet test.","Sepolia EVM explorer"),
  verify("verify/finality","Check chain finality","Verify an Ethereum transfer, a test escrow or two frozen Solana banks in this browser.","Fulu Votor committee consensus receipt"),
  page("lab","All tools","Run an experiment in the Workshop.","Lab"),
  entry("Workshop","runs")("protocol","Recorded runs","Search and check the measured results of earlier experiments.","research"),
  entry("Workshop","recover")("protocol/recover","Recovery cases","Browse interruptions and recovery by participant.","research"),
  ...runs,
  ...cases.map(([role,flow,run,label,note])=>entry("Recovery · "+role,"recover")(
    "protocol/recover/"+flow+"/"+run,label,note,"recovery "+role+" "+flow)),
];
