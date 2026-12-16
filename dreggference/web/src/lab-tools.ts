// Shared by the Workshop finder, the Tools sidebar and its mobile picker.
// Keep this module free of dependencies on the prover or the wallet.
export const labTools = [
  { path: "naming", group: "Experiments", label: "Authmesh & EpochPIR",
    description: "Register a test name or query the shared directory." },
  { path: "ble", group: "Experiments", label: "Cuckoo encryption",
    description: "Encrypt a message for Alice and try Bob’s key." },
  { path: "lair", group: "Experiments", label: "Lair",
    description: "Test blind frames, pipelined calls, interval writes, replay and ratchets." },
  { path: "poa", group: "Experiments", label: "Operatorless agent",
    description: "Send test mail and track the agent’s treasury and wakeups." },
  { path: "zolean", group: "Experiments", label: "Reflective kernel",
    description: "Prove a statement and inspect the Zolean rules used." },
  { path: "exchange", group: "Role traces", label: "Paired exchange",
    description: "Check two shielded payments, public commitments and atomic rollback." },
  { path: "roles/market", group: "Role traces", label: "Operator selection",
    description: "Verify signed offers and draw an operator by bond weight." },
  { path: "roles/projection", group: "Role traces", label: "Encrypted projection",
    description: "Compare a valid pattern match with a signed incorrect result." },
  { path: "roles/tab", group: "Role traces", label: "PayWord settlement",
    description: "Settle a test voucher and refund the unused balance." },
  { path: "prover", group: "Inspection", label: "Browser prover",
    description: "Benchmark local WebAssembly proofs with one or more threads." },
  { path: "vault", group: "Inspection", label: "Ethereum vault",
    description: "Check note inclusion against your wallet’s selected network." },
  { path: "zkml", group: "Inspection", label: "Inference status",
    description: "Read the daemon’s latest model and verified tick count." },
  { path: "requests", group: "Live requests", label: "Escrow & messaging",
    description: "Send wallet-built escrow, memo or onion requests to the daemon." },
  { path: "bounty", group: "Live requests", label: "Bounty proof",
    description: "Submit a Flappy proof for a registered dungeon root." },
] as const;

export type LabPath = typeof labTools[number]["path"];
