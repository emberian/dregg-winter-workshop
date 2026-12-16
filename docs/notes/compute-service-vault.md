# Recover an operator without leaving a live wallet on disk

16 December 2026 · private Linux pilot · disposable test identities only

The [operator vault](../../scripts/compute_service/vault.py) holds a directory
of private files on `/dev/shm` while the operator runs. Its persistent records
are two encrypted slots and a separate 40-byte checkpoint. The operator
supplies **32 random bytes** from an already open file descriptor at its
current offset. Treat that record as a key. Do not use a human password,
argument, environment variable or a master file stored with the ciphertext.
Use a fresh independent key for each vault.

## Integration contract

Use Python 3.10+ on Linux with `cryptography` installed and umask 077.
Create an independent 0700 directory for each head, with trusted ancestors.
Both the store directory and the head's parent are locked exclusively.
The caller supplies the descriptor and closes it. This snippet assumes
`scripts` is on the import path.

```python
from compute_service.vault import Vault

with Vault(store_dir, head_file, master_fd, create=provisioning) as vault:
    state_dir = vault.path
    # Serialize changes in this tree. Wait for the writer to quiesce.
    generation = vault.checkpoint()
    # Only now expose the corresponding success to peers.
```

Use `create=True` only for new state. It requires an empty or absent
store and absent head, and commits an empty generation one. Restart
uses `create=False` with the original key, slots and independent head.
Rebind Unix sockets after restart. Empty directories are preserved,
including consumed admission markers. Only private directories and
owner-only regular files with a single link are supported. The current
limit is 8,192 entries and 32 MiB including names and framing.

A checkpoint packs a deterministic byte stream, derives a new key with
HKDF-SHA256 and a random 16-byte salt, and uses AES-256-GCM. The authenticated
header binds the version, generation, salt and random 12-byte nonce. The
inactive slot is synced and renamed, then the supervisor rechecks the
working tree. Only a matching second scan allows publication of the
generation and SHA-256 of the complete envelope. Parent directories are
synced. The independent head selects one exact ciphertext. There is no
fallback to an older slot on any verification error.

## Why these tests matter

| Observation | Required result |
|---|---|
| Crash after slot sync but before head publication | Restore the prior committed generation |
| Lost reply after head publication | Restore the newly committed generation |
| Both slots rolled back while the current head survives | Refuse the earlier wallet and seat state |
| Modified ciphertext plus recomputed public digest | AEAD authentication fails |
| Competing writer or a change between scans | Refuse to publish a competing checkpoint |
| Cold restore | Restore wallet files and admission markers, omit sockets |

Run [the tests](../../scripts/compute_service/test_vault.py) on a private
host. Set `PRIVATE_PURCHASE` to the compatible native controller to include
a real wallet re-export and signing-identity restart test.

```sh
swarm-build taskset -c 4,5 python3 -m unittest discover -s scripts/compute_service -p test_vault.py -v
```

The original nine storage tests passed in 0.337 s on hbox with real tmpfs.
The Mac run replaces only the tmpfs allocator and skips the Linux native
check.

## Trust boundary

The two scans catch ordinary changes during a snapshot. They cannot
replace writer serialization. An uncheckpointed admission, reservation,
intent, credit or payout may be lost after sudden death. Explicitly flush
before dependent effects. Context exit discards uncommitted work. A
checkpoint error after the head rename requires reopening to learn what
became durable. Keep records required by other consumers even after
payment, as in the [retention experiment](compute-retention.md).

If the independent head and both slots are rolled back together, old
state can be opened. This implementation has no independent monotone
hardware counter or external consensus service. Snapshot size and
generation leak. Memory, same-account processes, swap, core dumps,
whole-machine backups and residual tmpfs files after SIGKILL remain in
the trust boundary. The supervisor must ensure every child is stopped
before releasing its lock. Protect live credentials and key provisioning
separately. This pilot provides encrypted snapshots and specific recovery
checks, not a hardware-backed wallet or safe public custody.
