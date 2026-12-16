# Which roster may authorize a new encrypted order?

16 December 2026 · private pilot · Bonsai 2B PTQ1 · compact R1 Everyday80

Only a current roster signed by the independently pinned directory
authority can open a new route. A buyer who already authorized work can
still inspect the exact historical roster after the service moves or
expires. That recovery path must never allocate more work.

## What a buyer checks

The [directory](../../scripts/compute_service/directory.py) signs a complete
pair of provider cards. Each binds the service ID, Ed448 public key,
ML-DSA-44 public key digest, public wallet descriptor, private numeric
IPv4 endpoint, certificate and SHA-256 certificate fingerprint. The
signed body also identifies the pinned GGUF digest, execution profile,
epoch and half-open Unix time interval `[valid_from, expires)`. The
issuer rejects duplicate IDs, addresses, wallet owners, wallet directory
IDs or receipt keys. Textual DNS names and public endpoints are outside
the workshop profile. The Rust signer and buyer still check the actual
wallet descriptor algebra and the bound service award.

DRGDIR01 carries an Ed25519 signature over a domain separator and
canonical ASCII JSON. Total size is limited to 32 KiB. The issuer keeps
its key locally. Every verifier receives the public key through trusted
provisioning. Neither a fetched certificate nor a provider's own claim
can replace that anchor.

* `issue` publishes a complete signed pair via sync and atomic rename.
  Exact retries of a live epoch return identical bytes and never extend
  its lifetime. Changing the route, key or deadline requires a new epoch.
  The valid interval is at most one hour.
* `accept` verifies the signature, local model and execution profile.
  The buyer persists the authority digest, epoch, exact roster digest
  and local clock floor under a file lock. An old, still-valid signature
  is insufficient after observing a newer epoch. The first valid
  acceptance at a given epoch fixes its exact contents.
* `archive` checks signed contents without time-based admission.
  The [buyer](../../scripts/compute_service/buyer.py) retains the original
  order's signed roster and its digest. It checks that digest on restart.
  A newer route for unfinished work must preserve the operator and
  payee pins. Local confirmation of pending settlement needs no new
  service connection.
* `materialize` checks that every existing pin and wallet in a private
  order directory matches before writing missing records. It cannot
  silently replace a previous operator or beneficiary.

## Try to falsify those rules

Run the [offline tests](../../scripts/compute_service/test_directory.py)
on Unix with Python 3.11+ and OpenSSL 3+. Ephemeral test identities and
shape-only wallet bytes exercise discovery. No service, credentials,
ledger or model file is needed.

```sh
PYTHONPATH=scripts python3 -m unittest compute_service.test_directory -v
```

| Evidence changed | Required decision |
|---|---|
| Same epoch, same cards in reverse order, five seconds later | Return original wire and expiry |
| Same epoch and authority, valid second signature, different port | Refuse the conflict |
| Previously valid epoch still within its interval, newer epoch already seen | Refuse even after reopening the cache |
| At expiry, then roll local clock back one second | Refuse both attempts after prior admission |
| Same expired wire, retained for an already funded order | Verify its historical contents only |
| Alternate authority with a higher signed epoch | Refuse before moving the buyer's floor |
| Several concurrent writers and readers | Every read sees a complete version and the accepted epoch cannot regress |
| Missing first operator pin and conflicting second operator pin | Refuse without adding the first pin |

Eleven tests passed. They include a deliberately conflicting but correctly
signed roster. A test using only a corrupt signature could miss a verifier
that accepts any statement an authority has ever signed.

## Limits

This is a trusted-directory policy for two fixed operators. It does not
supply permissionless discovery, attested price or capacity, consensus time
or a finality witness. A verifier that has never seen the latest epoch can
still accept an older unexpired roster. Different buyers can see different
valid signatures at the same epoch. A rollback of a whole trusted state
directory can erase observations. Protect the verifier's state and clock
and the issuer's plaintext private key separately. A directory TTL does
not alter the signed funding slot, invalidate earned rights or prove a
refund can execute.
