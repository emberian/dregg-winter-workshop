from dataclasses import dataclass


@dataclass(frozen=True)
class Profile:
    """Keccak Poly64 WHIR, 17 packed variables, 4/4/4/5, first reduction 2."""

    rate: int
    counts: tuple
    tag: str = ""

    @property
    def depths(self):
        return (13 + self.rate, 11 + self.rate, 10 + self.rate)

    @property
    def queries(self):
        return tuple(zip(self.counts, self.depths))

    @property
    def rows(self):
        return tuple(n * w for n, w in zip(self.counts, (128, 384, 384)))

    @property
    def draws(self):
        return 768 + 4 * sum(self.counts)

    @property
    def fold(self):
        return 32 * sum(n * k for n, k in zip(self.counts, (14, 10, 6)))

    def whir(self, default):
        if self.rate == 5:
            return default
        # The profile fingerprint is public and fixed by Plonky3.
        # Changes to the domain labels are checked against full recordings.
        result = bytearray(default)
        result[72:104] = bytes.fromhex(self.tag)
        for pos, old in ((191, 5), (356, 7), (392, 10)):
            assert result[pos] == old
            result[pos] += self.rate - 5
        return bytes(result)


NORMAL = Profile(5, (43, 31, 22))
WIDE = Profile(
    8, (27, 22, 17), "103f840832f78ea998b8ad4b9743340c1165865f72e8e227f81241090910e7fa"
)
PROFILES = {p.rate: p for p in (NORMAL, WIDE)}
