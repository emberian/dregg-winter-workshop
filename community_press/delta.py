"""The Singing Delta. One tide per issue, two gates and a memory in each pond.

An authenticated kernel receipt carries everything needed to hear a phrase.
Playback itself neither checks consensus nor confers a parcel on the listener.
"""

import io
import struct
import wave
from functools import lru_cache

from .kernel import digest

# Reeds in D major on one bank, bells in B minor on the other. Whole Hz.
_BANKS = {"east": (294, 330, 370, 440, 494, 587, 659),
          "west": (247, 294, 330, 370, 440, 494, 587)}
_DROPS = 7
_RATE = 24000


def play(issue, musician_id, branch, taps, fee=1):
    return {"op": "play", "issue": issue, "musician": musician_id,
            "branch": branch, "taps": taps, "fee": fee}


def land(parcel):
    return {"op": "land", "parcel": parcel}


def _score(branch, depth, taps):
    """Each gap steers the current one, two or three reeds up the bank."""
    if (branch not in ("east", "west") or type(depth) is not int or depth < 0
            or depth % _DROPS or type(taps) is not list or not 1 <= len(taps) <= 64):
        raise ValueError("bad bank, depth or phrase")
    notes = []
    position = depth // _DROPS
    previous = -1
    for tick in taps:
        if type(tick) is not int or not previous < tick < 480:
            raise ValueError("use increasing integer tap times in [0, 480)")
        if previous >= 0:
            position += min(3, 1 + (tick - previous) // 24)
        notes.append([tick, _BANKS[branch][position % 7], 4 if tick % 60 == 0 else 3])
        previous = tick
    return notes


def decide(state, command, signers):
    if type(command) is not dict:
        raise ValueError("expected a delta command")
    river = state["apps"].get("delta", {"issue": 0, "pending": {},
                                        "ponds": {"east": 0, "west": 0}})
    pending = river["pending"]
    ponds = river["ponds"]
    if command.get("op") == "land" and set(command) == {"op", "parcel"}:
        parcel = command["parcel"]
        if type(parcel) is not str or parcel not in pending:
            raise ValueError("no outstanding parcel")
        musician, bank = pending[parcel]
        if musician not in signers:
            raise ValueError("only the commissioned musician may land this parcel")
        del pending[parcel]
        ponds[bank] += _DROPS
        return {"parcel": parcel, "branch": bank, "depth": ponds[bank]}, [], []

    if (command.get("op") != "play" or
            set(command) != {"op", "issue", "branch", "musician", "fee", "taps"}):
        raise ValueError("unknown delta command")
    editor = state["editor"]
    musician = command["musician"]
    issue, fee = command["issue"], command["fee"]
    bank, taps = command["branch"], command["taps"]
    if (type(musician) is not str or musician == editor
            or musician not in signers or editor not in signers):
        raise ValueError("need editor and distinct musician")
    if (type(issue) is not int or issue != river["issue"] + 1
            or type(fee) is not int or fee <= 0 or type(bank) is not str):
        raise ValueError("need next issue, positive commission and bank")
    depth = ponds.get(bank)
    score = _score(bank, depth, taps)
    result = {**command, "edition": state["name"], "editor": editor,
              "depth": depth, "drops": _DROPS, "score": score, "instrument": 1}
    parcel = digest(["delta/parcel/v1", result])
    pending[parcel] = [musician, bank]
    river["issue"] = issue
    state["apps"]["delta"] = river
    return {**result, "parcel": parcel}, [], [[editor, musician, fee]]


def replay(receipt):
    """Check the instrument relation against the supplied performance receipt."""
    result = receipt.get("result")
    if (receipt.get("app") != "delta" or type(result) is not dict
            or result.get("op") != "play" or result.get("instrument") != 1
            or result.get("drops") != _DROPS):
        raise ValueError("need a delta performance receipt")
    notes = _score(result.get("branch"), result.get("depth"), result.get("taps"))
    checked = {k: v for k, v in result.items() if k != "parcel"}
    if notes != result.get("score") or digest(["delta/parcel/v1", checked]) != result.get("parcel"):
        raise ValueError("changed performance")
    return notes


@lru_cache(maxsize=10)
def _voice(hz):
    """Integer parabolic oscillator with a fast attack and a decaying overtone."""
    def tone(phase):
        x = (phase % _RATE) - _RATE // 2
        return x * (_RATE // 2 - abs(x)) // 3600

    frames = []
    for i in range(_RATE):
        envelope = min(144, i) * (_RATE - i) ** 3
        phase = hz * i
        sound = (tone(phase) + tone(2 * phase) // 4
                 + tone(3 * phase + i) * (_RATE - i) // (3 * _RATE))
        frames.append(sound * envelope // (144 * _RATE ** 3))
    return tuple(frames)


def wav(receipt):
    """Render eight seconds of mono 16-bit PCM. No synthesizer or audio device."""
    mix = [0] * (_RATE * 8)
    for tick, hz, accent in replay(receipt):
        offset = tick * (_RATE // 60)
        for j, sample in enumerate(_voice(hz)[:len(mix) - offset]):
            mix[offset + j] += sample * accent
    # A dotted eighth echo at 120 bpm and a short fade for late taps.
    delay = _RATE * 3 // 8
    for i in range(delay, len(mix)):
        mix[i] += mix[i - delay] // 4
    for i in range(1, 241):
        mix[-i] = mix[-i] * (i - 1) // 240
    peak = max(map(abs, mix))
    pcm = struct.pack(f"<{len(mix)}h", *(v * 27000 // peak for v in mix))
    buffer = io.BytesIO()
    with wave.open(buffer, "wb") as out:
        out.setparams((1, 2, _RATE, 0, "NONE", ""))
        out.writeframes(pcm)
    return buffer.getvalue()
