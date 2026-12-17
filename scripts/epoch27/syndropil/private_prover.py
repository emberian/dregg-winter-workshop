"""Private Bonsai shape accounting. --toy checks the tiled Ristretto endpoint only."""
import csv
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve()
NOTES = HERE.parents[3] / 'docs/notes'
M = 511 * 127 * 5120 * (2**26 - 1)
P61 = 2**61 - 2**54 + 1


def costs():
    fixture = json.loads((NOTES / "trajectory-replay.json").read_text())
    draws = len(fixture['answer'])
    time = draws - 1 + len(fixture['prompt'])
    with (NOTES / "trajectory-precision.csv").open() as f:
        trunk = [(int(r['inputs']), int(r['outputs'])) for r in csv.DictReader(f)]
    assert (len(trunk), draws, time) == (256, 64, 70)
    head = (5120, 248320)
    shapes = [*trunk, head]
    nin, nout = (sum(x) for x in zip(*trunk))
    weights = sum(k*n for k, n in shapes)
    print('W entries, reference dense MACs', weights,
          sum(k*n*time for k, n in trunk) + draws*head[0]*head[1])
    print('trunk X, Y, bytes', nin*time, nout*time, (2*nin+4*nout)*time)
    print('tile, registered rows, row bytes, generators, MSM terms, retained bytes, standalone B')
    for g in (1, 4, 8, 16, 32, 64):
        assert all(n % g == 0 for k, n in shapes)
        rows = sum(n//g for k, n in shapes)
        width = max(k for k, n in shapes)*g
        retained = sum(k for k, n in shapes)*g*32
        print(g, rows, rows*32, width, rows+width, retained,
              32*(len(shapes)+2*(width-1).bit_length()+6))
    assert 2*M < 2**56 and P61 - 2*M - 1 >= 2**57
    cells = draws * (1 << head[1].bit_length())
    print('max tick, padded cells', M, cells)
    print('bits, limbs, digits, bins, uncompressed digit+inverse B, packed digit B')
    for b in (12, 14, 19, 28):
        limbs = (56+b-1)//b
        count = limbs*cells
        print(b, limbs, count, 2**b, 64*count, count*b//8)
    print('jobs, projected entries/job, head digits, X+Y bytes, head cubic scalars')
    for jobs in (1, 8, 64):
        print(jobs, weights//jobs, 3*cells*jobs, (2*nin+4*nout)*time*jobs,
              3*((cells*jobs).bit_length()-1))


def toy():
    sys.path.insert(0, str(HERE.parents[1]))
    import log_opening as log
    from weight_opening import eq, dot, fresh, g, scalar_commit, P
    from secrets import token_bytes
    # Output j=16*h+l. Committed row h at coordinate 16*i+l contains W[j,i].
    shapes = [(3, 48), (5, 32)]
    original, tiles, blinds, pins, rows = [], [], [], [], []
    for k, n in shapes:
        w = [[(37*j+13*i+7*i*j) % 127-63 for i in range(k)] for j in range(n)]
        a = [[w[j+l][i] for i in range(k) for l in range(16)] for j in range(0,n,16)]
        b = [fresh() for _ in a]
        c = [g.commit(v,r) for v,r in zip(a,b)]
        original.append(w)
        tiles.append(a)
        blinds.append(b)
        pins.append((g.release_id(c,16*k),16*k))
        rows.append(c)
    ctx = token_bytes(32)
    low = eq([fresh() for _ in range(4)])
    x = eq([fresh() for _ in range(3)])[:5]
    right = [a*b % P for a in x for b in low]
    left = [eq([fresh() for _ in range((len(t)-1).bit_length())])[:len(t)] for t in tiles]
    packet, values = log.prove_batch(pins, ctx, tiles, blinds, left, right)
    for index, ((k,n), w, l, (y,b)) in enumerate(zip(shapes,original,left,values)):
        expected = dot([a*z % P for a in l for z in low], [dot(r,x[:k]) for r in w])
        assert y == expected and packet[32*index:32*index+32] == scalar_commit(y,b)
    assert log.verify_batch(pins,ctx,rows,left,right,packet)
    assert not log.verify_batch(pins,ctx,rows,left,right[::-1],packet)
    assert not log.verify_batch(pins,ctx+b'x',rows,left,right,packet)
    # Prove with a shifted tile layout while claiming the genuine enrollment.
    changed = [[r[1:]+r[:1] for r in t] for t in tiles]
    wrong, _ = log.prove_batch(pins,ctx,changed,blinds,left,right)
    assert not log.verify_batch(pins,ctx,rows,left,right,wrong)
    print('toy tiled packet accepted, reordered query, replay and altered layout rejected', len(packet))


if __name__ == '__main__':
    costs()
    if '--toy' in sys.argv:
        toy()
