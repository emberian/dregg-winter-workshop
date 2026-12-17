"""Compile the fixed Quarter reverse sumchecks for RowSlots.

Each input and result denotes one GF(2^320) element. Operands address
earlier elements only. The 11 external values are explicitly *unverified*
public circuit evaluations in folded form, not proof messages.
"""
from pathlib import Path

# Slot coefficients still owed by the public weight evaluators. The last
# item is the sum of the four coefficients on the GKR bottom segments.
EXTERNAL = [96, 95, 138, 519, 520, 523, 526, 529, 532, 535]
CONSTANTS = [1, 2, 3, 0xfffffffffffffff6, 0x7ffffffffffffffb]  # 1,2,3,1/3,1/6


def hints(compact):
    def slot(i):
        return compact[1032+40*i:1072+40*i]
    bottom = 0
    for j in range(477, 481):
        bottom ^= int.from_bytes(slot(j), 'little')
    return b''.join(map(slot,EXTERNAL)) + bottom.to_bytes(40,'little')


def build():
    ops, memo = [], {}
    count = 0

    class Node(int):
        def op(self, other, kind):
            assert isinstance(other, Node)
            a, b = sorted((int(self), int(other)))
            key = (kind,a,b)
            if key not in memo:
                memo[key] = Node(count+len(ops))
                ops.append(key)
            return memo[key]

        def __mul__(self, other):
            if self == one:
                return other
            if other == one:
                return self
            return self.op(other,1)

        def __xor__(self, other):
            return self.op(other,0)

    def inputs(size):
        nonlocal count
        assert not ops
        count += size
        return list(map(Node, range(count-size,count)))

    one,two,three,inv3,inv6 = inputs(5)
    ch = inputs(264)          # first 40 bytes of each pair
    initial = inputs(8)       # last eight coordinates of the GKR top point
    opened = inputs(7)        # one AND and six Keccak product openings
    terminals = inputs(11)
    slots = [None]*578
    for i,v in zip(EXTERNAL,terminals):
        slots[i] = v
    power = [one]
    for _ in range(26):
        power.append(power[-1]*ch[263])

    def reverse(start, rounds, index, weight, degree=2, lagrange=False):
        # The adjoint of each sumcheck update yields the slot coefficients
        # and the weight on the previous claim. Some rounds use evaluation
        # nodes 0,1,2,3 while the others transmit monomial coefficients.
        for i in reversed(range(rounds)):
            x = ch[start+i]
            if lagrange and degree == 3:
                u = weight*inv6
                a = u*(x^two)*(x^three)
                b = u*x*(x^one)
                values = [a,b*(x^three),b*(x^two)]
                weight = a*x
            elif lagrange:
                u = weight*inv6
                weight = weight*inv3*x*(x^two)
                values = [u*(x^three)*(x^two),u*x*(x^one)]
            else:
                sx = weight*x
                sx2 = sx*x
                values = [weight,sx^sx2]
                if degree == 3:
                    values.append(sx^(sx2*x))
                weight = sx
            off = index+degree*i
            slots[off:off+degree] = values
        return weight

    # Word outer, inner and two product equations.
    reverse(12,18,0,one,3,True)
    w = reverse(31,19,57,power[1])
    e,gamma = ch[50],ch[30]
    gate = slots[96] ^ (power[3]*e)
    slots[54:57] = [w^(power[2]*e), (w*gamma)^(power[3]*opened[0]), (w*gamma*gamma)^gate]
    slots[97:99] = power[2:4]
    # Wiring sum and quadratic rounds.
    slots[99] = power[4]^reverse(59,19,100,power[5])

    # Six GKR layers. Propagate the claim's weight through positions and
    # then packs. The first pack point straddles Keccak squeeze boundaries.
    scales = []
    point = initial
    for layer in range(6):
        start = 98+20*layer
        w = reverse(start,11,159+52*layer,power[6+layer],3)
        scales.append(w)
        next_point = ch[start-8:start]
        for j,(x,y) in enumerate(zip(next_point,point)):
            off = 143+52*layer+2*j
            slots[off:off+2] = [w*(x^y),w*((x*x)^y)]
        point = next_point
    scales.append(reverse(210,11,455,power[12]))
    for layer in range(6):
        prod = 520+3*layer
        slot = 192+52*layer
        beta = ch[109+20*layer]
        a,b = power[14+2*layer:16+2*layer]
        slots[prod+1:prod+3] = [a,b]
        w = scales[layer+1]
        slots[slot:slot+3] = [
            slots[prod]^(b*ch[241])^w,
            (beta*w)^(ch[241]*a),
            (beta*beta*w)^(opened[layer+1]*b),
        ]

    # Shared pointer link. Both groups of four boundaries occur in reverse
    # segment order. The four equality weights sum to one.
    ptr = [reverse(222,19,481,power[13],2,True)]
    for _ in range(7):
        ptr.append(ptr[-1]*ch[221])
    bottom = terminals[-1]^ptr[4]^ptr[5]^ptr[6]^ptr[7]
    for off,(x,y),scale,links in [(139, initial[-2:], scales[0], ptr[:4]),
                                  (477, point[-2:], bottom, ptr[4:])]:
        lo,hi = scale*(one^x),scale*x
        weights = [lo*(one^y),hi*(one^y),lo*y,hi*y]
        slots[off:off+4] = [a^b for a,b in zip(weights,reversed(links))]

    # Last 40 independent pads of the uniform claim batch.
    reverse(243,20,538,power[26])
    assert len(slots)==578 and all(isinstance(v,Node) for v in slots)
    assert count+len(ops) < 4096
    return count,ops,slots


def emit():
    count,ops,slots = build()
    print(f'{count} inputs, {len(ops)} operations, {sum(k for k,_,_ in ops)} products')
    # One opcode bit and two 12-bit operands. All registers are immutable.
    program = b''.join(((k<<24)|(a<<12)|b).to_bytes(4,'big') for k,a,b in ops)
    indices = b''.join(v.to_bytes(2,'big') for v in slots)
    dest = Path(__file__).resolve().parents[1]/'lean/Dreggference/Evm/RowSlotData.lean'
    with dest.open('w') as f:
        print('-- Generated by dreggference/scripts/row_slots.py\nnamespace Dreggference.Evm.RowSlots',file=f)
        print(f'def inputCount : Nat := {count}\ndef opBytes : Nat := {len(program)}',file=f)
        for name,data in [('ops',program),('indices',indices)]:
            words = [data[j:j+32].hex().ljust(64,'0') for j in range(0,len(data),32)]
            print(f'def {name} : List Nat := [\n  0x'+',\n  0x'.join(words)+']',file=f)
        print('end Dreggference.Evm.RowSlots',file=f)


if __name__ == '__main__':
    emit()
