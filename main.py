import os, sys

# masks: bit v (1..8) set <=> value v possible
LE = [0, 0b10, 0b110, 0b1110, 0b11110, 0b111110, 0b1111110, 0b11111110, 0b111111110]
GE = [0b111111110, 0b111111110, 0b111111100, 0b111111000, 0b111110000,
      0b111100000, 0b111000000, 0b110000000, 0b100000000, 0]

_CACHE = {}

def build(N, ineqs):
    M = N * N
    cached = _CACHE.get(N)
    if cached is None:
        peers = []
        for r in range(N):
            for c in range(N):
                peers.append(tuple([r * N + j for j in range(N) if j != c] +
                                   [i * N + c for i in range(N) if i != r]))
        units = []
        for r in range(N):
            units.append(tuple(range(r * N, r * N + N)))
        for c in range(N):
            units.append(tuple(range(c, M, N)))
        cached = (peers, units)
        _CACHE[N] = cached
    peers, units = cached
    less = [[] for _ in range(M)]    # less[a] = cells that must exceed a
    greater = [[] for _ in range(M)] # greater[b] = cells that must be below b
    for a, b in ineqs:
        less[a].append(b)
        greater[b].append(a)
    less = [tuple(x) for x in less]
    greater = [tuple(x) for x in greater]
    degree = [len(less[i]) + len(greater[i]) for i in range(M)]
    # chain bounds: longest inequality chain ending/starting at each cell
    depth = [0] * M
    height = [0] * M
    for _ in range(N):
        changed = False
        for a, b in ineqs:
            if depth[b] < depth[a] + 1:
                depth[b] = depth[a] + 1; changed = True
            if height[a] < height[b] + 1:
                height[a] = height[b] + 1; changed = True
        if not changed:
            break
    full = (1 << (N + 1)) - 2
    init = [full & ~LE[depth[i]] & ~GE[N - height[i] + 1] for i in range(M)]
    return peers, less, greater, units, degree, init

def propagate(dom, queue, peers, less, greater, units, full):
    # queue: list of cells whose domain just shrank (stack)
    while True:
        while queue:
            i = queue.pop()
            d = dom[i]
            if not d:
                return False
            if d & (d - 1) == 0:  # singleton: remove from row/col
                nd_bit = ~d
                for p in peers[i]:
                    pd = dom[p]
                    if pd & d:
                        pd &= nd_bit
                        if not pd:
                            return False
                        dom[p] = pd
                        queue.append(p)
            # inequalities: i < b  =>  b > min(i);  a < i  =>  a < max(i)
            lo = (d & -d).bit_length() - 1
            cut = LE[lo]
            for b in less[i]:
                bd = dom[b]
                if bd & cut:
                    bd &= ~cut
                    if not bd:
                        return False
                    dom[b] = bd
                    queue.append(b)
            hi = d.bit_length() - 1
            cut = GE[hi]
            for a in greater[i]:
                ad = dom[a]
                if ad & cut:
                    ad &= ~cut
                    if not ad:
                        return False
                    dom[a] = ad
                    queue.append(a)
        # hidden singles in rows/columns
        progressed = False
        for unit in units:
            seen = 0
            twice = 0
            for i in unit:
                d = dom[i]
                twice |= seen & d
                seen |= d
            if seen != full:
                return False
            singles = seen & ~twice
            while singles:
                bit = singles & -singles
                singles ^= bit
                for i in unit:
                    if dom[i] & bit:
                        if dom[i] != bit:
                            dom[i] = bit
                            queue.append(i)
                            progressed = True
                        break
                else:
                    return False
            # naked pairs: two cells in a unit with the same 2 values
            # remove those values from the rest of the unit
            seen2 = {}
            for i in unit:
                d = dom[i]
                if d.bit_count() == 2:
                    j = seen2.get(d)
                    if j is None:
                        seen2[d] = i
                    else:
                        for k in unit:
                            if k != i and k != j and dom[k] & d:
                                nd = dom[k] & ~d
                                if not nd:
                                    return False
                                dom[k] = nd
                                queue.append(k)
                                progressed = True
        if not progressed:
            return True

def search(dom, peers, less, greater, units, degree, full):
    # MRV branch
    best = -1
    best_key = 999
    for i, d in enumerate(dom):
        pc = d.bit_count()
        if pc > 1:
            key = pc * 16 - degree[i]
            if key < best_key:
                best_key = key
                best = i
                if pc == 2 and degree[i] >= 4:
                    break
    if best < 0:
        return dom
    d = dom[best]
    while d:
        bit = d & -d
        d ^= bit
        nd = dom[:]
        nd[best] = bit
        if propagate(nd, [best], peers, less, greater, units, full):
            r = search(nd, peers, less, greater, units, degree, full)
            if r is not None:
                return r
    return None

def solve_one(N, givens, ineqs):
    peers, less, greater, units, degree, dom = build(N, ineqs)
    full = (1 << (N + 1)) - 2
    queue = [i for i in range(N * N) if dom[i] != full]
    for i, v in enumerate(givens):
        if v:
            dom[i] = 1 << v
            queue.append(i)
    if not propagate(dom, queue, peers, less, greater, units, full):
        return None
    return search(dom, peers, less, greater, units, degree, full)

def main():
    try:
        names = os.listdir('/input')
    except OSError:
        names = []
    if names:
        name = names[0]
        with open('/input/' + name, 'rb') as f:
            data = f.read()
    else:
        name = None
        data = sys.stdin.buffer.read()
    nums = list(map(int, data.split()))
    pos = 0
    T = nums[pos]; pos += 1
    out = []
    for _ in range(T):
        N = nums[pos]; K = nums[pos + 1]; pos += 2
        M = N * N
        givens = nums[pos:pos + M]; pos += M
        ineqs = []
        for _ in range(K):
            r1, c1, r2, c2 = nums[pos:pos + 4]; pos += 4
            ineqs.append((r1 * N + c1, r2 * N + c2))
        dom = solve_one(N, givens, ineqs)
        for r in range(N):
            base = r * N
            out.append(' '.join(str(dom[base + c].bit_length() - 1)
                                 for c in range(N)))
    text = '\n'.join(out) + '\n'
    if name is not None:
        out_name = name[:-3] + '.out' if name.endswith('.in') else name + '.out'
        with open('/output/' + out_name, 'w') as f:
            f.write(text)
    else:
        sys.stdout.write(text)

if __name__ == '__main__':
    main()
