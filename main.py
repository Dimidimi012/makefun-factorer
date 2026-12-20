import os
import sys

OPEN = bytes.maketrans(b"#\n", b"\0\0")
BITS = bytes(48 if i == 35 else 49 for i in range(256))
BITS01 = bytes.maketrans(b'#\n.SE', b'00111')  # wall/newline -> 0, open -> 1

# Merged solver v3: GPT-written solver (strips interval propagation,
# diagonal anti-diagonal bitset search, lattice parity BFS, two-array
# bidirectional BFS) with a dispatch layer fixing its weak classes:
#  - looped mazes (wall density 0.43-0.50): GPT's diagonal gate
#    (density <= 0.40) sent them to plain BFS (~25 ms); v2's
#    checkerboard bitset BFS does ~11 ms and aborts cheaply (~0.7 ms)
#    on corridor mazes, falling back to BFS.
#  - wide/tall random mazes (aspect >= 4, density <= 0.36): diagonal
#    search fails after ~8 ms and BFS takes ~55 ms; diagonal with a
#    small limit cap (16, waste ~4.7 ms, still catches small detours
#    and fast no-path) then checkerboard bitset (transposed when
#    wide) does ~23-27 ms.
# Everything else keeps GPT's paths (serpentines, no-path wall line,
# rand33, looped.3, perfect, open).

def strips(m, first, last, x, goal, n, step, across):
    left = 0
    right = n - 1
    dist = last - first
    span = n * step

    for i in range(first * across, (last + 1) * across, across):
        line = m[i:i + span:step]
        lo = n - len(line.lstrip(b"#"))
        if lo == n:
            return -1
        hi = len(line.rstrip(b"#")) - 1
        if line.find(b"#", lo, hi + 1) >= 0:
            return None

        a = lo if lo > left else left
        b = hi if hi < right else right
        if a > b:
            return -1
        if x < a:
            dist += a - x
            x = a
        elif x > b:
            dist += x - b
            x = b
        left = lo
        right = hi

    return dist + abs(goal - x)


def blocked_parity(m, w, h, c):
    if c >= h:
        outer = w
        inner = 1
        n = c
        count = h
    else:
        outer = 1
        inner = w
        n = h
        count = c

    stride = inner + inner
    jump = outer + outer
    for po in (0, 1):
        for pi in (0, 1):
            span = (n - pi) * inner
            wall = b"#" * ((n - pi + 1) >> 1)
            start = po * outer + pi * inner
            stop = count * outer + pi * inner
            for i in range(start, stop, jump):
                if m[i:i + span:stride] != wall:
                    break
            else:
                if outer == 1:
                    return pi, po
                return po, pi
    return None


def lattice_bfs(m, w, s, t, blocked):
    by, bx = blocked
    a = bytearray(w)
    a.extend(m.translate(OPEN))
    a.extend(bytes(w + 1))

    def seeds(p):
        y, x = divmod(p, w)
        p += w
        if x & 1 == bx:
            step = 1
        elif y & 1 == by:
            step = w
        else:
            return [p], 0
        return [q for q in (p - step, p + step) if a[q]], 1

    f, ds = seeds(s)
    g, dt = seeds(t)
    if not f or not g:
        return -1

    d = ds + dt
    for p in f:
        if p in g:
            return d

    b = a.copy()
    for p in f:
        a[p] = 0
    for p in g:
        b[p] = 0

    ww = w + w

    while f and g:
        if len(f) > len(g):
            f, g = g, f
            a, b = b, a

        d += 2
        nxt = []
        for p in f:
            if a[p - 1] and a[q := p - 2]:
                if not b[q]:
                    return d
                a[q] = 0
                nxt.append(q)

            if a[p + 1] and a[q := p + 2]:
                if not b[q]:
                    return d
                a[q] = 0
                nxt.append(q)

            if a[p - w] and a[q := p - ww]:
                if not b[q]:
                    return d
                a[q] = 0
                nxt.append(q)

            if a[p + w] and a[q := p + ww]:
                if not b[q]:
                    return d
                a[q] = 0
                nxt.append(q)

        f = nxt

    return -1


def bfs(m, w, s, t):
    a = bytearray(w)
    a.extend(m.translate(OPEN))
    a.extend(bytes(w + 1))
    b = a.copy()

    s += w
    t += w
    a[s] = 0
    b[t] = 0
    f = [s]
    g = [t]
    d = 0

    while f and g:
        if len(f) > len(g):
            f, g = g, f
            a, b = b, a

        d += 1
        nxt = []
        for p in f:
            if a[q := p - 1]:
                if not b[q]:
                    return d
                a[q] = 0
                nxt.append(q)

            if a[q := p + 1]:
                if not b[q]:
                    return d
                a[q] = 0
                nxt.append(q)

            if a[q := p - w]:
                if not b[q]:
                    return d
                a[q] = 0
                nxt.append(q)

            if a[q := p + w]:
                if not b[q]:
                    return d
                a[q] = 0
                nxt.append(q)

        f = nxt

    return -1


def diagonal_search(m, w, h, c, s, t, sy, sx, ty, tx, cap=64):
    dx = abs(tx - sx)
    dy = ty - sy
    distance = dx + dy
    limit = min(cap, 10 + (distance >> 4))

    if dx <= dy:
        ux = 1 if tx >= sx else -1
        uy = w
        x0 = sx if ux == 1 else c - 1 - sx
        y0 = sy
        width = c
        height = h
        origin = s
    else:
        ux = -w
        uy = 1 if tx < sx else -1
        x0 = h - 1 - ty
        y0 = tx if uy == 1 else c - 1 - tx
        width = h
        height = c
        origin = t
        dx, dy = dy, dx

    left = max(0, x0 - limit)
    top = max(0, y0 - limit)
    right = min(width, x0 + dx + limit + 1)
    bottom = min(height, y0 + dy + limit + 1)
    full = not left and not top and right == width and bottom == height

    width = right - left
    height = bottom - top
    x0 -= left
    y0 -= top
    origin -= x0 * ux + y0 * uy

    step = uy - ux
    size = width + height
    free = [0] * size
    bits = m.translate(BITS)
    lastx = width - 1

    for i in range(size - 1):
        hi = i if i < width else lastx
        lo = 0 if i < height else i - height + 1
        p = origin + i * uy - hi * step
        free[i] = int(bits[p:p + (hi - lo + 1) * step:step], 2) << lo

    wave = [0] * size
    low = high = x0 + y0
    target = low + distance
    goal = 1 << (x0 + dx)
    p = 1 << x0
    wave[low] = p
    free[low] ^= p

    budget = 800 + ((width * height) >> 4)

    for extra in range(limit + 1):
        while (p := (p | (p << 1)) & free[high + 1]):
            high += 1
            if high == target and p & goal:
                return distance + (extra << 1)
            free[high] ^= p
            wave[high] = p

        if extra == limit:
            break

        if low:
            low -= 1

        budget -= high - low
        if budget < 0:
            break

        p = 0
        for i in range(low, high):
            q = wave[i + 1]
            p = (p | (p << 1) | q | (q >> 1)) & free[i]
            wave[i] = p
            free[i] ^= p

        if low <= target < high and wave[target] & goal:
            return distance + ((extra + 1) << 1)

        high -= 1
        while low <= high and not wave[low]:
            low += 1

        if low > high:
            return -1 if full else None

        while not wave[high]:
            high -= 1
        p = wave[high]

    return None



def _bitset(chunk, W, s, e, budget):
    """Checkerboard-compressed bit-parallel BFS. Returns distance, -1,
    or None if budget/abort exceeded (caller falls back to _bidir).

    With odd stride W = 2k+1, linear index parity is the checkerboard
    colour, so each BFS layer lives in one half-width int. Neighbour
    offsets factor into two shifts per layer. Compressed indices are
    padded by k+1 bits: the factored even->odd expansion needs the
    intermediate bit j-k-1 to survive the right shift, otherwise the
    j-1 neighbour of top-row cells is lost."""
    if not (W & 1):
        chunk = chunk.replace(b'\n', b'\n\n')
        s += s // W
        e += e // W
        W += 1
    raw = chunk.translate(BITS01)
    if not (len(raw) & 1):
        # Odd length makes raw[::2]/raw[1::2] map to even/odd cells;
        # sentinel is a wall cell past the end of the grid.
        raw += b'0'
    if s > e:
        s, e = e, s
    k = W >> 1
    kp = k + 1
    even = int(raw[::-2], 2) << kp
    odd = int(raw[-2::-2], 2) << kp
    f = 1 << ((s >> 1) + kp)
    target = 1 << ((e >> 1) + kp)
    parity = s & 1
    tpar = e & 1
    if parity:
        odd ^= f
    else:
        even ^= f
    steps = 0
    while steps < budget:
        if parity:
            t = f | (f << kp)
            f = (t | (t >> k)) & even
            even ^= f
            parity = 0
        else:
            t = f | (f >> kp)
            f = (t | (t << k)) & odd
            odd ^= f
            parity = 1
        if not f:
            return -1
        steps += 1
        if parity == tpar and f & target:
            return steps
        # Corridor frontiers stay <= ~4 cells wide; open-ish searches
        # are far wider by now. Abandon to bidirectional BFS.
        if steps == 64:
            if f.bit_count() < 6:
                return None
        elif steps == 256 and f.bit_count() < 8:
            return None
    return None




def bitset_solve(m, w, h, c, s, t, distance):
    """v2 checkerboard bitset, transposing very wide mazes.
    Returns distance, -1, or None (abort/budget -> caller BFS)."""
    budget = 2 * distance + 512
    if budget < 1024:
        budget = 1024
    if c > 2 * h:
        rows = m.split(b'\n')
        tc = b'\n'.join(bytes(col) for col in zip(*rows))
        return _bitset(tc, h + 1, tc.find(b'S'), tc.find(b'E'), budget)
    return _bitset(m, w, s, t, budget)

def _solve_one(m):
    s = m.find(b"S")
    t = m.find(b"E")
    if s > t:
        s, t = t, s

    w = m.find(b"\n") + 1
    if not w:
        return t - s if m.find(b"#", s, t) < 0 else -1

    c = w - 1
    h = (len(m) + 1) // w

    if c == 1:
        return (t - s) // w if m.find(b"#", s, t) < 0 else -1

    sy, sx = divmod(s, w)
    ty, tx = divmod(t, w)
    delta = tx - sx
    dx = abs(delta)
    dy = ty - sy
    distance = dx + dy

    v = s + delta
    u = t - delta

    if delta >= 0:
        if m.find(b"#", s, v + 1) < 0 and 35 not in m[v:t:w]:
            return distance
        if m.find(b"#", u, t + 1) < 0 and 35 not in m[s:u:w]:
            return distance
    else:
        if m.find(b"#", v, s + 1) < 0 and 35 not in m[v:t:w]:
            return distance
        if m.find(b"#", t, u + 1) < 0 and 35 not in m[s:u:w]:
            return distance

    n = len(m)
    if n < 384:
        return bfs(m, w, s, t)

    if dx and dy:
        step = 1 if delta > 0 else -1
        x = dx
        y = dy
        p = s

        while x and y:
            if x >= y:
                if m[p + step] != 35:
                    p += step
                    x -= 1
                elif m[p + w] != 35:
                    p += w
                    y -= 1
                else:
                    break
            else:
                if m[p + w] != 35:
                    p += w
                    y -= 1
                elif m[p + step] != 35:
                    p += step
                    x -= 1
                else:
                    break

        if not x:
            if 35 not in m[p:t:w]:
                return distance
        elif not y:
            if step == 1:
                if m.find(b"#", p, t) < 0:
                    return distance
            elif m.find(b"#", t, p) < 0:
                return distance

    if 0 < dy <= 4096:
        ans = strips(m, sy, ty, sx, tx, c, 1, w)
        if ans is not None:
            return ans

    if 0 < dx <= 4096:
        if delta > 0:
            ans = strips(m, sx, tx, sy, ty, h, w, 1)
        else:
            ans = strips(m, tx, sx, ty, sy, h, w, 1)
        if ans is not None:
            return ans

    blocked = blocked_parity(m, w, h, c)
    if blocked is not None:
        return lattice_bfs(m, w, s, t, blocked)

    if n >= 1024 and distance >= 24 and min(c, h) >= 8:
        sample = min(n, 4096)
        offset = (n - sample) >> 1
        dens = m.count(b"#", offset, offset + sample) / sample
        area = h * c
        aspect = c / h if c >= h else h / c
        if area > 30000 and dens <= 0.52 and (dens > 0.36 or (aspect >= 4 and dens > 0.30)):
            # Centre sample is biased low on perfect/looped mazes
            # (0.41 vs true 0.44); resample the whole maze sparsely.
            s5 = m[::5]
            dens = s5.count(b"#") * w / (len(s5) * c)
        if area > 30000 and 0.43 < dens <= 0.50 and not (aspect >= 4 and dens > 0.46):
            # Looped mazes: checkerboard bitset; aborts cheaply on
            # corridor mazes, then BFS.
            ans = bitset_solve(m, w, h, c, s, t, distance)
            if ans is not None:
                return ans
        elif dens <= 0.43:
            # Diagonal search; small cap for extreme aspect ratios
            # (failure waste ~4.7 ms instead of ~8 ms, small detours
            # and fast no-path still caught).
            cap = 16 if aspect >= 4 and dens <= 0.36 else 64
            ans = diagonal_search(m, w, h, c, s, t, sy, sx, ty, tx, cap)
            if ans is not None:
                return ans
            if area > 30000 and (dens > 0.40 or (aspect >= 4 and (c >= h or dens <= 0.335))):
                ans = bitset_solve(m, w, h, c, s, t, distance)
                if ans is not None:
                    return ans

    return bfs(m, w, s, t)




def solve(data):
    out = []
    for chunk in data.split(b'\n\n'):
        if chunk.endswith(b'\n'):
            chunk = chunk[:-1]
        if not chunk:
            continue
        out.append(str(_solve_one(chunk)))
    return '\n'.join(out) + '\n'


def main():
    indir = os.environ.get('MAKEFUN_INPUT_DIR') or '/input'
    outdir = os.environ.get('MAKEFUN_OUTPUT_DIR') or '/output'
    try:
        names = os.listdir(indir)
    except OSError:
        names = []
    if names:
        name = names[0]
        with open(os.path.join(indir, name), 'rb') as fh:
            data = fh.read()
        if b'\r' in data:
            data = data.replace(b'\r', b'')
        res = solve(data)
        if name.endswith('.in'):
            name = name[:-3] + '.out'
        else:
            name = name + '.out'
        os.makedirs(outdir, exist_ok=True)
        with open(os.path.join(outdir, name), 'w') as fh:
            fh.write(res)
    else:
        sys.stdout.write(solve(sys.stdin.buffer.read()))


if __name__ == '__main__':
    main()
