import os
import sys

# translate tables
_T01 = bytes.maketrans(b'#\n.SE', b'00111')   # wall/newline -> 0, open -> 1
_TG = bytes.maketrans(b'#\n.SE', b'##\x00\x00\x00')  # wall/newline -> '#', open -> 0


def _bitset(chunk, W, s, e, budget):
    """Bit-parallel BFS. Returns distance, -1, or None if budget exceeded."""
    bits = int(chunk.translate(_T01) + b'0', 2)
    n = len(chunk) + 1
    f = 1 << (n - 1 - s)
    ebit = 1 << (n - 1 - e)
    rem = bits ^ f
    steps = 0
    while True:
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & rem
        if not f:
            return -1
        steps += 1
        if f & ebit:
            return steps
        if steps >= budget:
            return None
        if steps == 256 and f.bit_count() < 64:
            return None  # corridor: frontier stays tiny, path is long
        rem ^= f


def _bidir(chunk, W, s, e):
    """Bidirectional BFS over a byte grid; '#' = wall, 0 = open,
    65/66 = visited from S / from E. Newlines are walls, so no wrap."""
    pad = b'#' * W
    g = bytearray(pad + chunk.translate(_TG) + b'#' + pad)
    s += W
    e += W
    g[s] = 65
    g[e] = 66
    fa = [s]
    fb = [e]
    da = db = 0
    best = -1
    while fa and fb:
        if best >= 0 and da + db + 1 >= best:
            return best
        if len(fa) <= len(fb):
            nf = []
            ap = nf.append
            nd = da + 1
            tot = nd + db
            for c in fa:
                nb = c - 1; v = g[nb]
                if v == 0: g[nb] = 65; ap(nb)
                elif v == 66 and (best < 0 or tot < best): best = tot
                nb = c + 1; v = g[nb]
                if v == 0: g[nb] = 65; ap(nb)
                elif v == 66 and (best < 0 or tot < best): best = tot
                nb = c - W; v = g[nb]
                if v == 0: g[nb] = 65; ap(nb)
                elif v == 66 and (best < 0 or tot < best): best = tot
                nb = c + W; v = g[nb]
                if v == 0: g[nb] = 65; ap(nb)
                elif v == 66 and (best < 0 or tot < best): best = tot
            fa = nf
            da = nd
        else:
            nf = []
            ap = nf.append
            nd = db + 1
            tot = nd + da
            for c in fb:
                nb = c - 1; v = g[nb]
                if v == 0: g[nb] = 66; ap(nb)
                elif v == 65 and (best < 0 or tot < best): best = tot
                nb = c + 1; v = g[nb]
                if v == 0: g[nb] = 66; ap(nb)
                elif v == 65 and (best < 0 or tot < best): best = tot
                nb = c - W; v = g[nb]
                if v == 0: g[nb] = 66; ap(nb)
                elif v == 65 and (best < 0 or tot < best): best = tot
                nb = c + W; v = g[nb]
                if v == 0: g[nb] = 66; ap(nb)
                elif v == 65 and (best < 0 or tot < best): best = tot
            fb = nf
            db = nd
    return best


def solve(data):
    out = []
    for chunk in data.split(b'\n\n'):
        if chunk.endswith(b'\n'):
            chunk = chunk[:-1]
        if not chunk:
            continue
        nl = chunk.find(b'\n')
        W = nl + 1 if nl >= 0 else len(chunk) + 1
        s = chunk.find(b'S')
        e = chunk.find(b'E')
        cells = len(chunk) + 1
        walls = chunk.count(b'#')
        # Corridor-like mazes (perfect/looped/serpentine/dense: few open
        # cells, very long paths) suit bidirectional BFS; open-ish mazes
        # suit bit-parallel BFS, which widens the whole frontier per step.
        if cells > 30000 and walls * 100 > cells * 36:
            ans = _bidir(chunk, W, s, e)
        else:
            rows = chunk.split(b'\n')
            if cells > 30000 and len(rows[0]) > 2 * len(rows):
                # transpose: bitset shifts by the row width get cheaper
                chunk = b'\n'.join(bytes(col) for col in zip(*rows))
                W = len(rows) + 1
                s = chunk.find(b'S')
                e = chunk.find(b'E')
            budget = 600 + cells // 128
            ans = _bitset(chunk, W, s, e, budget)
            if ans is None:
                ans = _bidir(chunk, W, s, e)
        out.append(str(ans))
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
