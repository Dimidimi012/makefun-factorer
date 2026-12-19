import os
import sys
from math import gcd, isqrt

# sigma(X) for up to 128 values of X (2 <= X <= 2^62 - 1).
# Strategy: primorial-gcd strips prime factors <= 1000; the remainder is
# handled by staged deterministic Miller-Rabin, prime-power shortcuts,
# Pollard p-1 (optional stage), and Brent Pollard rho.  Hard composite
# remainders are factored two at a time with CRT-packed rho: one rho
# sequence modulo m1*m2 projects onto a rho sequence modulo each mi, and
# the per-step cost grows slower than running two sequences separately.

SMALL = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
    137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
    313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
    419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
    617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
    727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
    829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
    947, 953, 967, 971, 977, 983, 991, 997,
)
SMALL_SET = frozenset(SMALL)
PRIMORIAL = 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
SMALL_SET = frozenset(SMALL)
PRIMORIAL = 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

# Every remaining prime factor is at least 1009.
MIN_SQUARE = 1009 * 1009
MIN_CUBE = MIN_SQUARE * 1009
MIN_POW5 = MIN_CUBE * MIN_SQUARE
HARD_MIN = 1 << 44          # remainders above this are packed in pairs
MR64 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
KNOWN_PRIMES = set()
SIGMA_CACHE = {}

# Bench toggles (defaults are the shipped configuration).
USE_PACKED = True
USE_PMINUS = True
HART_K = 125                # Hart one-line iterations before rho
_PMINUS_RATIOS = (9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000, 94573400309291527409932631275322453817209797697577441291226526545277147983330519796967580055436646676287655030112648864406057658, 8361791103162854569762338023161826327511471641008377088369058235891268934313124115648901576393355593131496386060034546719257678735495803976153171457151289371664940436825879885, 832570792003150977699433433824392352018612568302633293232508582343933595408417009138851186534887247574836957373529359764606027872724322389360572928916189389416200437382184690721559613216754285129957385093026300690425471318387922401275853135947887959282829538222)


def _is_prime(n):
    # Internal predicate: n >= MIN_SQUARE, no prime factor <= 1000.
    # Deterministic for n < 2^64 (Sinclair bases); staged smaller sets
    # below their proven bounds.
    if n < 9080191:
        bases = (31, 73)
    elif n < 4759123141:
        bases = (2, 7, 61)
    elif n < 2152302898747:
        bases = (2, 3, 5, 7, 11)
    else:
        bases = MR64
    nm1 = n - 1
    d = nm1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == nm1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == nm1:
                break
        else:
            return False
    return True


def _pminus1(n):
    a = 2
    for exponent in _PMINUS_RATIOS:
        a = pow(a, exponent, n)
        g = gcd(a - 1, n)
        if g == n:
            return 0
        if g > 1:
            return g
    return 0


def _hart(n, kmax):
    # Hart one-line factoring: for k = 1..kmax, if ceil(sqrt(k n))^2 - k n
    # is a perfect square s^2, gcd(m - s, n) may be a factor.
    for k in range(1, kmax + 1):
        kn = k * n
        m = isqrt(kn)
        if m * m < kn:
            m += 1
        s2 = m * m - kn
        s = isqrt(s2)
        if s * s == s2:
            g = gcd(m - s, n)
            if 1 < g < n:
                return g
    return 0


def _rho_once(n, c, y=None):
    # Brent rho, batch gcd every 128 steps, q reduced every 8 diffs.
    # Returns a divisor of n (possibly n itself on failure).
    if y is None:
        y = c + 1
    r = 1
    g = 1
    lim = 1
    ys = y
    x = y
    while g == 1 and r <= 262144:
        x = y
        i = r
        while i >= 8:
            y = (y * y + c) % n; y = (y * y + c) % n
            y = (y * y + c) % n; y = (y * y + c) % n
            y = (y * y + c) % n; y = (y * y + c) % n
            y = (y * y + c) % n; y = (y * y + c) % n
            i -= 8
        while i:
            y = (y * y + c) % n
            i -= 1
        k = 0
        while k < r and g == 1:
            ys = y
            q = 1
            lim = 128 if r - k >= 128 else r - k
            i = lim
            while i >= 8:
                y = (y * y + c) % n; a = x - y
                y = (y * y + c) % n; b = x - y
                y = (y * y + c) % n; d = x - y
                y = (y * y + c) % n; e = x - y
                y = (y * y + c) % n; f = x - y
                y = (y * y + c) % n; h = x - y
                y = (y * y + c) % n; j = x - y
                y = (y * y + c) % n
                q = q * a * b * d * e * f * h * j * (x - y) % n
                i -= 8
            while i:
                y = (y * y + c) % n
                q = q * (x - y) % n
                i -= 1
            g = gcd(q, n)
            k += lim
        r <<= 1
    if g == n:
        for _ in range(lim):
            ys = (ys * ys + c) % n
            g = gcd(x - ys, n)
            if g > 1:
                break
    return g


def _pollard(n):
    if HART_K:
        d = _hart(n, HART_K)
        if d:
            return d
    for c in range(1, 33):
        d = _rho_once(n, c)
        if 1 < d < n:
            return d
    # Deterministic termination fallback; not an intended timed path.
    limit = isqrt(n)
    d = 1009
    while d <= limit:
        if n % d == 0:
            return d
        d += 2
    raise ArithmeticError('Composite factor not found')


def _packed_rho_pair(m1, m2):
    # One Brent rho sequence modulo m1*m2 (m1, m2 coprime composites).
    # Returns (d1, d2, y): di is a nontrivial divisor of mi or 0 if that
    # side has not collided yet; y is the current sequence value modulo
    # m1*m2, so an unsolved side can continue its own rho sequence from
    # y % mi instead of restarting.  None if nothing collided.
    n = m1 * m2
    c = 1
    y = 2
    r = 1
    g = 1
    lim = 1
    ys = y
    x = y
    while g == 1 and r <= 262144:
        x = y
        i = r
        while i >= 8:
            y = (y * y + c) % n; y = (y * y + c) % n
            y = (y * y + c) % n; y = (y * y + c) % n
            y = (y * y + c) % n; y = (y * y + c) % n
            y = (y * y + c) % n; y = (y * y + c) % n
            i -= 8
        while i:
            y = (y * y + c) % n
            i -= 1
        k = 0
        while k < r and g == 1:
            ys = y
            q = 1
            lim = 128 if r - k >= 128 else r - k
            i = lim
            while i >= 8:
                y = (y * y + c) % n; a = x - y
                y = (y * y + c) % n; b = x - y
                y = (y * y + c) % n; d = x - y
                y = (y * y + c) % n; e = x - y
                y = (y * y + c) % n; f = x - y
                y = (y * y + c) % n; h = x - y
                y = (y * y + c) % n; j = x - y
                y = (y * y + c) % n
                q = q * a * b * d * e * f * h * j * (x - y) % n
                i -= 8
            while i:
                y = (y * y + c) % n
                q = q * (x - y) % n
                i -= 1
            g = gcd(q, n)
            k += lim
        r <<= 1
    if g == 1:
        return None
    d1 = gcd(g, m1)
    d2 = gcd(g, m2)
    if 1 < d1 < m1 and 1 < d2 < m2:
        return d1, d2, y
    # Only one side (or a whole side) showed up in this batch: walk the
    # batch step by step to isolate each side's collision.
    yy = ys
    for _ in range(lim):
        yy = (yy * yy + c) % n
        gg = gcd(x - yy, n)
        if gg > 1:
            if not 1 < d1 < m1:
                d1 = gcd(gg, m1)
            if not 1 < d2 < m2:
                d2 = gcd(gg, m2)
            if 1 < d1 < m1 and 1 < d2 < m2:
                return d1, d2, yy
    if 1 < d1 < m1 or 1 < d2 < m2:
        return (d1 if 1 < d1 < m1 else 0), (d2 if 1 < d2 < m2 else 0), y
    return None


def _factor_list(n, out):
    # Prime factors (with multiplicity) of n, which has no factor <= 1000.
    if n == 1:
        return
    if n < MIN_SQUARE or n in KNOWN_PRIMES:
        out.append(n)
        return
    r = isqrt(n)
    if r * r == n:
        tmp = []
        _factor_list(r, tmp)
        out.extend(tmp)
        out.extend(tmp)
        return
    if _is_prime(n):
        KNOWN_PRIMES.add(n)
        out.append(n)
        return
    if n >= MIN_CUBE:
        r = int(n ** (1.0 / 3.0) + 0.5)
        if r * r * r == n:
            tmp = []
            _factor_list(r, tmp)
            out.extend(tmp * 3)
            return
    d = _pollard(n)
    if n < MIN_CUBE:
        out.append(d)
        out.append(n // d)
        return
    _factor_list(d, out)
    _factor_list(n // d, out)


def _sigma_from_factors(factors):
    factors.sort()
    result = 1
    i = 0
    total = len(factors)
    while i < total:
        p = factors[i]
        term = 1
        power = 1
        while i < total and factors[i] == p:
            power *= p
            term += power
            i += 1
        result *= term
    return result


def _sigma_list_fallback(n):
    factors = []
    _factor_list(n, factors)
    return _sigma_from_factors(factors)


def _prime_or_small(n):
    # n has no prime factor <= 1000.
    return n < MIN_SQUARE or n in KNOWN_PRIMES or _is_prime(n)


def _sigma_split(n, d):
    e = n // d
    if gcd(d, e) == 1:
        return _sigma_rest(d) * _sigma_rest(e)
    return _sigma_list_fallback(n)


def _sigma_rest(n):
    # sigma(n); n > 1 and n has no prime factor <= 1000.
    cached = SIGMA_CACHE.get(n)
    if cached is not None:
        return cached
    result = _sigma_rest_uncached(n)
    SIGMA_CACHE[n] = result
    return result


def _sigma_rest_uncached(n):
    if n < MIN_SQUARE or n in KNOWN_PRIMES:
        return n + 1
    r = isqrt(n)
    if r * r == n:
        if _prime_or_small(r):
            KNOWN_PRIMES.add(r)
            return 1 + r + n
        return _sigma_list_fallback(n)
    if _is_prime(n):
        KNOWN_PRIMES.add(n)
        return n + 1
    if n >= MIN_CUBE:
        r = int(n ** (1.0 / 3.0) + 0.5)
        if r * r * r == n:
            if _prime_or_small(r):
                KNOWN_PRIMES.add(r)
                return 1 + r + r * r + n
            return _sigma_list_fallback(n)
        if n >= MIN_POW5:
            r = int(n ** 0.2 + 0.5)
            if r ** 5 == n and _prime_or_small(r):
                KNOWN_PRIMES.add(r)
                return 1 + r + r * r + r ** 3 + r ** 4 + n
    if n < MIN_CUBE:
        # Composite with exactly two prime factors (square handled above).
        d = _pollard(n)
        return (d + 1) * (n // d + 1)
    d = _pminus1(n) if USE_PMINUS else 0
    if not d:
        d = _pollard(n)
    return _sigma_split(n, d)


def _strip_small(n):
    # Returns (sigma of the <=1000 part, remaining cofactor).
    g = gcd(n, PRIMORIAL)
    if g == 1:
        return 1, n
    sigma = 1
    i = 0
    # g is the squarefree product of the small primes dividing n.
    while g > 1:
        if g in SMALL_SET:
            p = g
        else:
            p = SMALL[i]
            while g % p:
                i += 1
                p = SMALL[i]
            i += 1
        g //= p
        n //= p
        term = 1 + p
        power = p
        while n % p == 0:
            n //= p
            power *= p
            term += power
        sigma *= term
    return sigma, n


def _is_hard_composite(m):
    # m > HARD_MIN, no factor <= 1000.  True if m is composite and not a
    # prime power shortcut case, i.e. it needs rho.
    r = isqrt(m)
    if r * r == m:
        return False
    if _is_prime(m):
        KNOWN_PRIMES.add(m)
        return False
    return True


def solve_all(nums):
    results = [0] * len(nums)
    cache = {}
    hard = []       # (index, small_sigma, remainder)
    for idx, n in enumerate(nums):
        hit = cache.get(n)
        if hit is not None:
            results[idx] = hit
            continue
        small_sigma, m = _strip_small(n)
        if m == 1:
            value = small_sigma
        elif USE_PACKED and m > HARD_MIN and _is_hard_composite(m):
            hard.append((idx, small_sigma, m))
            continue
        else:
            value = small_sigma * _sigma_rest(m)
        cache[n] = value
        results[idx] = value

    # Shared-factor pass over hard remainders (cheap: at most ~16 of
    # them): a common prime factor between two inputs factors both.
    factors = {}
    for a in range(len(hard)):
        for b in range(a + 1, len(hard)):
            g = gcd(hard[a][2], hard[b][2])
            if 1 < g < hard[a][2]:
                factors.setdefault(a, g)
            if 1 < g < hard[b][2]:
                factors.setdefault(b, g)
    remaining = []
    for pos, (idx, sig, m) in enumerate(hard):
        d = factors.get(pos, 0)
        if not d and HART_K:
            d = _hart(m, HART_K)
        if not d and USE_PMINUS:
            d = _pminus1(m)
        if d:
            value = sig * _sigma_split(m, d)
            results[idx] = value
            cache[nums[idx]] = value
        else:
            remaining.append((idx, sig, m))

    # Pair hard remainders of similar size (largest with second largest).
    i = 0
    while i < len(remaining):
        if i + 1 < len(remaining):
            idx1, sig1, m1 = remaining[i]
            idx2, sig2, m2 = remaining[i + 1]
            if m1 != m2 and gcd(m1, m2) == 1:
                pair = _packed_rho_pair(m1, m2)
                if pair is not None:
                    d1, d2, y = pair
                    if not d1:
                        d1 = _rho_once(m1, 1, y % m1)
                        if not 1 < d1 < m1:
                            d1 = _pollard(m1)
                    if not d2:
                        d2 = _rho_once(m2, 1, y % m2)
                        if not 1 < d2 < m2:
                            d2 = _pollard(m2)
                    v1 = sig1 * _sigma_split(m1, d1)
                    v2 = sig2 * _sigma_split(m2, d2)
                    results[idx1] = v1
                    results[idx2] = v2
                    cache[nums[idx1]] = v1
                    cache[nums[idx2]] = v2
                    i += 2
                    continue
        idx, sig, m = remaining[i]
        value = sig * _sigma_rest(m)
        results[idx] = value
        cache[nums[idx]] = value
        i += 1
    return results


def solve_one(n):
    return solve_all([n])[0]


def main():
    try:
        names = [name for name in os.listdir('/input')
                 if name.endswith('.in')]
    except OSError:
        names = []
    if names:
        name = names[0]
        with open('/input/' + name, 'rb') as f:
            data = f.read().split()
    else:
        data = sys.stdin.buffer.read().split()
    if not data:
        return
    count = int(data[0])
    nums = [int(token) for token in data[1:count + 1]]
    text = '\n'.join(map(str, solve_all(nums))) + '\n'
    if names:
        os.makedirs('/output', exist_ok=True)
        with open('/output/' + name[:-3] + '.out', 'w',
                  encoding='ascii') as f:
            f.write(text)
    else:
        sys.stdout.write(text)


if __name__ == '__main__':
    main()
