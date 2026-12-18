import os
import sys
from math import gcd, isqrt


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

# Every remaining prime factor is at least 1009.
MIN_SQUARE = 1009 * 1009
MIN_CUBE = 1009 * 1009 * 1009

MR64 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
KNOWN_PRIMES = set()
_PMINUS_RATIOS = (9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000, 94573400309291527409932631275322453817209797697577441291226526545277147983330519796967580055436646676287655030112648864406057658, 8361791103162854569762338023161826327511471641008377088369058235891268934313124115648901576393355593131496386060034546719257678735495803976153171457151289371664940436825879885, 832570792003150977699433433824392352018612568302633293232508582343933595408417009138851186534887247574836957373529359764606027872724322389360572928916189389416200437382184690721559613216754285129957385093026300690425471318387922401275853135947887959282829538222)


def _is_prime(n):
    # Internal predicate: n >= MIN_SQUARE, no prime factor <= 1000.
    # All selected bases are strictly smaller than n.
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


def _primes(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            start = p * p
            sieve[start::p] = b'\x00' * ((limit - start) // p + 1)
    return tuple(p for p in range(2, limit + 1) if sieve[p])


def _pminus_ratios():
    global _PMINUS_RATIOS
    ratios = _PMINUS_RATIOS
    if ratios is None:
        # Incremental lcm exponents for bounds 300, 600, 1000, 1600.
        # Assign prime powers directly; no tuple list or sorting.
        ratios = [1, 1, 1, 1]
        for p in _primes(1600):
            q = p
            while q <= 1600:
                if q <= 300:
                    i = 0
                elif q <= 600:
                    i = 1
                elif q <= 1000:
                    i = 2
                else:
                    i = 3
                ratios[i] *= p
                q *= p
        ratios = tuple(ratios)
        _PMINUS_RATIOS = ratios
    return ratios


def _pminus1(n):
    a = 2
    for exponent in _pminus_ratios():
        a = pow(a, exponent, n)
        g = gcd(a - 1, n)
        if g == n:
            return 0
        if g > 1:
            return g
    return 0


def _rho_once(n, c):
    y = c + 1
    r = 1
    g = 1

    # Bound each polynomial without adding a counter to the inner loop.
    while g == 1 and r <= 65536:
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
            lim = min(128, r - k)
            i = lim

            while i >= 8:
                y = (y * y + c) % n
                a = x - y
                y = (y * y + c) % n
                q = q * a * (x - y) % n

                y = (y * y + c) % n
                a = x - y
                y = (y * y + c) % n
                q = q * a * (x - y) % n

                y = (y * y + c) % n
                a = x - y
                y = (y * y + c) % n
                q = q * a * (x - y) % n

                y = (y * y + c) % n
                a = x - y
                y = (y * y + c) % n
                q = q * a * (x - y) % n
                i -= 8

            while i >= 2:
                y = (y * y + c) % n
                a = x - y
                y = (y * y + c) % n
                q = q * a * (x - y) % n
                i -= 2
            if i:
                y = (y * y + c) % n
                q = q * (x - y) % n

            g = gcd(q, n)
            k += lim
        r <<= 1

    if g == 1:
        return n
    if g == n:
        # Any useful divisor hidden by the batch is in this block.
        for _ in range(lim):
            ys = (ys * ys + c) % n
            g = gcd(x - ys, n)
            if g > 1:
                break
    return g


def _pollard(n):
    for c in range(1, 33):
        d = _rho_once(n, c)
        if 1 < d < n:
            return d

    # Deterministic termination fallback; not an intended timed path.
    # All prime factors <= 1000 have already been removed.
    limit = isqrt(n)
    d = 1009
    while d <= limit:
        if n % d == 0:
            return d
        d += 2
    raise ArithmeticError('Composite factor not found')


def _factor(n, out, try_pminus=False):
    if n == 1:
        return
    if n < MIN_SQUARE or n in KNOWN_PRIMES:
        out.append(n)
        return

    r = isqrt(n)
    if r * r == n:
        tmp = []
        _factor(r, tmp)
        out.extend(tmp)
        out.extend(tmp)
        return

    if _is_prime(n):
        KNOWN_PRIMES.add(n)
        out.append(n)
        return

    if n >= MIN_CUBE:
        # Floating point only proposes a candidate; integers verify it.
        r = int(n ** (1.0 / 3.0) + 0.5)
        if r * r * r == n:
            tmp = []
            _factor(r, tmp)
            out.extend(tmp * 3)
            return

    d = _pminus1(n) if try_pminus and n > 3000000000000 else 0
    if not d:
        d = _pollard(n)

    if n < MIN_CUBE:
        # A composite in this range has exactly two prime factors.
        out.append(d)
        out.append(n // d)
        return

    _factor(d, out)
    _factor(n // d, out)


def solve_one(n):
    out = []
    g = gcd(n, PRIMORIAL)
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
        out.append(p)
        n //= p
        while n % p == 0:
            out.append(p)
            n //= p

    if n > 1:
        _factor(n, out, True)
    out.sort()
    return ' '.join(map(str, out))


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
    cache = {}
    lines = []
    for token in data[1:count + 1]:
        n = int(token)
        line = cache.get(n)
        if line is None:
            line = solve_one(n)
            cache[n] = line
        lines.append(line)
    text = '\n'.join(lines) + '\n'

    if names:
        os.makedirs('/output', exist_ok=True)
        path = '/output/' + name[:-3] + '.out'
        with open(path, 'w', encoding='ascii') as f:
            f.write(text)
    else:
        sys.stdout.write(text)


if __name__ == '__main__':
    main()
