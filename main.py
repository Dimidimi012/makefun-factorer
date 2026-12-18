import os
import sys
from math import gcd, isqrt, prod

# Deterministic Miller-Rabin bases for n < 2**64
BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def _primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * len(sieve[i * i::i])
    return tuple(i for i in range(limit + 1) if sieve[i])


SMALL = _primes(1000)
SMALL_SET = frozenset(SMALL)
PRIMORIAL = prod(SMALL)


def is_prime(n):
    # Callers pass n with no prime factor <= 1000, or n <= 1000 itself.
    if n < 1000:
        return n in SMALL_SET
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in BASES:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


# Pollard p-1, staged: stage bounds B, exponent lcm(1..B) built up by
# multiplying by the ratio between successive stage exponents.  The ratio
# for (prev_B, B] is the product of p over prime powers p**k in that range.
_PMINUS_STAGES = (300, 600, 1000, 1600)
_pminus_ratios = None


def _ratios():
    global _pminus_ratios
    if _pminus_ratios is None:
        top = _PMINUS_STAGES[-1]
        powers = []
        for p in _primes(top):
            q = p
            while q <= top:
                powers.append((q, p))
                if q > top // p:
                    break
                q *= p
        powers.sort()
        ratios = []
        i = 0
        for bound in _PMINUS_STAGES:
            ratio = 1
            while i < len(powers) and powers[i][0] <= bound:
                ratio *= powers[i][1]
                i += 1
            ratios.append(ratio)
        _pminus_ratios = ratios
    return _pminus_ratios


def pminus1(n):
    a = 2
    for ratio in _ratios():
        a = pow(a, ratio, n)
        g = gcd(a - 1, n)
        if g == n:
            return None
        if g > 1:
            return g
    return None


def _pollard_generic(n, c):
    y = c + 1
    r = 1
    g = 1
    while g == 1:
        x = y
        for _ in range(r):
            y = (y * y + c) % n
        k = 0
        while k < r and g == 1:
            ys = y
            q = 1
            lim = 128 if r - k >= 128 else r - k
            for _ in range(lim):
                y = (y * y + c) % n
                q = q * (x - y) % n
            g = gcd(q, n)
            k += lim
        r <<= 1
    if g == n:
        g = 1
        while g == 1:
            ys = (ys * ys + c) % n
            g = gcd(x - ys, n)
    return g


def pollard(n):
    # Brent's rho, polynomial x^2 + 1, unrolled inner loops
    y = 2
    r = 1
    g = 1
    while g == 1:
        x = y
        i = r
        while i >= 8:
            y = (y * y + 1) % n; y = (y * y + 1) % n
            y = (y * y + 1) % n; y = (y * y + 1) % n
            y = (y * y + 1) % n; y = (y * y + 1) % n
            y = (y * y + 1) % n; y = (y * y + 1) % n
            i -= 8
        while i:
            y = (y * y + 1) % n
            i -= 1
        k = 0
        while k < r and g == 1:
            ys = y
            q = 1
            lim = 128 if r - k >= 128 else r - k
            i = lim
            while i >= 8:
                y = (y * y + 1) % n; q = q * (x - y) % n
                y = (y * y + 1) % n; q = q * (x - y) % n
                y = (y * y + 1) % n; q = q * (x - y) % n
                y = (y * y + 1) % n; q = q * (x - y) % n
                y = (y * y + 1) % n; q = q * (x - y) % n
                y = (y * y + 1) % n; q = q * (x - y) % n
                y = (y * y + 1) % n; q = q * (x - y) % n
                y = (y * y + 1) % n; q = q * (x - y) % n
                i -= 8
            while i:
                y = (y * y + 1) % n
                q = q * (x - y) % n
                i -= 1
            g = gcd(q, n)
            k += lim
        r <<= 1
    if g == n:
        g = 1
        while g == 1:
            ys = (ys * ys + 1) % n
            g = gcd(x - ys, n)
    if g == n:  # rare: retry with other polynomials
        c = 2
        while g == n:
            g = _pollard_generic(n, c)
            c += 1
    return g


def factor(n, out):
    if n == 1:
        return
    if is_prime(n):
        out.append(n)
        return
    r = isqrt(n)
    if r * r == n:
        tmp = []
        factor(r, tmp)
        out.extend(tmp)
        out.extend(tmp)
        return
    d = pollard(n)
    factor(d, out)
    factor(n // d, out)


def solve_one(n):
    if n < 2:
        return "" if n == 1 else str(n)
    out = []
    if gcd(n, PRIMORIAL) > 1:
        for p in SMALL:
            if p * p > n:
                break
            while n % p == 0:
                out.append(p)
                n //= p
            if n == 1:
                break
    if n > 1:
        if is_prime(n):
            out.append(n)
        else:
            d = pminus1(n) if n > 3000000000000 else None
            if d is None:
                factor(n, out)
            else:
                factor(d, out)
                factor(n // d, out)
    out.sort()
    return " ".join(map(str, out))


def main():
    # The grader puts one /input/<id>.in file in place and reads
    # /output/<id>.out; stdin/stdout are only a local fallback.
    try:
        names = [name for name in os.listdir("/input") if name.endswith(".in")]
    except OSError:
        names = []
    if names:
        with open("/input/" + names[0], "rb") as f:
            data = f.read().split()
    else:
        data = sys.stdin.buffer.read().split()
    if not data:
        return
    nums = list(map(int, data))
    count = nums[0]
    vals = nums[1:1 + count] if len(nums) > count else nums
    text = "\n".join(solve_one(v) for v in vals) + "\n"
    if names:
        os.makedirs("/output", exist_ok=True)
        with open("/output/" + names[0][:-3] + ".out", "w") as f:
            f.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
