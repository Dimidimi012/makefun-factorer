import os, sys
from math import gcd, isqrt, prod

def primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = b"\x00" * ((limit - p*p) // p + 1)
    return [p for p in range(limit + 1) if sieve[p]]

SMALL = primes(1000)
PRIMORIAL = prod(SMALL)
# lcm(1..1000) exponent for one Pollard p-1 pass
PM1 = 1
for p in SMALL:
    q = p
    while q * p <= 1000:
        q *= p
    PM1 *= q

def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    if n < 2152302898747:
        bases = (2, 3, 5, 7, 11)
    elif n < 3474749660383:
        bases = (2, 3, 5, 7, 11, 13, 17)
    else:
        bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    for a in bases:
        x = pow(a % n, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def rho(n):
    if n % 2 == 0:
        return 2
    for c in range(1, 64):
        y, r, g = c + 1, 1, 1
        while g == 1 and r <= 1 << 18:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys, q = y, 1
                for _ in range(min(128, r - k)):
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                g = gcd(q, n)
                k += 128
            r <<= 1
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
        if 1 < g < n:
            return g
    raise ArithmeticError(n)

def split(n):
    g = gcd(pow(2, PM1, n) - 1, n)
    return g if 1 < g < n else rho(n)

def factor(n, out):
    if n == 1:
        return
    r = isqrt(n)
    if r * r == n:
        factor(r, out); factor(r, out); return
    if is_prime(n):
        out[n] = out.get(n, 0) + 1; return
    d = split(n)
    factor(d, out); factor(n // d, out)

def sigma(n):
    out = {}
    g = gcd(n, PRIMORIAL)
    for p in SMALL:
        if g == 1:
            break
        if g % p == 0:
            g //= p
            e = 0
            while n % p == 0:
                n //= p; e += 1
            out[p] = e
    factor(n, out)
    total = 1
    for p, e in out.items():
        total *= (pow(p, e + 1) - 1) // (p - 1)
    return total

def main():
    try:
        names = [x for x in os.listdir("/input") if x.endswith(".in")]
    except OSError:
        names = []
    if names:
        data = open("/input/" + names[0], "rb").read().split()
    else:
        data = sys.stdin.buffer.read().split()
    if not data:
        return
    cache, lines = {}, []
    for token in data[1:int(data[0]) + 1]:
        n = int(token)
        if n not in cache:
            cache[n] = str(sigma(n))
        lines.append(cache[n])
    text = "\n".join(lines) + "\n"
    if names:
        os.makedirs("/output", exist_ok=True)
        open("/output/" + names[0][:-3] + ".out", "w").write(text)
    else:
        sys.stdout.write(text)

if __name__ == "__main__":
    main()
