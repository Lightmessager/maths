"""Independent finite checks of the preprint. Only the Python standard library is used."""
from math import isqrt
from sys import argv

LIMIT = int(argv[1]) if len(argv) > 1 else 1_000_000
if LIMIT < 1:
    raise ValueError("Supply a positive upper limit.")
if not __debug__:
    raise RuntimeError("Run without -O so assertions are enabled.")


def distance(m):
    triangle = m * (m + 1) // 2
    k = isqrt(triangle)
    return min(triangle - k * k, (k + 1) ** 2 - triangle)


def seeds(r):
    if not r:
        return []
    return [(x, y) for y in range(1, isqrt(9*r)+1)
            for x in range(1, isqrt(20*r-1)+1)
            if -2*r <= x*x - 2*y*y < 2*r and (3*x <= 4*y or 3*y <= 2*x)]


def orbit_indices(r):
    values = set()
    for x, y in seeds(r):
        while y <= LIMIT:
            assert y < 2*r or y not in values
            values.add(y)
            x, y = 3*x + 4*y, 2*x + 3*y
    return values


below = [set() for _ in range(17)]
residues = set()
last_a = last_b = 0
for n in range(1, LIMIT + 1):
    t = isqrt(2*n*n)
    m = 2*n + t
    d = 2*n*n - t*t
    assert isqrt(m*(m+1)//2) == n + t
    D = distance(m)
    assert 2*D == m + min(d, 2*t + 2 - d)
    e = D - m//2
    assert e > 0
    residues.add(e % 16)
    if e <= 16:
        below[e].add(n)
    norms = (-2*e, 1-2*e, 2*e-2, 2*e-1)
    assert -d in norms or (t+1)**2 - 2*n*n in norms
    # Independently merge the two sequences to test all indices m = 1,...,LIMIT.
    if isqrt(2*(last_a+1)**2) == n:
        last_a += 1
        assert distance(n) <= n//2
    else:
        last_b += 1
        assert 2*last_b + isqrt(2*last_b**2) == n and distance(n) > n//2

assert seeds(1) == [(1, 1), (3, 2), (4, 3)]
upto = set()
for r, new in enumerate(below):
    upto |= new
    assert orbit_indices(r) == upto
assert {6, 11}.isdisjoint(residues)
if LIMIT >= 1_000_000:
    assert residues == set(range(16)) - {6, 11}
print(f"Independent checks passed through {LIMIT:,}.")
print(f"Indices with excess 1: {len(below[1])}")
print(f"Indices with excess at most 16: {len(upto)}")
print("Observed residues modulo 16", sorted(residues))
