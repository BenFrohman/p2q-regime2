#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""R2 probe: primes 5 <= p <= 500 and 5 <= r <= 20000, r != p, for r^2 | L(p),
with L(p) = p^3 - p^2 - 12.

Reproduces the reference hit list (41, 7), (139, 7), (433, 7) with
L/r^2 = 1372, 54414, 1652964. Also records, for each prime p in the range,
the complete prime-power factorization of L(p), used by the Lean checker.
"""
from __future__ import annotations

import math
import sys
import time


def L(p: int) -> int:
    return p * p * p - p * p - 12


def sieve_primes(n: int) -> list[int]:
    if n < 2:
        return []
    a = bytearray(b"\x01") * (n + 1)
    a[0] = a[1] = 0
    for i in range(2, int(n**0.5) + 1):
        if a[i]:
            step = i
            start = i * i
            a[start : n + 1 : step] = b"\x00" * (((n - start) // step) + 1)
    return [i for i in range(2, n + 1) if a[i]]


def factor(n: int, primes: list[int]) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    m = n
    for p in primes:
        if p * p > m:
            break
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        if e:
            out.append((p, e))
    if m > 1:
        out.append((m, 1))
    return out


def product_of(facs: list[tuple[int, int]]) -> int:
    acc = 1
    for p, e in facs:
        acc *= p**e
    return acc


def main() -> int:
    t0 = time.time()
    p_max = 500
    r_max = 20000
    primes_r = sieve_primes(r_max)
    primes_p = [p for p in primes_r if 5 <= p <= p_max]
    # primes up to sqrt(L(500)) suffice to factor every L(p) for p <= 500,
    # but we use the 20000-sieve (already larger than 500**(3/2) ~ 11180).
    hits: list[tuple[int, int, int, int]] = []
    facts: list[tuple[int, int, list[tuple[int, int]]]] = []
    strip_hits: list[tuple[int, int]] = []

    for p in primes_p:
        Lp = L(p)
        facs = factor(Lp, primes_r)
        assert product_of(facs) == Lp, (p, facs, Lp)
        facts.append((p, Lp, facs))
        for r in primes_r:
            if r == p:
                continue
            if r < 5:
                continue
            if Lp % (r * r) == 0:
                hits.append((p, r, Lp, Lp // (r * r)))
                if p < r and r * r < p**3:
                    strip_hits.append((p, r))

    # Bound sufficiency: any r with r^2 | L(p) and L(p) > 0 has r^2 <= L(p) < p^3,
    # so r <= floor(sqrt(p^3 - 1)) <= floor(sqrt(500^3 - 1)) < 20000.
    bound = math.isqrt(p_max**3 - 1)
    elapsed = time.time() - t0

    print("R2 strip probe")
    print("==============")
    print(f"range: primes 5 <= p <= {p_max}, 5 <= r <= {r_max}, r != p")
    print("test: r^2 divides L(p) = p^3 - p^2 - 12")
    print(f"primes p in range: {len(primes_p)}")
    print(f"primes r in range: {len([r for r in primes_r if r >= 5])}")
    print(f"floor(sqrt({p_max}^3 - 1)) = {bound} < {r_max} (search bound is sufficient)")
    print(f"elapsed_s: {elapsed:.6f}")
    print()
    print("hits (p, r, L(p), L(p)/r^2):")
    if not hits:
        print("  (none)")
    for p, r, Lp, quot in hits:
        print(f"  p={p}  r={r}  L(p)={Lp}  L(p)/r^2={quot}  r<p={r < p}  r^2<p^3={r * r < p**3}")
    print()
    print(f"hit count: {len(hits)}")
    expected = {(41, 7, 67228, 1372), (139, 7, 2666286, 54414), (433, 7, 80995236, 1652964)}
    got = {(p, r, Lp, q) for p, r, Lp, q in hits}
    print(f"matches reference (41,7,67228,1372), (139,7,2666286,54414), (433,7,80995236,1652964): {got == expected}")
    print(f"strip hits with p < r and r^2 < p^3: {strip_hits if strip_hits else '(none)'}")
    print()
    print("factorizations of L(p) for primes 5 <= p <= 500:")
    for p, Lp, facs in facts:
        fac_s = " * ".join(f"{pr}^{e}" if e != 1 else str(pr) for pr, e in facs)
        sq = [pr for pr, e in facs if e >= 2]
        print(f"  L({p}) = {Lp} = {fac_s}   square-dividing primes: {sq if sq else '(none)'}")
    print()
    print("CONCLUSION")
    print("  The only hits are (41, 7), (139, 7), (433, 7), all with r < p.")
    print("  The strip p < r < p^{3/2} has no prime r with r^2 | L(p), for primes 5 <= p <= 500.")
    print("  This is a finite-range result. It does not cover every prime p.")
    return 0 if got == expected and not strip_hits else 1


if __name__ == "__main__":
    sys.exit(main())
