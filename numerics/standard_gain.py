"""Upper bound on the gain of standard mechanisms over a common random reserve.

Both numbers minimize revenue over benchmark at the distribution F_{pi,r}
(value a with probability 1 - pi, equal revenue on [r, 1] otherwise).
  Random reserve:  [A(y) + n D(pi) (a g(pi) - y)^+] / W(y, pi)
  Any standard:    [A(y) + n sum_j P_j(pi) (a g_j(pi) - y)^+] / W(y, pi)
with y = pi r. The first minimum is the ratio of the best random reserve. The
second is an upper bound on the ratio of every standard mechanism.
"""

from math import comb

import numpy as np
from numpy.polynomial import polynomial as P


class Market:
    def __init__(self, n, k):
        self.n, self.k = n, k
        self.pj = [
            comb(n - 1, j) * P.polymul([0] * j + [1], P.polypow([1, -1], n - 1 - j))
            for j in range(k)
        ]
        self.d = sum(np.pad(p, (0, n - len(p))) for p in self.pj)
        self.a = n * P.polyint(self.d)
        self.rest = P.polyint(self.d[1:])

    def A(self, q):
        return P.polyval(q, self.a)

    def I(self, q):
        return -np.log(q) + P.polyval(1.0, self.rest) - P.polyval(q, self.rest)

    def ratio(self, p, r, a, standard):
        n, k, y = self.n, self.k, p * r
        left = (k - self.A(p)) / n
        d = P.polyval(p, self.d)
        if standard:
            low = sum(
                P.polyval(p, self.pj[j])
                * np.maximum(a * (p + (1 - p) * (k - j) / (n - j)) - y, 0)
                for j in range(k)
            )
        else:
            low = d * np.maximum(a * (p + left / d) - y, 0)
        benchmark = self.A(y) + n * a * left + n * y * (self.I(y) - self.I(p))
        return (self.A(y) + n * low) / benchmark

    def minimum(self, a, standard):
        p0, p1, r0, r1 = 1e-4, 1 - 1e-6, a, 1.0
        for _ in range(9):
            p = np.linspace(p0, p1, 161)[:, None]
            r = np.linspace(r0, r1, 161)[None, :]
            v = self.ratio(p, r, a, standard)
            i, j = np.unravel_index(np.argmin(v), v.shape)
            dp, dr = (p1 - p0) / 12, (r1 - r0) / 12
            p0, p1 = max(1e-6, p[i, 0] - dp), min(1 - 1e-9, p[i, 0] + dp)
            r0, r1 = max(a, r[0, j] - dr), min(1.0, r[0, j] + dr)
        return v.min()


if __name__ == "__main__":
    print("n = 8, a/b = 0.005, 0.010, ..., 0.995. Percent of the benchmark.")
    print("Largest gap between the bound for standard mechanisms and the best random reserve")
    print("k   gap     at a/b  random  standard (at most)")
    top = 0
    for k in range(2, 8):
        market = Market(8, k)
        rows = []
        for a in np.arange(1, 200) / 200:
            x, s = 100 * market.minimum(a, False), 100 * market.minimum(a, True)
            rows.append((s - x, a, x, s))
        gap, a, x, s = max(rows)
        top = max(top, gap)
        print(f"{k}   {gap:.4f}  {a:.3f}   {x:.3f}  {s:.3f}")
    print(f"largest gap over all k: {top:.4f}")
    print("For k = 1 and k = 8 the gap is zero (Proposition 6 and Proposition A-1).")
