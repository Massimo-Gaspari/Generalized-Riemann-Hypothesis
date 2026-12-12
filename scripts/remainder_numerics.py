#!/usr/bin/env python3
"""The remainder R_{d,M}(x) of the paper (Lean: primeError d M x), computed directly, for d = 7 and M = 1.

  R(x) = sum_{nu <= x} Lambda(nu) (1 - (nu/7)) (1/nu - 1/x)  -  log x  -  ( L'/L(1, chi) - gamma - 1 ),
  chi = Legendre symbol mod 7  (for M = 1 the only character is trivial, and (s-1) zeta(s) has logarithmic
  derivative gamma at s = 1).

Two independent computations are compared:
  (1) the definition, by a sieve up to X;
  (2) the sum over zeros predicted by the residues of Proposition L1,
        sqrt(x) R(x) ~ sum_{zeta zeros} 2 cos(g log x)/(1/4 + g^2) - sum_{L(.,chi) zeros} 2 cos(g log x)/(1/4 + g^2),
      truncated at height T (zeros 1/2 + i g, g > 0, found numerically here).
Output: a table (TSV) and a figure (PDF).
usage: remainder_numerics.py [X=1e7] [T=100] [outdir=paper]
"""
import sys
import numpy as np
import mpmath as mp

D = 7
CHI = [0, 1, 1, -1, 1, -1, -1]  # Legendre symbol mod 7


def lambda_weights(X):
    """lam[n] = Lambda(n) * (1 - (n/7)) for n <= X (numpy sieve)."""
    sieve = np.ones(X + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(X ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    primes = np.nonzero(sieve)[0]
    lam = np.zeros(X + 1)
    chi = np.array(CHI, dtype=float)
    for p in primes[primes <= int(X ** 0.5) + 1]:  # prime powers p^k, k >= 2
        q = int(p) * int(p)
        while q <= X:
            lam[q] = np.log(p) * (1 - chi[q % D])
            q *= int(p)
    lam[primes] = np.log(primes) * (1 - chi[primes % D])
    return lam


def constant():
    mp.mp.dps = 30
    L = mp.dirichlet(1, CHI)
    dL = mp.dirichlet(1, CHI, 1)
    return float(dL / L - mp.euler - 1), float(dL / L)


def zeros_zeta(T):
    out, n = [], 1
    while True:
        g = float(mp.zetazero(n).imag)
        if g > T:
            return out
        out.append(g)
        n += 1


def zeros_L(T, step=0.02):
    """Zeros 1/2 + i g, 0 < g <= T, of L(s, chi): sign changes of the real function
    Z(t) = Re( exp(i theta(t)) L(1/2 + i t) ), theta = arg( (7/pi)^(i t/2) Gamma((3/2 + i t)/2) ) (chi is odd)."""
    mp.mp.dps = 20

    def Z(t):
        s = mp.mpf(0.5) + 1j * mp.mpf(t)
        theta = mp.im(mp.loggamma((s + 1) / 2)) + mp.mpf(t) / 2 * mp.log(mp.mpf(D) / mp.pi)
        return float(mp.re(mp.exp(1j * theta) * mp.dirichlet(s, CHI)))

    ts = np.arange(step, T + step, step)
    vals = np.array([Z(t) for t in ts])
    out = []
    for i in np.nonzero(vals[:-1] * vals[1:] < 0)[0]:
        a, b, fa = ts[i], ts[i + 1], vals[i]
        for _ in range(40):  # bisection
            m = 0.5 * (a + b)
            fm = Z(m)
            if fa * fm <= 0:
                b = m
            else:
                a, fa = m, fm
        out.append(0.5 * (a + b))
    return out


def main():
    X = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 7
    T = float(sys.argv[2]) if len(sys.argv) > 2 else 100.0
    outdir = sys.argv[3] if len(sys.argv) > 3 else "paper"
    C, ldl = constant()
    lam = lambda_weights(X)
    n = np.arange(X + 1, dtype=float)
    n[0] = 1.0
    A = np.cumsum(lam / n)
    B = np.cumsum(lam)
    xs = np.unique(np.round(np.exp(np.linspace(np.log(10), np.log(X), 4000))).astype(int))
    R = A[xs] - B[xs] / xs - np.log(xs) - C
    y = np.sqrt(xs) * R
    gz, gl = zeros_zeta(T), zeros_L(T)
    lx = np.log(xs.astype(float))
    pred = sum(2 * np.cos(g * lx) / (0.25 + g * g) for g in gz) - sum(2 * np.cos(g * lx) / (0.25 + g * g) for g in gl)
    sz = sum(2 / (0.25 + g * g) for g in gz)
    sl = sum(2 / (0.25 + g * g) for g in gl)
    big = xs >= 1000
    print(f"L'/L(1,chi_7) = {ldl:.10f}   constant C = {C:.10f}")
    print(f"zeros up to T={T:g}: zeta {len(gz)} (first {gz[0]:.6f}), L(chi_7) {len(gl)} (first {gl[0]:.6f})")
    print(f"sum 2/(1/4+g^2) up to T: zeta {sz:.5f}, L {sl:.5f}")
    print(f"x in [1e3, {X:g}]: sqrt(x) R(x) in [{y[big].min():.4f}, {y[big].max():.4f}];  "
          f"max |definition - zero sum| = {np.abs(y[big] - pred[big]).max():.4f}")
    print(f"R at x = {xs[-1]}: {R[-1]:.3e}")
    np.savetxt("data/remainder_d7.tsv", np.column_stack([xs, R, y, pred]), fmt=["%d", "%.8e", "%.6f", "%.6f"],
               delimiter="\t", header="x\tR_{7,1}(x)\tsqrt(x)*R\tzero_sum(T=%g)" % T, comments="")
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    fig, ax = plt.subplots(figsize=(6.6, 2.9))
    ax.axhline(0, color="#888888", lw=0.6)
    ax.plot(xs, y, color="#1f4e79", lw=1.0, label=r"definition: $\sqrt{x}\,R_{7,1}(x)$, sieve")
    ax.plot(xs, pred, color="#d1730f", lw=1.0, ls=(0, (4, 2)), label=f"zeros up to height {T:g}: {len(gz)} of $\\zeta$ (+), {len(gl)} of $L(\\cdot,\\chi_7)$ ($-$)")
    ax.set_xscale("log")
    ax.set_xlim(10, X)
    ax.set_xlabel("$x$")
    ax.set_ylabel(r"$\sqrt{x}\,R_{7,1}(x)$")
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    ax.legend(frameon=False, fontsize=8, loc="upper right")
    fig.tight_layout()
    fig.savefig(f"{outdir}/fig_remainder.pdf")
    print("wrote", f"{outdir}/fig_remainder.pdf", "data/remainder_d7.tsv")


if __name__ == "__main__":
    main()
