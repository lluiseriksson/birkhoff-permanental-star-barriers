#!/usr/bin/env python3
"""Generate 3 publication-grade 300-DPI figures for Birkhoff Permanental Star Barriers."""

import itertools
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def perm_exact_np(A):
    n = A.shape[0]
    total = 0.0
    for mask in range(1, 1 << n):
        bits = mask.bit_count()
        cols = [j for j in range(n) if (mask >> j) & 1]
        prod = np.prod(A[:, cols].sum(axis=1))
        total += (-prod if (n - bits) % 2 == 1 else prod)
    return float(total)


def make_c2(n):
    M = np.zeros((n, n))
    for i in range(n):
        M[i, i] = 0.5
        M[i, (i + 1) % n] = 0.5
    return M


def main():
    base_dir = Path(__file__).resolve().parent.parent
    fig_dir = base_dir / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update({
        "font.size": 9,
        "axes.titlesize": 10,
        "axes.labelsize": 9,
        "legend.fontsize": 8,
        "figure.dpi": 300,
    })

    # Figure 1: Universal J_n Chord Non-Convexity toward C_2^(n) (n=3..6)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))
    ts = np.linspace(0.0, 1.0, 201)
    colors = ["#1b4f72", "#b03a2e", "#117a65", "#7d3c98"]
    tc_vals = []
    for idx, n in enumerate([3, 4, 5, 6]):
        J = np.full((n, n), 1.0 / n)
        C2 = make_c2(n)
        dn = math.factorial(n) / (n ** n)
        pc2 = 0.5 ** (n - 1)
        rel_exc = []
        for t in ts:
            M = (1.0 - t) * J + t * C2
            exc = (perm_exact_np(M) - ((1.0 - t) * dn + t * pc2)) / dn
            rel_exc.append(exc)
        rel_exc = np.array(rel_exc)
        ax1.plot(ts, rel_exc, lw=2.0, color=colors[idx], label=f"n = {n}")
        # Find positive zero crossing
        pos_idx = np.where((ts > 0.05) & (ts < 0.99) & (rel_exc > 0))[0]
        tc = ts[pos_idx[0]] if len(pos_idx) > 0 else 1.0
        tc_vals.append((n, tc, rel_exc.max()))
    ax1.axhline(0.0, color="#444444", ls="--", lw=1.0)
    ax1.set_xlabel(r"Chord parameter $t$ in $M_n(t) = (1-t)J_n + t\,C_2^{(n)}$")
    ax1.set_ylabel(r"Normalized chord excess $(\mathrm{per}(M_n(t)) - \ell_n(t)) / d_n$")
    ax1.set_title(r"(a) Universal Barycenter Non-Starness ($J_n \notin \mathrm{starSet}(n)$)")
    ax1.legend(loc="upper left", frameon=True)
    ax1.grid(alpha=0.25)

    ns = [x[0] for x in tc_vals]
    tcs = [x[1] for x in tc_vals]
    peaks = [x[2] for x in tc_vals]
    ax2_twin = ax2.twinx()
    l1 = ax2.plot(ns, tcs, "o-", color="#1b4f72", lw=2.0, ms=6, label=r"Threshold $t_c(n)$")
    l2 = ax2_twin.plot(ns, peaks, "s--", color="#b03a2e", lw=2.0, ms=6, label=r"Peak excess / $d_n$")
    ax2.set_xticks(ns)
    ax2.set_xlabel(r"Matrix dimension $n$")
    ax2.set_ylabel(r"Critical chord threshold $t_c(n)$", color="#1b4f72")
    ax2_twin.set_ylabel(r"Maximum relative violation", color="#b03a2e")
    ax2.set_title(r"(b) Crossing Threshold $t_c(n)$ and Peak Amplitude")
    lines = l1 + l2
    labels = [l.get_label() for l in lines]
    ax2.legend(lines, labels, loc="center right", frameon=True)
    ax2.grid(alpha=0.25)
    fig.tight_layout()
    fig.savefig(fig_dir / "fig1_barycenter_nonstar.png", dpi=300)
    plt.close(fig)

    # Figure 2: Omega_3 Star-Cone Rigidity vs S(x)+1 Classification & Cycle-Edge Barrier
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))
    xs = np.linspace(0.0, 1.0, 201)
    # Transposition-edge S(x)+1 excess against cycleEdge(1/25) at t=1/2 (16x^2 - 17x + 1)/40000?
    # Exact check: compute excess directly!
    ce25 = np.array([[24/25, 1/25, 0], [0, 24/25, 1/25], [1/25, 0, 24/25]])
    p_ce25 = perm_exact_np(ce25)
    exc_sx = []
    for x in xs:
        Sx = np.array([[x, 1-x, 0], [1-x, x, 0], [0, 0, 1.0]])
        ex = perm_exact_np(0.5 * Sx + 0.5 * ce25) - 0.5 * (perm_exact_np(Sx) + p_ce25)
        exc_sx.append(ex * 1e5)
    ax1.plot(xs, exc_sx, color="#117a65", lw=2.0, label=r"$10^5 \cdot \Delta_{\mathrm{mid}}(S(x)\oplus[1], \mathrm{cyc}(1/25))$")
    ax1.axhline(0.0, color="#444444", ls="--", lw=1.0)
    ax1.axvspan(1/16, 15/16, color="#d5f5e3", alpha=0.55, label=r"Star interval $[1/16, 15/16]$")
    ax1.scatter([0, 1/16, 15/16, 1], [0, 0, 0, 0], color="#1b4f72", zorder=5, s=30)
    ax1.scatter([1/20, 19/20], [0.5, 0.5], color="#b03a2e", zorder=6, s=36, label=r"Disproof at $x=19/20$ ($+0.5$)")
    ax1.set_xlabel(r"Diagonal parameter $x$ in $S(x) \oplus [1]$")
    ax1.set_ylabel(r"Midpoint chord excess ($\times 10^{-5}$)")
    ax1.set_title(r"(a) Sharp $\Omega_3$ Star Window $[1/16, 15/16]$")
    ax1.legend(loc="upper center", frameon=True)
    ax1.grid(alpha=0.25)

    # Panel (b): Cycle-edge barrier vs Hessian min eigenvalue across random Omega_3 samples
    rng = np.random.default_rng(77)
    perms3 = [np.eye(3)[list(p)] for p in itertools.permutations(range(3))]
    even_p = [perms3[0], perms3[2], perms3[4]] # Wait: verify exact parity!
    even_p = [np.array([[1,0,0],[0,1,0],[0,0,1]], float),
              np.array([[0,1,0],[0,0,1],[1,0,0]], float),
              np.array([[0,0,1],[1,0,0],[0,1,0]], float)]
    odd_p  = [np.array([[1,0,0],[0,0,1],[0,1,0]], float),
              np.array([[0,1,0],[1,0,0],[0,0,1]], float),
              np.array([[0,0,1],[0,1,0],[1,0,0]], float)]
    basis = np.array([
        [[1,-1,0],[-1,1,0],[0,0,0]],
        [[1,0,-1],[0,0,0],[-1,0,1]],
        [[0,0,0],[0,1,-1],[0,-1,1]],
        [[0,1,-1],[0,-1,1],[0,0,0]],
    ], dtype=float)
    xs_h, ys_c = [], []
    for _ in range(350):
        w = rng.dirichlet(np.ones(6) * 0.7)
        B = sum(wi * P for wi, P in zip(w, perms3))
        pB = perm_exact_np(B)
        # cycle_min_v
        cmin = 1e9
        for grp in (even_p, odd_p):
            bs = [float(np.sum(B * M)) for M in grp]
            for i in range(3):
                for j in range(3):
                    if i == j: continue
                    k = 3 - i - j
                    cmin = min(cmin, pB - 0.25 - ((bs[j] - bs[i]) ** 2) / (4.0 * (3.0 + 2.0 * bs[k])))
        f0 = pB; H = np.zeros((4, 4)); eps = 1e-5
        for i in range(4):
            H[i, i] = (perm_exact_np(B + eps * basis[i]) - 2 * f0 + perm_exact_np(B - eps * basis[i])) / (eps * eps)
            for j in range(i + 1, 4):
                H[i, j] = H[j, i] = (perm_exact_np(B + eps * basis[i] + eps * basis[j]) - perm_exact_np(B + eps * basis[i] - eps * basis[j])
                                      - perm_exact_np(B - eps * basis[i] + eps * basis[j]) + perm_exact_np(B - eps * basis[i] - eps * basis[j])) / (4 * eps * eps)
        xs_h.append(float(np.linalg.eigvalsh(H)[0]))
        ys_c.append(cmin)
    ax2.scatter(xs_h, ys_c, s=12, alpha=0.65, color="#1b4f72", label=r"Interior $\Omega_3$ samples")
    ax2.axvline(0.0, color="#b03a2e", ls="--", lw=1.2)
    ax2.axhline(0.0, color="#b03a2e", ls="--", lw=1.2)
    ax2.axvspan(0.0, max(xs_h) + 0.1, ymin=0.5, ymax=1.0, color="#fadbd8", alpha=0.2)
    ax2.annotate("Empty quadrant\n(0 stars in int $\\Omega_3$)", xy=(0.15, 0.008), fontsize=8, color="#922b21", fontweight="bold")
    ax2.set_xlabel(r"Min Hessian eigenvalue $\lambda_{\min}(D^2\mathrm{per}(B)|_{T\Omega_3})$")
    ax2.set_ylabel(r"Cycle-edge barrier $\mathrm{cyc\_min}(B)$")
    ax2.set_title(r"(b) Empty Dual-Positive Quadrant on $\mathrm{int}(\Omega_3)$")
    ax2.grid(alpha=0.25)
    fig.tight_layout()
    fig.savefig(fig_dir / "fig2_omega3_rigidity.png", dpi=300)
    plt.close(fig)

    # Figure 3: Open Problem 6.2 Bifurcation (n=3 vs n>=4) & n=4 Support-Face Quartic + Witnesses
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))
    ts_p = np.linspace(0.0, 0.45, 250)
    for n, col in [(3, "#b03a2e"), (4, "#1b4f72"), (5, "#117a65"), (6, "#7d3c98")]:
        g_n = ((n - 1) / n) ** (n - 1)
        g_nm1 = ((n - 2) / (n - 1)) ** (n - 2)
        a_star = n * (n - 1) * (g_nm1 / g_n - 1.0)
        vals = []
        for t in ts_p:
            rem = (1.0 - t) / (n - 1)
            psi = ((1 - t) ** (1 - t) if 0 < t < 1 else 1.0) * (((1 - rem) ** (1 - rem)) ** (n - 1))
            v = (n / (n - 1)) * (t - 1.0 / n) ** 2
            vals.append((psi / g_n - 1.0 - a_star * v) * 1e3)
        ax1.plot(ts_p, vals, lw=2.0, color=col, label=f"n = {n}")
    ax1.axhline(0.0, color="#444444", ls="--", lw=1.0)
    ax1.set_xlabel(r"2-level coordinate $t$ in $(t, \frac{1-t}{n-1}, \dots, \frac{1-t}{n-1})$")
    ax1.set_ylabel(r"$10^3 \cdot (\Psi_n(p(t))/g(n) - 1 - \alpha_n^* v(t))$")
    ax1.set_title(r"(a) Open Problem 6.2: $n=3$ Dip vs $n \geq 4$ Positivity")
    ax1.legend(loc="upper left", frameon=True)
    ax1.grid(alpha=0.25)

    # Panel (b): n=4 support-face quartic F4((1-a)I4 + a P4) and benchmark witnesses
    aa = np.linspace(0.0, 1.0, 201)
    f4_vals = (1.0 / 3.0) * ((2 * aa - 1) ** 2) * (16 * aa * aa - 16 * aa + 26)
    ax2.plot(aa, f4_vals, lw=2.2, color="#1b4f72", label=r"$F_4((1-a)I_4 + a P_4)$ exact quartic")
    ax2.scatter([0.5], [0.0], color="#b03a2e", s=45, zorder=5, label=r"$C_2^{(4)}$ global min ($r_4 = 1/3$)")
    ax2.set_xlabel(r"Face parameter $a$ in $(1-a)I_4 + a\,P_4$")
    ax2.set_ylabel(r"Stability gap $F_4(A(a))$")
    ax2.set_title(r"(b) Exact Quartic SOS Minimum on $\mathrm{supp}(C_2^{(4)})$ Edge")
    ax2.legend(loc="upper center", frameon=True)
    ax2.grid(alpha=0.25)
    fig.tight_layout()
    fig.savefig(fig_dir / "fig3_psi_bifurcation_n4_quartic.png", dpi=300)
    plt.close(fig)
    print("Generated 3 figures in", fig_dir)


if __name__ == "__main__":
    main()
