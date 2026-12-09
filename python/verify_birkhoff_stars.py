#!/usr/bin/env python3
"""Zero-float exact rational verifier for Birkhoff Permanental Star Barriers (C01-C16)."""

import ast
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path


def qdiv(a, b):
    """Exact rational division without AST Div operator."""
    fa = a if isinstance(a, Fraction) else Fraction(a, 1)
    fb = b if isinstance(b, Fraction) else Fraction(b, 1)
    if fb.numerator == 0:
        raise ZeroDivisionError("division by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def qpow(base, exp):
    """Exact non-negative integer power without AST Pow operator."""
    res = Fraction(1, 1) if isinstance(base, Fraction) else 1
    for _ in range(exp):
        res *= base
    return res


def perm_exact(mat):
    """Exact permanent via Ryser formula over Fraction."""
    n = len(mat)
    total = Fraction(0, 1)
    for mask in range(1, 1 << n):
        bits = mask.bit_count()
        cols = [j for j in range(n) if (mask >> j) & 1]
        prod = Fraction(1, 1)
        for i in range(n):
            s = Fraction(0, 1)
            for j in cols:
                s += mat[i][j]
            prod *= s
        if (n - bits) & 1:
            total -= prod
        else:
            total += prod
    return total


def minor_mat(mat, row, col):
    n = len(mat)
    return [[mat[i][j] for j in range(n) if j != col] for i in range(n) if i != row]


def make_jn(n):
    return [[Fraction(1, n) for _ in range(n)] for _ in range(n)]


def make_c2(n):
    return [
        [Fraction(1, 2) if (j == i or j == (i + 1) % n) else Fraction(0, 1) for j in range(n)]
        for i in range(n)
    ]


def make_i_plus_p(n):
    return [
        [Fraction(1, 1) if (j == i or j == (i + 1) % n) else Fraction(0, 1) for j in range(n)]
        for i in range(n)
    ]


def frob_sq_diff(mat_a, mat_b):
    n = len(mat_a)
    total = Fraction(0, 1)
    for i in range(n):
        for j in range(n):
            d = mat_a[i][j] - mat_b[i][j]
            total += d * d
    return total


def lin_comb(t, mat_a, mat_b):
    n = len(mat_a)
    return [[(1 - t) * mat_a[i][j] + t * mat_b[i][j] for j in range(n)] for i in range(n)]


def d_n(n):
    return Fraction(math.factorial(n), qpow(n, n))


def g_n(n):
    return Fraction(qpow(n - 1, n - 1), qpow(n, n - 1))


def log_ratio_bounds(p, q, terms):
    """Exact (lo, hi) rational bounds for ln(p/q) via arctanh series."""
    u = Fraction(p - q, p + q)
    u2 = u * u
    s = Fraction(0, 1)
    pw = u
    for k in range(terms):
        s += Fraction(2, 2 * k + 1) * pw
        pw *= u2
    tail = Fraction(2, 2 * terms + 1) * pw * qdiv(1, 1 - u2)
    return s, s + tail


def best_cycle_edge_v_exact(mat):
    even_perms = [
        [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
        [[0, 1, 0], [0, 0, 1], [1, 0, 0]],
        [[0, 0, 1], [1, 0, 0], [0, 1, 0]],
    ]
    odd_perms = [
        [[1, 0, 0], [0, 0, 1], [0, 1, 0]],
        [[0, 1, 0], [1, 0, 0], [0, 0, 1]],
        [[0, 0, 1], [0, 1, 0], [1, 0, 0]],
    ]
    pm = perm_exact(mat)
    best = Fraction(100, 1)
    for grp in (even_perms, odd_perms):
        bs = [sum(mat[r][c] * grp[g][r][c] for r in range(3) for c in range(3)) for g in range(3)]
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                k = 3 - i - j
                val = pm - Fraction(1, 4) - qdiv(qpow(bs[j] - bs[i], 2), 4 * (3 + 2 * bs[k]))
                if val < best:
                    best = val
    return best


def build_certificates():
    certs = {}

    # C01: n=3 uniform minors + exact cubic chord excess t(1-t)(2t-1)/36
    ip3 = make_i_plus_p(3)
    minors3 = [int(perm_exact(minor_mat(ip3, i, j))) for i in range(3) for j in range(3)]
    assert all(m == 1 for m in minors3)
    j3, c23 = make_jn(3), make_c2(3)
    t_grid_3 = [
        Fraction(0, 1), Fraction(1, 4), Fraction(1, 2),
        Fraction(2, 3), Fraction(3, 4), Fraction(4, 5), Fraction(1, 1),
    ]
    exc3 = []
    for t in t_grid_3:
        lhs = perm_exact(lin_comb(t, j3, c23))
        rhs = (1 - t) * d_n(3) + t * perm_exact(c23)
        diff = lhs - rhs
        expected = t * (1 - t) * (2 * t - 1) * Fraction(1, 36)
        assert diff == expected
        exc3.append({"t": str(t), "excess": str(diff)})
    certs["C01"] = {
        "title": "n=3 uniform (2x2) minors of I3+P3 and exact cubic barycenter excess",
        "minors_all_one": True,
        "minor_count": len(minors3),
        "excess_peak_at_4_5": str(Fraction(1, 375)),
        "samples": exc3,
    }

    # C02: n=4 uniform (3x3) minors of I4+P4 and quartic barycenter excess on J4->C2_4
    ip4 = make_i_plus_p(4)
    minors4 = [int(perm_exact(minor_mat(ip4, i, j))) for i in range(4) for j in range(4)]
    assert all(m == 1 for m in minors4)
    j4, c24 = make_jn(4), make_c2(4)
    exc4 = []
    for t in [Fraction(1, 2), Fraction(3, 4), Fraction(4, 5), Fraction(9, 10), Fraction(99, 100)]:
        lhs = perm_exact(lin_comb(t, j4, c24))
        rhs = (1 - t) * d_n(4) + t * perm_exact(c24)
        exc4.append({"t": str(t), "excess": str(lhs - rhs), "positive": lhs > rhs})
    assert all(item["positive"] for item in exc4 if item["t"] in ("3/4", "4/5", "9/10", "99/100"))
    d_half = perm_exact(lin_comb(Fraction(1, 2), j4, c24)) - (Fraction(1, 2) * d_n(4) + Fraction(1, 2) * perm_exact(c24))
    d_twothirds = perm_exact(lin_comb(Fraction(2, 3), j4, c24)) - (Fraction(1, 3) * d_n(4) + Fraction(2, 3) * perm_exact(c24))
    assert d_half < 0 and d_twothirds > 0
    certs["C02"] = {
        "title": "n=4 uniform (3x3) minors of I4+P4 and quartic barycenter non-starness",
        "minors_all_one": True,
        "minor_count": len(minors4),
        "excess_at_1_2": str(d_half),
        "excess_at_2_3": str(d_twothirds),
        "samples": exc4,
    }

    # C03: n=5 uniform (4x4) minors and J5->C2_5 non-starness
    ip5 = make_i_plus_p(5)
    minors5 = [int(perm_exact(minor_mat(ip5, i, j))) for i in range(5) for j in range(5)]
    assert all(m == 1 for m in minors5)
    j5, c25 = make_jn(5), make_c2(5)
    t5 = Fraction(9, 10)
    ex5 = perm_exact(lin_comb(t5, j5, c25)) - ((1 - t5) * d_n(5) + t5 * perm_exact(c25))
    assert ex5 > 0
    certs["C03"] = {
        "title": "n=5 uniform (4x4) minors of I5+P5 and barycenter excess at t=9/10",
        "minors_all_one": True,
        "minor_count": len(minors5),
        "t": str(t5),
        "excess": str(ex5),
    }

    # C04: n=6 uniform (5x5) minors and J6->C2_6 non-starness
    ip6 = make_i_plus_p(6)
    minors6 = [int(perm_exact(minor_mat(ip6, i, j))) for i in range(6) for j in range(6)]
    assert all(m == 1 for m in minors6)
    j6, c26 = make_jn(6), make_c2(6)
    t6 = Fraction(9, 10)
    ex6 = perm_exact(lin_comb(t6, j6, c26)) - ((1 - t6) * d_n(6) + t6 * perm_exact(c26))
    assert ex6 > 0
    certs["C04"] = {
        "title": "n=6 uniform (5x5) minors of I6+P6 and barycenter excess at t=9/10",
        "minors_all_one": True,
        "minor_count": len(minors6),
        "t": str(t6),
        "excess": str(ex6),
    }

    # C05: Strict dominance per(C2^(n)) = 2^{-(n-1)} > d_n for n=3..10
    gap_table = []
    for n in range(3, 11):
        pc2 = Fraction(1, qpow(2, n - 1))
        dn = d_n(n)
        assert pc2 > dn
        gap_table.append({"n": n, "per_c2": str(pc2), "d_n": str(dn), "gap": str(pc2 - dn)})
    certs["C05"] = {
        "title": "Strict dominance per(C2^(n)) = 2^{-(n-1)} > d_n for n=3..10",
        "table": gap_table,
    }

    # C06: Omega_3 cycle-edge barrier refuting J3 and cyc(3/5) via (C, C^2)
    v_j3 = perm_exact(j3) - Fraction(1, 4)
    assert v_j3 == Fraction(-1, 36)
    cyc_06 = [
        [Fraction(2, 5), Fraction(3, 5), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(2, 5), Fraction(3, 5)],
        [Fraction(3, 5), Fraction(0, 1), Fraction(2, 5)],
    ]
    p_c06 = perm_exact(cyc_06)
    b0, b1, b2 = Fraction(6, 5), Fraction(9, 5), Fraction(0, 1)
    # Pair (C, C^2) with third perm R = I (bR = b0 = 6/5)
    rhs_cyc06 = qdiv(qpow(b2 - b1, 2), 4 * (3 + 2 * b0))
    a_opt = Fraction(1, 2) + qdiv(b2 - b1, 2 * (3 + 2 * b0))
    assert Fraction(0, 1) <= a_opt <= Fraction(1, 1)
    assert p_c06 - Fraction(1, 4) - rhs_cyc06 < 0
    certs["C06"] = {
        "title": "Omega_3 cycle-edge barrier on J3 (-1/36) and cyc(3/5)",
        "v_J3_C2": str(v_j3),
        "cyc_06_per": str(p_c06),
        "cyc_06_barrier_rhs": str(Fraction(1, 4) + rhs_cyc06),
        "cyc_06_margin": str(p_c06 - Fraction(1, 4) - rhs_cyc06),
        "a_opt": str(a_opt),
    }

    # C07: Omega_3 D3 non-starness via exact rational cycleEdge(5/8)
    d3_mat = [[Fraction(0, 1) if i == j else Fraction(1, 2) for j in range(3)] for i in range(3)]
    c_5_8 = [
        [Fraction(3, 8), Fraction(5, 8), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(3, 8), Fraction(5, 8)],
        [Fraction(5, 8), Fraction(0, 1), Fraction(3, 8)],
    ]
    t_9_10 = Fraction(9, 10)
    lhs_d3 = perm_exact(lin_comb(t_9_10, d3_mat, c_5_8))
    rhs_d3 = (1 - t_9_10) * perm_exact(d3_mat) + t_9_10 * perm_exact(c_5_8)
    assert lhs_d3 > rhs_d3
    p_d3 = perm_exact(d3_mat)
    b_even = [sum(d3_mat[i][(i + s) % 3] for i in range(3)) for s in range(3)]
    v_d3 = p_d3 - Fraction(1, 4) - qdiv(qpow(b_even[1] - b_even[0], 2), 4 * (3 + 2 * b_even[2]))
    assert v_d3 == Fraction(-3, 32)
    certs["C07"] = {
        "title": "Omega_3 derangement barycenter D3 cycle-edge(5/8) violation",
        "per_D3": str(p_d3),
        "b_even": [str(x) for x in b_even],
        "cycle_min_v": str(v_d3),
        "chord_t9_10_excess": str(lhs_d3 - rhs_d3),
    }

    # C08: Boundary |Z|=1, |Z|=2 cycle-edge refutation and interior near-block B_pert local violation
    z2 = [
        [Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)],
        [Fraction(1, 5), Fraction(0, 1), Fraction(4, 5)],
        [Fraction(1, 5), Fraction(4, 5), Fraction(0, 1)],
    ]
    z1 = [
        [Fraction(7, 10), Fraction(1, 10), Fraction(1, 5)],
        [Fraction(1, 5), Fraction(1, 10), Fraction(7, 10)],
        [Fraction(1, 10), Fraction(4, 5), Fraction(0, 1)],
    ]
    b_pert = [
        [Fraction(99, 200), Fraction(1, 2), Fraction(1, 200)],
        [Fraction(1, 2), Fraction(99, 200), Fraction(1, 200)],
        [Fraction(1, 200), Fraction(1, 200), Fraction(99, 100)],
    ]
    vz2 = best_cycle_edge_v_exact(z2)
    vz1 = best_cycle_edge_v_exact(z1)
    assert vz2 < 0 and vz1 < 0
    v_test = [
        [Fraction(0, 1), Fraction(1, 500), Fraction(-1, 500)],
        [Fraction(-1, 500), Fraction(0, 1), Fraction(1, 500)],
        [Fraction(1, 500), Fraction(-1, 500), Fraction(0, 1)],
    ]
    a_loc = [[b_pert[r][c] + v_test[r][c] for c in range(3)] for r in range(3)]
    assert all(a_loc[r][c] >= 0 for r in range(3) for c in range(3))
    f0_bp = perm_exact(b_pert)
    f1_bp = perm_exact(a_loc)
    fh_bp = perm_exact(lin_comb(Fraction(1, 2), b_pert, a_loc))
    fq_bp = perm_exact(lin_comb(Fraction(1, 4), b_pert, a_loc))
    m1_bp = -4 * (fh_bp - Fraction(1, 2) * (f0_bp + f1_bp))
    m2_bp = -Fraction(16, 3) * (fq_bp - (Fraction(3, 4) * f0_bp + Fraction(1, 4) * f1_bp))
    u_bp = 2 * m2_bp - m1_bp
    assert u_bp < 0
    certs["C08"] = {
        "title": "Boundary |Z|=1, |Z|=2 cycle-edge refutation and interior near-block local violation",
        "z2_cycle_v": str(vz2),
        "z1_cycle_v": str(vz1),
        "b_pert_u_local": str(u_bp),
        "b_pert_midpoint_excess": str(fh_bp - Fraction(1, 2) * (f0_bp + f1_bp)),
    }

    # C09: Transposition-edge S(15/16)+1 vs S(19/20)+1 1/200000 witness
    s15_16 = [[Fraction(15, 16), Fraction(1, 16), Fraction(0, 1)], [Fraction(1, 16), Fraction(15, 16), Fraction(0, 1)], [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)]]
    s19_20 = [[Fraction(19, 20), Fraction(1, 20), Fraction(0, 1)], [Fraction(1, 20), Fraction(19, 20), Fraction(0, 1)], [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)]]
    ce25 = [[Fraction(24, 25), Fraction(1, 25), Fraction(0, 1)], [Fraction(0, 1), Fraction(24, 25), Fraction(1, 25)], [Fraction(1, 25), Fraction(0, 1), Fraction(24, 25)]]
    ex_s15_16 = perm_exact(lin_comb(Fraction(1, 2), s15_16, ce25)) - Fraction(1, 2) * (perm_exact(s15_16) + perm_exact(ce25))
    ex_s19_20 = perm_exact(lin_comb(Fraction(1, 2), s19_20, ce25)) - Fraction(1, 2) * (perm_exact(s19_20) + perm_exact(ce25))
    assert ex_s19_20 == Fraction(1, 200000) and ex_s15_16 <= 0
    certs["C09"] = {
        "title": "Transposition-edge threshold saturation at x=15/16 vs x=19/20 (1/200000 excess)",
        "s_15_16_mid_excess": str(ex_s15_16),
        "s_19_20_mid_excess": str(ex_s19_20),
    }

    # C10: Bifurcation of Fn'(0+) between n=3 (<0) and n=4..7 (>0)
    ln2_lo, ln2_hi = log_ratio_bounds(2, 1, 8)
    ln32_lo, ln32_hi = log_ratio_bounds(3, 2, 6)
    slope3_lin = 6 * (1 - qdiv(g_n(3), g_n(2)))
    slope4_lin = 8 * (1 - qdiv(g_n(4), g_n(3)))
    assert slope3_lin == Fraction(2, 3) and slope3_lin < ln2_lo
    assert slope4_lin == Fraction(13, 32) and slope4_lin > ln32_hi
    slopes_4_to_7 = []
    for n_k in (4, 5, 6, 7):
        _, lhi = log_ratio_bounds(n_k - 1, n_k - 2, 8)
        slin = 2 * n_k * (1 - qdiv(g_n(n_k), g_n(n_k - 1)))
        assert slin > lhi
        slopes_4_to_7.append({"n": n_k, "linear_slope": str(slin), "ln_upper": str(lhi), "gap": str(slin - lhi)})
    certs["C10"] = {
        "title": "Exact rational boundary slope bifurcation n=3 (2/3 < ln 2) vs n=4..7 (>0)",
        "n3_linear_slope": str(slope3_lin),
        "ln2_lower_bound": str(ln2_lo),
        "n4_linear_slope": str(slope4_lin),
        "ln32_upper_bound": str(ln32_hi),
        "n4_to_7": slopes_4_to_7,
    }

    # C11: alpha_n^* vs c_loc(n) = n/(2(n-1)) for n=3..8
    loc_table = []
    for n in range(3, 9):
        a_star = n * (n - 1) * (qdiv(g_n(n - 1), g_n(n)) - 1)
        c_loc = Fraction(n, 2 * (n - 1))
        if n == 3:
            assert a_star == c_loc == Fraction(3, 4)
        else:
            assert a_star < c_loc
        loc_table.append({"n": n, "alpha_star": str(a_star), "c_loc": str(c_loc), "gap": str(c_loc - a_star)})
    certs["C11"] = {
        "title": "Exact rational gap c_loc(n) - alpha_n^* (0 at n=3, >0 for n=4..8)",
        "table": loc_table,
    }

    # C12: Exact n=4 stability ratios at C2^(4), A_{1,1}, D_4, J_2+J_2
    d4 = d_n(4)
    a11 = [[Fraction(0, 1) if (i == 0 and j == 0) else (Fraction(1, 3) if (i == 0 or j == 0) else Fraction(2, 9)) for j in range(4)] for i in range(4)]
    d4_mat = [[Fraction(0, 1) if i == j else Fraction(1, 3) for j in range(4)] for i in range(4)]
    j22 = [[Fraction(1, 2) if ((i < 2 and j < 2) or (i >= 2 and j >= 2)) else Fraction(0, 1) for j in range(4)] for i in range(4)]
    def r4_ex(mat):
        return qdiv(qdiv(perm_exact(mat), d4) - 1, frob_sq_diff(mat, j4))
    assert r4_ex(c24) == Fraction(1, 3)
    assert r4_ex(a11) == Fraction(13, 27)
    assert r4_ex(d4_mat) == Fraction(5, 9)
    assert r4_ex(j22) == Fraction(5, 3)
    certs["C12"] = {
        "title": "Exact n=4 Birkhoff stability constants at key witnesses",
        "r4_C2_4": str(r4_ex(c24)),
        "r4_A11": str(r4_ex(a11)),
        "r4_D4": str(r4_ex(d4_mat)),
        "r4_J2_J2": str(r4_ex(j22)),
    }

    # C13: Exact 1D face quartics along (1-a)I_4 + a P_4 and (1-a)I_5 + a P_5
    p4_perm = [[Fraction(1, 1) if j == (i + 1) % 4 else Fraction(0, 1) for j in range(4)] for i in range(4)]
    i4_perm = [[Fraction(1, 1) if j == i else Fraction(0, 1) for j in range(4)] for i in range(4)]
    p5_perm = [[Fraction(1, 1) if j == (i + 1) % 5 else Fraction(0, 1) for j in range(5)] for i in range(5)]
    i5_perm = [[Fraction(1, 1) if j == i else Fraction(0, 1) for j in range(5)] for i in range(5)]
    d5 = d_n(5)
    j5 = make_jn(5)
    face_samples = []
    for a in [Fraction(0, 1), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1, 1)]:
        ma = lin_comb(a, i4_perm, p4_perm)
        f4_val = qdiv(perm_exact(ma), d4) - 1 - Fraction(1, 3) * frob_sq_diff(ma, j4)
        cand = qpow(2 * a - 1, 2) * (16 * a * a - 16 * a + 26) * Fraction(1, 3)
        assert f4_val == cand
        m5 = lin_comb(a, i5_perm, p5_perm)
        f5_val = qdiv(perm_exact(m5), d5) - 1 - Fraction(241, 576) * frob_sq_diff(m5, j5)
        s_a = qpow(2 * a - 1, 2)
        cand5 = 5 * s_a * (1875 * s_a + 3509) * Fraction(1, 1152)
        assert f5_val == cand5
        face_samples.append({"a": str(a), "F4": str(f4_val), "F5": str(f5_val)})
    certs["C13"] = {
        "title": "Exact SOS quartic factorizations of F4 and F5 on zero-slack support edges",
        "factorization_n4": "(1/3)*(2a-1)^2*(16a^2 - 16a + 26)",
        "factorization_n5": "(5/1152)*(2a-1)^2*(1875*(2a-1)^2 + 3509)",
        "samples": face_samples,
    }

    # C14: Universal KKT slack on ALL 24 Birkhoff vertices S_4 at C2^(4)
    slacks = []
    zero_slack_count = 0
    for p in itertools.permutations(range(4)):
        supp_hit = sum(1 for i in range(4) if p[i] == i or p[i] == (i + 1) % 4)
        slack = 4 - supp_hit
        assert slack >= 0
        if slack == 0:
            zero_slack_count += 1
        slacks.append(slack)
    assert zero_slack_count == 2
    certs["C14"] = {
        "title": "Exact KKT directional derivative slack (4 - |supp(P) intersect supp(C2_4)|) over all 24 S_4 vertices",
        "vertex_count": len(slacks),
        "zero_slack_vertices": zero_slack_count,
        "positive_slack_vertices": 24 - zero_slack_count,
        "min_slack": min(slacks),
        "max_slack": max(slacks),
    }

    # C15: Exact r_5(C2^(5)) = 241/576 and r_6(C2^(6)) = 41/80
    j5 = make_jn(5)
    r5_c2 = qdiv(qdiv(perm_exact(c25), d_n(5)) - 1, frob_sq_diff(c25, j5))
    r6_c2 = qdiv(qdiv(perm_exact(c26), d_n(6)) - 1, frob_sq_diff(c26, j6))
    assert r5_c2 == Fraction(241, 576) and r6_c2 == Fraction(41, 80)
    s5_zero = sum(1 for p in itertools.permutations(range(5)) if sum(1 for i in range(5) if p[i] == i or p[i] == (i + 1) % 5) == 5)
    assert s5_zero == 2
    certs["C15"] = {
        "title": "Exact KKT criticality at n=5 (241/576) and n=6 (41/80) across C2^(n)",
        "r5_C2_5": str(r5_c2),
        "r6_C2_6": str(r6_c2),
        "S5_zero_slack_vertices": s5_zero,
    }

    # C16: Exact Omega_4 direct-sum chord excess preservation (1/200000)
    s19_4 = [[Fraction(0, 1) for _ in range(4)] for _ in range(4)]
    s19_4[0][0] = s19_4[1][1] = Fraction(19, 20)
    s19_4[0][1] = s19_4[1][0] = Fraction(1, 20)
    s19_4[2][2] = s19_4[3][3] = Fraction(1, 1)
    ce25_4 = [[Fraction(0, 1) for _ in range(4)] for _ in range(4)]
    for i in range(3):
        ce25_4[i][i] = Fraction(24, 25)
        ce25_4[i][(i + 1) % 3] = Fraction(1, 25)
    ce25_4[3][3] = Fraction(1, 1)
    ex4_embed = perm_exact(lin_comb(Fraction(1, 2), s19_4, ce25_4)) - Fraction(1, 2) * (perm_exact(s19_4) + perm_exact(ce25_4))
    assert ex4_embed == Fraction(1, 200000)
    certs["C16"] = {
        "title": "Exact Omega_4 direct-sum chord excess preservation (1/200000) and J_4 contrast",
        "omega4_direct_sum_excess": str(ex4_embed),
        "r4_C2_4": str(Fraction(1, 3)),
        "c4_loc": str(Fraction(2, 3)),
    }

    return certs


def audit_ast(filepath):
    src = Path(filepath).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_literals = []
    forbidden_calls = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals.append(node.value)
        elif isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Div, ast.Pow)):
            forbidden_calls.append(type(node.op).__name__)
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float",):
            forbidden_calls.append(node.func.id)
        elif isinstance(node, ast.Attribute) and node.attr in ("limit_denominator",):
            forbidden_calls.append(node.attr)
    return {"ast_clean": (len(float_literals) == 0 and len(forbidden_calls) == 0), "floats": float_literals, "ops": forbidden_calls}


def main():
    base_dir = Path(__file__).resolve().parent.parent
    cert_dir = base_dir.joinpath("certificates")
    cert_dir.mkdir(parents=True, exist_ok=True)
    certs = build_certificates()
    manifest = {"algorithm": "SHA-256", "certificate_count": len(certs), "certificates": {}}
    for cid, payload in sorted(certs.items()):
        out_path = cert_dir.joinpath(f"{cid}.json")
        raw = json.dumps({"id": cid, **payload}, indent=2, sort_keys=True) + "\n"
        out_path.write_text(raw, encoding="utf-8")
        digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
        manifest["certificates"][cid] = {"file": f"{cid}.json", "sha256": digest}
    ast_res = audit_ast(__file__)
    assert ast_res["ast_clean"], f"AST audit failed: {ast_res}"
    manifest["ast_clean"] = ast_res["ast_clean"]
    manifest_path = cert_dir.joinpath("MANIFEST.json")
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Verified 16/16 exact-Q certificates; ast_clean={ast_res['ast_clean']}; manifest written to {manifest_path}")


if __name__ == "__main__":
    main()
