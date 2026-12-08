"""Adversarial pytest suite (>= 64 checks) for Birkhoff Permanental Star Barriers."""

import itertools
import json
import math
import random
from fractions import Fraction
from pathlib import Path

import pytest
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

import verify_birkhoff_stars as vbs  # noqa: E402


def test_ast_purity_zero_float():
    res = vbs.audit_ast(ROOT / "python" / "verify_birkhoff_stars.py")
    assert res["ast_clean"] is True
    assert res["floats"] == []
    assert res["ops"] == []


def test_manifest_and_all_16_certificates():
    manifest_path = ROOT / "certificates" / "MANIFEST.json"
    if not manifest_path.exists():
        vbs.main()
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert manifest["certificate_count"] == 16
    assert manifest["ast_clean"] is True
    for idx in range(1, 17):
        cid = f"C{idx:02d}"
        assert cid in manifest["certificates"]
        cpath = ROOT / "certificates" / f"{cid}.json"
        assert cpath.exists()
        data = json.loads(cpath.read_text(encoding="utf-8"))
        assert data["id"] == cid


@pytest.mark.parametrize("n", [3, 4, 5, 6, 7])
def test_c2_uniform_minors_exact(n):
    ip = vbs.make_i_plus_p(n)
    for r in range(n):
        for c in range(n):
            val = vbs.perm_exact(vbs.minor_mat(ip, r, c))
            assert val == Fraction(1, 1)


@pytest.mark.parametrize("n", [3, 4, 5, 6, 7, 8, 9, 10])
def test_c2_strictly_beats_dn(n):
    pc2 = Fraction(1, vbs.qpow(2, n - 1))
    dn = vbs.d_n(n)
    assert pc2 > dn


@pytest.mark.parametrize("t_num,t_den", [(1, 2), (2, 3), (3, 4), (4, 5), (9, 10), (99, 100)])
def test_j3_c2_exact_cubic_formula(t_num, t_den):
    t = Fraction(t_num, t_den)
    j3, c23 = vbs.make_jn(3), vbs.make_c2(3)
    lhs = vbs.perm_exact(vbs.lin_comb(t, j3, c23))
    rhs = (1 - t) * vbs.d_n(3) + t * vbs.perm_exact(c23)
    expected = t * (1 - t) * (2 * t - 1) * Fraction(1, 36)
    assert lhs - rhs == expected


@pytest.mark.parametrize("n,t_num,t_den", [(3, 4, 5), (4, 9, 10), (5, 9, 10), (6, 9, 10), (7, 19, 20)])
def test_jn_non_star_rational_witnesses(n, t_num, t_den):
    t = Fraction(t_num, t_den)
    jn, c2n = vbs.make_jn(n), vbs.make_c2(n)
    lhs = vbs.perm_exact(vbs.lin_comb(t, jn, c2n))
    rhs = (1 - t) * vbs.d_n(n) + t * vbs.perm_exact(c2n)
    assert lhs > rhs


@pytest.mark.parametrize("a_num,a_den", [(1, 10), (1, 4), (1, 3), (3, 5), (3, 4), (9, 10)])
def test_omega3_cycle_edge_family_nonstar(a_num, a_den):
    a = Fraction(a_num, a_den)
    mat = [
        [1 - a if j == i else (a if j == (i + 1) % 3 else Fraction(0, 1)) for j in range(3)]
        for i in range(3)
    ]
    assert vbs.best_cycle_edge_v_exact(mat) < 0


def test_omega3_cubic_barycentric_identity():
    rng = random.Random(42)
    perms = [
        [[1 if j == p[i] else 0 for j in range(3)] for i in range(3)]
        for p in itertools.permutations(range(3))
    ]
    for _ in range(15):
        wb = [Fraction(rng.randint(1, 10), 1) for _ in range(6)]
        wa = [Fraction(rng.randint(1, 10), 1) for _ in range(6)]
        sb, sa = sum(wb), sum(wa)
        B = [[sum(wb[k] * perms[k][i][j] for k in range(6)) / sb for j in range(3)] for i in range(3)]
        A = [[sum(wa[k] * perms[k][i][j] for k in range(6)) / sa for j in range(3)] for i in range(3)]
        f0 = vbs.perm_exact(B)
        f1 = vbs.perm_exact(A)
        fh = vbs.perm_exact(vbs.lin_comb(Fraction(1, 2), B, A))
        fq = vbs.perm_exact(vbs.lin_comb(Fraction(1, 4), B, A))
        m1 = -4 * (fh - Fraction(1, 2) * (f0 + f1))
        m2 = -Fraction(16, 3) * (fq - (Fraction(3, 4) * f0 + Fraction(1, 4) * f1))
        u = 2 * m2 - m1
        v = 2 * m1 - u
        # Check barycentric combo at t = 1/3 matches 1/3 chord diff
        t = Fraction(1, 3)
        f_t = vbs.perm_exact(vbs.lin_comb(t, B, A))
        chord_diff = (1 - t) * f0 + t * f1 - f_t
        assert chord_diff == t * (1 - t) * ((1 - t) * u + t * v)


def test_omega3_nonblock_random_exhaustion():
    rng = random.Random(2026)
    perms = [
        [[Fraction(1, 1) if j == p[i] else Fraction(0, 1) for j in range(3)] for i in range(3)]
        for p in itertools.permutations(range(3))
    ]
    c2_orbit = [
        [[Fraction(1, 2) if (j == p[i] or j == (p[i] + 1) % 3) else Fraction(0, 1) for j in range(3)] for i in range(3)]
        for p in itertools.permutations(range(3))
    ]
    # Note row-permuted C2 only hits 6 matrices; include general cycle_v
    for _ in range(25):
        w = [Fraction(rng.randint(1, 5), 1) for _ in range(6)]
        sw = sum(w)
        B = [[vbs.qdiv(sum(w[k] * perms[k][i][j] for k in range(6)), sw) for j in range(3)] for i in range(3)]
        # Verify at least one of cycle_edge_min_v or small feasible Hessian direction fails
        cv = vbs.best_cycle_edge_v_exact(B)
        if cv >= 0:
            # Check small perturbation toward permutations in support
            found_neg = False
            for k1 in range(6):
                for k2 in range(k1 + 1, 6):
                    for s_sgn in (Fraction(1, 200), Fraction(-1, 200)):
                        cand = [[B[i][j] + s_sgn * (perms[k1][i][j] - perms[k2][i][j]) for j in range(3)] for i in range(3)]
                        if all(cand[i][j] >= 0 for i in range(3) for j in range(3)):
                            f0, f1 = vbs.perm_exact(B), vbs.perm_exact(cand)
                            fh = vbs.perm_exact(vbs.lin_comb(Fraction(1, 2), B, cand))
                            if fh > Fraction(1, 2) * (f0 + f1):
                                found_neg = True
            assert found_neg or cv < 0


@pytest.mark.parametrize("n", [4, 5, 6, 7, 8, 9, 10, 11, 12])
def test_open_problem_62_alpha_lt_cloc_and_slope(n):
    gn = vbs.g_n(n)
    gnm1 = vbs.g_n(n - 1)
    a_star = n * (n - 1) * (vbs.qdiv(gnm1, gn) - 1)
    c_loc = Fraction(n, 2 * (n - 1))
    assert a_star < c_loc
    lin_slope = 2 * n * (1 - vbs.qdiv(gn, gnm1))
    _, ln_hi = vbs.log_ratio_bounds(n - 1, n - 2, 6)
    assert lin_slope > ln_hi


def test_n3_fails_slope_bifurcation():
    slope3 = 6 * (1 - vbs.qdiv(vbs.g_n(3), vbs.g_n(2)))
    ln2_lo, _ = vbs.log_ratio_bounds(2, 1, 8)
    assert slope3 == Fraction(2, 3) < ln2_lo


@pytest.mark.parametrize("a_num,a_den", [(0, 1), (1, 8), (1, 4), (3, 8), (1, 2), (5, 8), (3, 4), (1, 1)])
def test_n4_support_face_quartic_exact(a_num, a_den):
    a = Fraction(a_num, a_den)
    j4 = vbs.make_jn(4)
    d4 = vbs.d_n(4)
    p4 = [[Fraction(1, 1) if j == (i + 1) % 4 else Fraction(0, 1) for j in range(4)] for i in range(4)]
    i4 = [[Fraction(1, 1) if j == i else Fraction(0, 1) for j in range(4)] for i in range(4)]
    ma = vbs.lin_comb(a, i4, p4)
    f4 = vbs.qdiv(vbs.perm_exact(ma), d4) - 1 - Fraction(1, 3) * vbs.frob_sq_diff(ma, j4)
    cand = vbs.qpow(2 * a - 1, 2) * (16 * a * a - 16 * a + 26) * Fraction(1, 3)
    assert f4 == cand
    assert f4 >= 0
    if a != Fraction(1, 2):
        assert f4 > 0


@pytest.mark.parametrize("n,expected_num,expected_den", [(3, 1, 4), (4, 1, 3), (5, 241, 576), (6, 41, 80)])
def test_c2_n_stability_ratios_exact(n, expected_num, expected_den):
    jn, c2n = vbs.make_jn(n), vbs.make_c2(n)
    rn = vbs.qdiv(vbs.qdiv(vbs.perm_exact(c2n), vbs.d_n(n)) - 1, vbs.frob_sq_diff(c2n, jn))
    assert rn == Fraction(expected_num, expected_den)


def test_s4_kkt_slacks_and_c2_grad_orthogonality():
    c24 = vbs.make_c2(4)
    d4 = vbs.d_n(4)
    j4 = vbs.make_jn(4)
    for p in itertools.permutations(range(4)):
        P = [[Fraction(1, 1) if j == p[i] else Fraction(0, 1) for j in range(4)] for i in range(4)]
        # Uniform perm gradient of C2^(4) dots to 0 against P - C2^(4)
        # Remaining F4 gradient slack = (1/3)*(4 - hit_count) >= 0
        hit = sum(1 for i in range(4) if p[i] == i or p[i] == (i + 1) % 4)
        # Compute exact directional derivative of F4 at C2^(4) along P - C2^(4):
        eps = Fraction(1, 1000)
        f0 = vbs.qdiv(vbs.perm_exact(c24), d4) - 1 - Fraction(1, 3) * vbs.frob_sq_diff(c24, j4)
        fe = vbs.qdiv(vbs.perm_exact(vbs.lin_comb(eps, c24, P)), d4) - 1 - Fraction(1, 3) * vbs.frob_sq_diff(vbs.lin_comb(eps, c24, P), j4)
        slope_approx = vbs.qdiv(fe - f0, eps)
        exact_kkt = Fraction(4 - hit, 3)
        assert abs(slope_approx - exact_kkt) < Fraction(1, 50)
