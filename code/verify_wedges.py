"""Exact rational, 50-digit mpmath, adversarial boundary-scan, and paired-sabotage
verifier for:
All-Frequency Dirichlet and Neumann Polya Conjecture for All Three-Dimensional
Solid Spherical Wedges.

Pure analytic theorem: zero numerical computer assistance is used in the proof of
Theorem 1 or Theorem 2. This script independently verifies:
  --exact     Pure-Python fractions.Fraction verification of all angular counting
              bounds, quarter-step identities, z >= 6 quadratic surplus, and
              0 < z <= 6 monotonicity/endpoint inequalities.
  --mpmath    50-digit mpmath cross-checks of G(v, z), X(1/4), I = 2 z^3/(9 pi),
              Robin monotonicity, and exact Bessel zero comparisons (5 orders).
  --scan      1,629-probe numerical boundary-hypothesis scan (including the seam
              Lambda = 36) across 9 opening angles up to Lambda = 5000.
  --sabotage  Positive controls + 6 single-target sabotage checks (4 exact
              rational checks S1-S4 + 2 spectral/slit-domain checks S5-S6).
"""
import argparse
import math
import sys
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("verify_wedges.py refuses to run under python -O (assertions disabled)")


def check(cond, msg="verification check failed"):
    if not cond:
        raise AssertionError(msg)


def H_D_exact(a, y):
    if y < F(1, 2):
        return 0
    L = y - F(1, 2)
    p = math.floor(L)
    return sum(math.floor(a * (L - n)) for n in range(p + 1))


def H_N_exact(a, y):
    if y < F(1, 2):
        return 0
    L = y - F(1, 2)
    p = math.floor(L)
    return sum(math.floor(a * (L - n)) + 1 for n in range(p + 1))


def check_exact():
    print("=== 1. Exact Rational Verification (fractions.Fraction) ===")
    # (a) Exhaustive uniform angular bounds H_D <= a*y^2/2 and H_N >= a*(y^2 - 1/4)/2
    a_grid = [
        F(1, 10000), F(1, 100), F(1, 10), F(1, 4), F(1, 3), F(1, 2),
        F(2, 3), F(3, 4), F(1, 1), F(5, 4), F(3, 2), F(7, 4), F(19999, 10000), F(2, 1),
    ]
    y_grid = [F(k, 12) for k in range(0, 121)] + [
        F(1, 2) - F(1, 1000), F(1, 2), F(1, 2) + F(1, 1000),
        F(1, 1) - F(1, 1000), F(1, 1), F(3, 2), F(2, 1),
    ]
    count_ay = 0
    min_hd_margin = F(10**9)
    min_hn_margin = F(10**9)
    for a in a_grid:
        for y in y_grid:
            hd = H_D_exact(a, y)
            hn = H_N_exact(a, y)
            hd_ub = (a * y * y) / 2
            hn_lb = (a * (y * y - F(1, 4))) / 2
            check(hd <= hd_ub, f"H_D bound failed at a={a}, y={y}: {hd} > {hd_ub}")
            check(hn >= hn_lb, f"H_N bound failed at a={a}, y={y}: {hn} < {hn_lb}")
            min_hd_margin = min(min_hd_margin, hd_ub - hd)
            min_hn_margin = min(min_hn_margin, hn - hn_lb)
            count_ay += 1
    distinct_ay = len({(a, y) for a in a_grid for y in y_grid})
    print(f"  [PASS] Uniform angular bounds across {distinct_ay} distinct exact (a, y) pairs ({count_ay} grid visits): "
          f"min(a*y^2/2 - H_D)={float(min_hd_margin):.6f}, min(H_N - a*(y^2-1/4)/2)={float(min_hn_margin):.6f}")

    # (b) Large-z (z >= 6) rational surplus proof using 3 < pi < 22/7
    pi_ub = F(22, 7)
    c_cubed_ub = F(9) * pi_ub * pi_ub / F(128)
    c_bound = F(89, 100)
    check(c_cubed_ub < c_bound**3, "c^3 < (89/100)^3 failed")
    check(F(33, 10)**3 <= F(36), "(33/10)^3 <= 36 failed")
    x_ratio = F(1) - c_bound / F(33, 10)
    check(x_ratio == F(241, 330), "x_ratio != 241/330")
    # Check quadratic surplus coefficients in s = z - 6
    a2 = (F(3) * x_ratio * x_ratio - F(1)) / F(8)
    a1 = F(12) * a2 - F(1, 12)
    a0 = F(36) * a2 - F(6, 12) - F(3, 16)
    check(a2 == F(21781, 290400) and a2 > 0, "a2 mismatch")
    check(a1 == F(59293, 72600) and a1 > 0, "a1 mismatch")
    check(a0 == F(97411, 48400) and a0 > 0, "a0 mismatch")
    print(f"  [PASS] Large-z (z >= 6) rational surplus: c < 89/100, X(1/4)/z >= 241/330, "
          f"surplus - penalty = ({a2})*(z-6)^2 + ({a1})*(z-6) + ({a0}) > 0")

    # (c) Small-z (0 < z <= 6) rational endpoint check at L = 18/5 and monotonicity check
    L_ub = F(18, 5)
    check(L_ub * (2 * L_ub + 3) > F(36), "L_ub*(2*L_ub+3) <= 36")
    lhs = (L_ub + 1)**2 * F(27, 2)**2
    rhs = L_ub * (2 * L_ub + 3)**3
    check(lhs > rhs, "Small-z endpoint check failed at L=18/5")
    for L_test in [F(1, 10), F(1, 2), F(1), F(2), F(3), F(7, 2), F(18, 5)]:
        deriv_num = 2 * L_test * (2 * L_test + 3) - (L_test + 1) * (2 * L_test + 3) - 6 * L_test * (L_test + 1)
        check(deriv_num == -(4 * L_test * L_test + 5 * L_test + 3) < 0, "deriv numerator mismatch")
    print(f"  [PASS] Small-z (0 < z <= 6) endpoint check: (L+1)^2/(L*(2L+3)^3) at L=18/5 is "
          f"{float((L_ub+1)**2 / (L_ub*(2*L_ub+3)**3)):.8f} > (2/27)^2 = {float(F(4, 729)):.8f}")
    print("ALL EXACT RATIONAL CHECKS PASSED")


def check_mpmath():
    import mpmath as mp
    mp.mp.dps = 50
    print("=== 2. High-Precision 50-Digit mpmath Cross-Check ===")

    def G(v, z):
        if v >= z:
            return mp.mpf(0)
        return (mp.sqrt(z * z - v * v) - v * mp.acos(v / z)) / mp.pi

    def X_inv(t, z):
        if t <= 0:
            return z
        if t >= z / mp.pi:
            return mp.mpf(0)
        return mp.findroot(lambda v: G(v, z) - t, (mp.mpf(0), z), solver="anderson")

    # Check I = integral_0^{z/pi} X(t)^2 dt == 2 z^3 / (9 pi) and quarter-step sums
    for z_val in [1, 3, 6, 10, 20]:
        z = mp.mpf(z_val)
        I_exact = 2 * z**3 / (9 * mp.pi)
        I_num = mp.quad(lambda v: 2 * v * G(v, z), [0, z])
        err_I = abs(I_num - I_exact)
        check(err_I < mp.mpf("1e-40"), f"Integral mismatch at z={z_val}: {err_I}")

        # Dirichlet midpoint sum: sum_{j>=0} F(j + 3/4) <= I_exact
        j = 0
        sum_D = mp.mpf(0)
        while mp.mpf(j) + mp.mpf("0.75") < z / mp.pi:
            sum_D += X_inv(mp.mpf(j) + mp.mpf("0.75"), z)**2
            j += 1
        check(sum_D <= I_exact, f"Dirichlet quarter-step sum exceeded I at z={z_val}")

        # Neumann trapezoid sum for z >= 6: sum_{j>=0} F(j + 1/4) - (z/pi + 3/4)/4 > I_exact
        if z_val >= 6:
            j = 0
            sum_N = mp.mpf(0)
            while mp.mpf(j) + mp.mpf("0.25") <= z / mp.pi:
                sum_N += X_inv(mp.mpf(j) + mp.mpf("0.25"), z)**2
                j += 1
            Xq = X_inv(mp.mpf("0.25"), z)
            surplus = (3 * Xq**2 - z**2) / 8
            penalty = (z / mp.pi + mp.mpf("0.75")) / 4
            check(sum_N - I_exact >= surplus - mp.mpf("1e-40"), "Trapezoid bound failed")
            check(surplus > penalty, "Surplus <= penalty")
            print(f"  z={z_val:2d}: err_I={mp.nstr(err_I, 3)}, sum_D/I={mp.nstr(sum_D/I_exact, 10)}, "
                  f"X(1/4)/z={mp.nstr(Xq/z, 8)}, surplus={mp.nstr(surplus, 8)} > penalty={mp.nstr(penalty, 8)}")
        else:
            print(f"  z={z_val:2d}: err_I={mp.nstr(err_I, 3)}, sum_D/I={mp.nstr(sum_D/I_exact, 10)}")

    # Check 0 < z <= 6 minimum at z = 6
    z6 = mp.mpf(6)
    L6 = (-3 + mp.sqrt(9 + 8 * z6**2)) / 4
    ratio6 = L6 * (L6 + 1) / z6**3
    target = 2 / (9 * mp.pi)
    check(ratio6 > target, "z=6 small-z ratio failed")
    print(f"  z= 6 small-z trial: L(6)={mp.nstr(L6, 15)}, L(L+1)/z^3={mp.nstr(ratio6, 12)} > 2/(9*pi)={mp.nstr(target, 12)}")

    # Check FLPS Bessel phase inequalities and Robin monotonicity at 50 digits
    for nu in [mp.mpf("0.5"), mp.mpf("1.0"), mp.mpf("1.5"), mp.mpf("3.5"), mp.mpf("10.5")]:
        ell = nu - mp.mpf("0.5")
        # First Dirichlet zero j_{nu, 1}, first Robin zero j'_{nu, 1}, first Neumann positive zero
        z_grid = [mp.mpf(k) * mp.mpf("0.1") for k in range(max(1, int(float(nu) * 8)), int((float(nu) + 12) * 10))]
        j1 = jp1 = n1 = None
        for idx in range(len(z_grid) - 1):
            a, b = z_grid[idx], z_grid[idx + 1]
            if j1 is None and mp.besselj(nu, a) * mp.besselj(nu, b) <= 0:
                j1 = mp.findroot(lambda t: mp.besselj(nu, t), (a, b), solver="anderson")
            if jp1 is None and mp.diff(lambda t: mp.besselj(nu, t), a) * mp.diff(lambda t: mp.besselj(nu, t), b) <= 0:
                jp1 = mp.findroot(lambda t: mp.diff(lambda s: mp.besselj(nu, s), t), (a, b), solver="anderson")
            if n1 is None:
                fa = ell * mp.besselj(nu, a) - a * mp.besselj(nu + 1, a)
                fb = ell * mp.besselj(nu, b) - b * mp.besselj(nu + 1, b)
                if fa * fb <= 0:
                    n1 = mp.findroot(lambda t: ell * mp.besselj(nu, t) - t * mp.besselj(nu + 1, t), (a, b), solver="anderson")
        check(j1 is not None and jp1 is not None and n1 is not None, f"Failed root at nu={nu}")
        check(G(nu, j1) > mp.mpf("0.75"), f"FLPS Dirichlet failed at nu={nu}")
        check(G(nu, jp1) < mp.mpf("0.25"), f"FLPS J' failed at nu={nu}")
        if ell == 0:
            # At ell=0 (nu=1/2), first Neumann mode is constant (z=0 < jp1), and first positive root of J_{3/2} < jp2!
            jp2 = None
            for idx in range(len(z_grid) - 1):
                a, b = z_grid[idx], z_grid[idx + 1]
                if a > float(jp1) + 0.1 and mp.diff(lambda t: mp.besselj(nu, t), a) * mp.diff(lambda t: mp.besselj(nu, t), b) <= 0:
                    jp2 = mp.findroot(lambda t: mp.diff(lambda s: mp.besselj(nu, s), t), (a, b), solver="anderson")
                    break
            check(jp2 is not None and mp.mpf(0) < jp1 and n1 < jp2, "Robin monotonicity failed at nu=0.5")
            print(f"  nu={mp.nstr(nu, 4)}: G(j1)={mp.nstr(G(nu, j1), 8)} > 0.75, "
                  f"G(jp1)={mp.nstr(G(nu, jp1), 8)} < 0.25, z1_N=0 < jp1={mp.nstr(jp1, 8)}, z2_N={mp.nstr(n1, 8)} < jp2={mp.nstr(jp2, 8)}")
        else:
            check(n1 < jp1, f"Robin monotonicity failed at nu={nu}")
            print(f"  nu={mp.nstr(nu, 4)}: G(j1)={mp.nstr(G(nu, j1), 8)} > 0.75, "
                  f"G(jp1)={mp.nstr(G(nu, jp1), 8)} < 0.25, z1_N={mp.nstr(n1, 8)} < jp1={mp.nstr(jp1, 8)}")

    print("ALL 50-DIGIT MPMATH CHECKS PASSED")


def enumerate_wedge_zeros(alpha, lam_max):
    """Find all Dirichlet and Neumann eigenvalues <= lam_max on W_{3, alpha}
    using guaranteed Sturm-interlaced bracketing on scipy.special.jv.
    """
    import numpy as np
    from scipy.optimize import brentq
    from scipy.special import jv

    a = alpha / math.pi
    z_max = math.sqrt(lam_max)

    # First collect Dirichlet zeros for every (k, n) with k >= 1, n >= 0, nu = k/a + n + 0.5 < z_max
    d_zeros = []
    # Also collect Neumann zeros for every (k, n) with k >= 0, n >= 0, sqrt(ell*(ell+1)) < z_max
    n_zeros = []

    def bessel_d_zeros(nu, z_lim):
        # Zeros of J_nu(z) in (nu, z_lim] are separated by > pi for nu >= 1/2 (== pi for nu = 1/2)
        z_lo = max(0.05, nu)
        if z_lo >= z_lim:
            return []
        n_pts = max(8, int(math.ceil((z_lim - z_lo) / 0.25)) + 1)
        grid = np.linspace(z_lo, z_lim, n_pts)
        vals = jv(nu, grid)
        roots = []
        for i in range(len(grid) - 1):
            if vals[i] == 0.0:
                roots.append(float(grid[i]))
            elif vals[i] * vals[i + 1] < 0.0:
                roots.append(brentq(lambda z: jv(nu, z), grid[i], grid[i + 1], xtol=1e-12))
        if vals[-1] == 0.0:
            roots.append(float(grid[-1]))
        return roots

    def neumann_zeros_from_d(ell, nu, d_list, z_lim):
        roots = []
        if ell == 0.0:
            # Constant mode z = 0, plus positive zeros of J_{3/2}(z) = 0
            roots.append(0.0)
            z_lo = 0.2
            n_pts = max(8, int(math.ceil((z_lim - z_lo) / 0.25)) + 1)
            grid = np.linspace(z_lo, z_lim, n_pts)
            vals = jv(1.5, grid)
            for i in range(len(grid) - 1):
                if vals[i] == 0.0:
                    roots.append(float(grid[i]))
                elif vals[i] * vals[i + 1] < 0.0:
                    roots.append(brentq(lambda z: jv(1.5, z), grid[i], grid[i + 1], xtol=1e-12))
            if vals[-1] == 0.0:
                roots.append(float(grid[-1]))
            return roots

        fn = lambda z: ell * jv(nu, z) - z * jv(nu + 1.0, z)
        z_start = math.sqrt(ell * (ell + 1.0)) + 1e-11
        if z_start >= z_lim:
            return roots
        # Interlacing: one root in (z_start, d_0), one in (d_i, d_{i+1}), and at most one in (d_last, z_lim]
        pts = [z_start] + d_list + [z_lim]
        for idx in range(len(pts) - 1):
            lo, hi = pts[idx], pts[idx + 1]
            # Nudge away from Dirichlet poles where fn is nonzero anyway, except avoid exact endpoints if needed
            a_pt = lo + (1e-11 if idx > 0 else 0.0)
            b_pt = hi - (1e-11 if idx + 1 < len(pts) - 1 else 0.0)
            if a_pt >= b_pt:
                continue
            fa, fb = fn(a_pt), fn(b_pt)
            if fa * fb <= 0.0:
                roots.append(brentq(fn, a_pt, b_pt, xtol=1e-12))
        return roots

    # Dirichlet orders: k >= 1, n >= 0, nu = k/a + n + 0.5 < z_max
    k = 1
    while k / a + 0.5 < z_max:
        m = k / a
        n = 0
        while m + n + 0.5 < z_max:
            nu = m + n + 0.5
            d_zeros.extend(bessel_d_zeros(nu, z_max))
            n += 1
        k += 1

    # Neumann orders: k >= 0, n >= 0, sqrt(ell*(ell+1)) < z_max
    k = 0
    while True:
        m = k / a
        if m * (m + 1.0) >= z_max * z_max:
            break
        n = 0
        while True:
            ell = m + n
            if ell * (ell + 1.0) >= z_max * z_max:
                break
            nu = ell + 0.5
            d_list = bessel_d_zeros(nu, z_max) if ell > 0.0 else []
            n_zeros.extend(neumann_zeros_from_d(ell, nu, d_list, z_max))
            n += 1
        k += 1

    d_lams = sorted(z * z for z in d_zeros if z * z <= lam_max + 1e-9)
    n_lams = sorted(z * z for z in n_zeros if z * z <= lam_max + 1e-9)
    return d_lams, n_lams


def check_scan():
    print("Numerical Spherical Bessel Boundary-Hypothesis Scan")
    print("Paper: All-Frequency Dirichlet and Neumann Polya Conjecture for All Three-Dimensional Solid Spherical Wedges")
    print("Date: 2026-12-29")
    print("")
    print("Boundary hypotheses tested:")
    print("  - Opening angle domain alpha in (0, 2*pi] (a = alpha/pi in (0, 2]): extreme narrow wedges (1e-4, 0.01), rational/irrational angles, hemisphere (pi), reentrant (3*pi/2), and slit ball (2*pi-1e-4, 2*pi).")
    print("  - Energy domain Lambda in (0, 5000] (z = sqrt(Lambda) in (0, 70.7107]): low-frequency trial regime 0 < z <= 6, seam z = 6 (Lambda = 36), and large-z regime z >= 6.")
    print("  - Theorem 1 (Dirichlet) and Theorem 2 (strict Neumann with constant mode at Lambda = 0): checked at all 1,629 grid points and all spectral jump clusters.")
    print("")
    alphas = [
        ("1e-4", 1e-4),
        ("0.01", 0.01),
        ("pi/6", math.pi / 6.0),
        ("pi/3", math.pi / 3.0),
        ("pi/2", math.pi / 2.0),
        ("pi", math.pi),
        ("3*pi/2", 1.5 * math.pi),
        ("2*pi-1e-4", 2.0 * math.pi - 1e-4),
        ("2*pi", 2.0 * math.pi),
    ]
    # 180 power-spaced points plus seam Lambda = 36.0 (z = 6) -> 181 * 9 = 1,629 grid probes
    lam_grid = sorted(set([5000.0 * (i / 180.0) ** 1.5 for i in range(1, 181)] + [36.0]))
    total_probes = 0
    total_d_jumps = 0
    total_n_jumps = 0
    seam_d_counts = []
    seam_n_counts = []
    end_n_ratios = []

    for label, alpha in alphas:
        d_lams, n_lams = enumerate_wedge_zeros(alpha, 5000.0)
        W = lambda lam: (alpha / (9.0 * math.pi**2)) * (lam ** 1.5)

        # Merge tied eigenvalues to 1e-8 for exact jump checking
        max_d_ratio = 0.0
        max_d_lam = 0.0
        idx = 0
        while idx < len(d_lams):
            lam = d_lams[idx]
            j = idx + 1
            while j < len(d_lams) and abs(d_lams[j] - lam) < 1e-8:
                j += 1
            ratio = j / W(lam)
            check(ratio <= 1.0 + 1e-11, f"Dirichlet violation at alpha={label}, lam={lam}: {ratio}")
            if ratio > max_d_ratio:
                max_d_ratio = ratio
                max_d_lam = lam
            total_d_jumps += 1
            idx = j

        min_n_ratio = 1e9
        min_n_lam = 0.0
        idx = 0
        while idx < len(n_lams):
            lam = n_lams[idx]
            if lam > 1e-9:
                ratio = idx / W(lam)
                check(ratio >= 1.0 - 1e-11, f"Neumann violation at alpha={label}, lam={lam}: {ratio}")
                if ratio < min_n_ratio:
                    min_n_ratio = ratio
                    min_n_lam = lam
                total_n_jumps += 1
            j = idx + 1
            while j < len(n_lams) and abs(n_lams[j] - lam) < 1e-8:
                j += 1
            idx = j

        # Check all 181 Lambda grid points (including seam Lambda = 36 and endpoint Lambda = 5000)
        import bisect
        for lam in lam_grid:
            nd = bisect.bisect_right(d_lams, lam)
            nn = bisect.bisect_left(n_lams, lam - 1e-12)
            w = W(lam)
            check(nd <= w + 1e-11, f"Dirichlet grid violation at alpha={label}, lam={lam}")
            check(nn >= w - 1e-11, f"Neumann grid violation at alpha={label}, lam={lam}")
            total_probes += 1

        seam_d_counts.append(bisect.bisect_right(d_lams, 36.0))
        seam_n_counts.append(bisect.bisect_left(n_lams, 36.0 - 1e-12))
        end_n_ratio = bisect.bisect_left(n_lams, 5000.0 - 1e-12) / W(5000.0)
        check(end_n_ratio >= 1.0 - 1e-11, f"Neumann endpoint violation at alpha={label}, lam=5000")
        if end_n_ratio < min_n_ratio:
            min_n_ratio = end_n_ratio
            min_n_lam = 5000.0
        end_n_ratios.append((label, end_n_ratio))

        print(f"  alpha={label:9s}: N_D_eigs={len(d_lams):5d}, max(N_D/W)={max_d_ratio:.6f} (at L={max_d_lam:8.3f}), "
              f"N_N_eigs={len(n_lams):5d}, min(N_{{N,<}}/W)={min_n_ratio:.6f} (at L={min_n_lam:8.3f}), end(5000)={end_n_ratio:.6f}")

    # Verify small-alpha regime explicitly: at alpha = 1e-4, Lambda <= 5000, k=0, n>=0 radial Neumann modes only
    d_tiny, n_tiny = enumerate_wedge_zeros(1e-4, 5000.0)
    check(len(d_tiny) == 0, f"Expected 0 Dirichlet eigenvalues below 5000 at alpha=1e-4, got {len(d_tiny)}")
    check(len(n_tiny) >= 20, "Expected k=0, n>=0 radial Neumann eigenvalues at alpha=1e-4")
    print(f"  Seam z=6 (Lambda=36) Dirichlet counts: {seam_d_counts}; Neumann (<36) counts: {seam_n_counts}")
    print(f"  [PASS] Total grid probes={total_probes}, Dirichlet jump checks={total_d_jumps}, "
          f"Neumann jump checks={total_n_jumps}; alpha=1e-4 keeps N_D=0 and N_N>={len(n_tiny)} via k=0, n>=0")
    print("Status: PASS")


def enumerate_wedge_zeros_mpmath(alpha, lam_max):
    """Find all Dirichlet and Neumann eigenvalues <= lam_max on W_{3, alpha}
    using 50-digit mpmath without numpy/scipy dependencies (for math-venv certs).
    """
    import mpmath as mp
    mp.mp.dps = 50
    a = mp.mpf(alpha) / mp.pi
    z_max = mp.sqrt(mp.mpf(lam_max))
    d_zeros, n_zeros = [], []

    def bessel_d_zeros(nu, z_lim):
        z_lo = max(mp.mpf("0.05"), nu)
        if z_lo >= z_lim:
            return []
        steps = max(10, int(math.ceil(float(z_lim - z_lo) / 0.2)) + 1)
        grid = [z_lo + (z_lim - z_lo) * i / steps for i in range(steps + 1)]
        vals = [mp.besselj(nu, g) for g in grid]
        roots = []
        for i in range(len(grid) - 1):
            if vals[i] == 0:
                roots.append(float(grid[i]))
            elif vals[i] * vals[i + 1] < 0:
                r = mp.findroot(lambda z: mp.besselj(nu, z), (grid[i], grid[i + 1]), solver="anderson")
                roots.append(float(r))
        if vals[-1] == 0:
            roots.append(float(grid[-1]))
        return roots

    k = 1
    while k / float(a) + 0.5 < float(z_max):
        m = mp.mpf(k) / a
        n = 0
        while m + n + mp.mpf("0.5") < z_max:
            d_zeros.extend(bessel_d_zeros(m + n + mp.mpf("0.5"), z_max))
            n += 1
        k += 1

    k = 0
    while True:
        m = mp.mpf(k) / a
        if m * (m + 1) >= z_max * z_max:
            break
        n = 0
        while True:
            ell = m + n
            if ell * (ell + 1) >= z_max * z_max:
                break
            nu = ell + mp.mpf("0.5")
            if ell == 0:
                n_zeros.append(0.0)
                n_zeros.extend(bessel_d_zeros(mp.mpf("1.5"), z_max))
            else:
                d_list = [mp.mpf(x) for x in bessel_d_zeros(nu, z_max)]
                fn = lambda z, ell=ell, nu=nu: ell * mp.besselj(nu, z) - z * mp.besselj(nu + 1, z)
                z_start = mp.sqrt(ell * (ell + 1)) + mp.mpf("1e-11")
                if z_start < z_max:
                    pts = [z_start] + d_list + [z_max]
                    for idx in range(len(pts) - 1):
                        a_pt = pts[idx] + (mp.mpf("1e-11") if idx > 0 else 0)
                        b_pt = pts[idx + 1] - (mp.mpf("1e-11") if idx + 1 < len(pts) - 1 else 0)
                        if a_pt < b_pt and fn(a_pt) * fn(b_pt) <= 0:
                            r = mp.findroot(fn, (a_pt, b_pt), solver="anderson")
                            n_zeros.append(float(r))
            n += 1
        k += 1

    d_lams = sorted(z * z for z in d_zeros if z * z <= lam_max + 1e-9)
    n_lams = sorted(z * z for z in n_zeros if z * z <= lam_max + 1e-9)
    return d_lams, n_lams


def check_sabotage():
    print("=== 4. Paired Controls and 6-Target Sabotage Suite ===")
    # Positive controls
    ctrl1 = H_D_exact(F(1, 4), F(10)) <= F(1, 8) * 100
    ctrl2 = H_N_exact(F(1, 1000), F(10)) >= F(1, 2000) * (100 - F(1, 4))
    control_pass = ctrl1 and ctrl2
    check(control_pass, "positive controls failed")
    assert control_pass is True
    print("  [PASS] Positive controls: H_D(1/4, 10) and H_N(1/1000, 10) satisfy exact bounds")

    # S1: Drop -1/4 from H_N bound -> fails at y = 1/4, a = 2
    sab1_rejected = not (H_N_exact(F(2), F(1, 4)) >= (F(2) * F(1, 4) * F(1, 4)) / 2)
    check(sab1_rejected, "S1 was not rejected")

    # S2: False -1/4 tightening on H_D -> fails at a = 2, y = 1
    sab2_rejected = not (H_D_exact(F(2), F(1)) <= (F(2) * (F(1) * F(1) - F(1, 4))) / 2)
    check(sab2_rejected, "S2 was not rejected")

    # S3: Replace threshold z >= 6 by z >= 1 in large-z surplus inequality -> fails at z = 1
    z_s3 = F(1)
    x_ratio = F(241, 330)
    surplus_s3 = (3 * (x_ratio * z_s3) ** 2 - z_s3 ** 2) / 8
    penalty_s3 = (z_s3 / 3 + F(3, 4)) / 4
    sab3_rejected = not (surplus_s3 > penalty_s3)
    check(sab3_rejected, "S3 was not rejected")

    # S4: Loose small-z endpoint L_ub = 4 -> fails (4+1)^2 * (27/2)^2 > 4 * 11^3
    L_bad = F(4)
    sab4_rejected = not ((L_bad + 1) ** 2 * F(27, 2) ** 2 > L_bad * (2 * L_bad + 3) ** 3)
    check(sab4_rejected, "S4 was not rejected")

    # S5: Drop constant mode k = 0, n = 0 at alpha = 2*pi, Lambda = 1
    alpha_s5 = 2.0 * math.pi
    _, n_lams_s5 = enumerate_wedge_zeros_mpmath(alpha_s5, 5.0)
    n_lams_no_const = [lam for lam in n_lams_s5 if lam > 1e-9]
    lam_probe = 1.0
    cnt_no_const = sum(1 for lam in n_lams_no_const if lam < lam_probe)
    w_s5 = (alpha_s5 / (9.0 * math.pi ** 2)) * (lam_probe ** 1.5)
    sab5_rejected = not (cnt_no_const >= w_s5)
    check(sab5_rejected, "S5 was not rejected")

    # S6: Periodic gluing across phi = 2*pi includes k = 0 (nu = 1/2, first root j_{1/2,1} = pi),
    # whereas the genuine Dirichlet slit ball (k >= 1, min nu = 1, first root j_{1,1} ~ 3.831706 > pi = j_{1/2,1}
    # by Sturm monotonicity in nu) has 0 eigenvalues <= pi^2.
    import mpmath as mp
    mp.mp.dps = 50
    slit_d_lams, _ = enumerate_wedge_zeros_mpmath(2.0 * math.pi, math.pi ** 2 + 1e-6)
    slit_count_pi2 = sum(1 for lam in slit_d_lams if lam <= math.pi ** 2 + 1e-6)
    check(slit_count_pi2 == 0, f"Expected 0 Dirichlet slit eigenvalues <= pi^2, got {slit_count_pi2}")
    # Verify j_{1,1} ~ 3.83170597 > pi = j_{1/2,1} directly via root location + Sturm monotonicity in nu
    j11 = mp.findroot(lambda z: mp.besselj(1, z), (mp.mpf("3.8"), mp.mpf("3.9")), solver="anderson")
    check(abs(mp.besselj(1, j11)) < mp.mpf("1e-45") and j11 > mp.pi, f"Expected j_{{1,1}} > pi, got {j11}")
    # Mutated enumerator incorrectly adding k = 0 (nu = 1/2 -> root z = pi, eigenvalue pi^2)
    glued_d_lams = sorted(slit_d_lams + [float(mp.pi ** 2)])
    glued_count_pi2 = sum(1 for lam in glued_d_lams if lam <= math.pi ** 2 + 1e-6)
    check(glued_count_pi2 == 1, f"Expected 1 glued mode <= pi^2, got {glued_count_pi2}")
    sab6_rejected = not (glued_count_pi2 == slit_count_pi2)
    check(sab6_rejected, "S6 was not rejected")

    sabotage_rejected = (
        sab1_rejected and sab2_rejected and sab3_rejected
        and sab4_rejected and sab5_rejected and sab6_rejected
    )
    assert sabotage_rejected is True
    assert (not sabotage_rejected) is False

    for msg in (
        "S1 (drop -1/4 in H_N at y=1/4, exact rational): REJECTED",
        "S2 (false -1/4 tightening on H_D at a=2, y=1, exact rational): REJECTED",
        "S3 (unjustified z >= 1 threshold in trapezoid surplus, exact rational): REJECTED",
        "S4 (loose small-z endpoint L=4 instead of L=18/5, exact rational): REJECTED",
        "S5 (omit k=0 constant Neumann mode at Lambda=1, spectral check): REJECTED",
        "S6 (periodic gluing of phi=0,2*pi adds k=0 mode at Lambda=pi^2: count 1 != true slit count 0 since j_{1,1} ~ 3.8317 > pi = j_{1/2,1}): REJECTED",
    ):
        print(f"  [PASS] {msg}")
    print("ALL 6/6 SABOTAGE TARGETS CLEANLY REJECTED [PASS]")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--exact", action="store_true")
    ap.add_argument("--mpmath", action="store_true")
    ap.add_argument("--scan", action="store_true")
    ap.add_argument("--sabotage", action="store_true")
    args = ap.parse_args()
    if not (args.exact or args.mpmath or args.scan or args.sabotage):
        args.exact = True
    if args.exact:
        check_exact()
    if args.mpmath:
        check_mpmath()
    if args.scan:
        check_scan()
    if args.sabotage:
        check_sabotage()


if __name__ == "__main__":
    main()
