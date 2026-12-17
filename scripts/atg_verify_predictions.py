#!/usr/bin/env python3
"""
atg_verify_predictions.py
1. Computes exact hyperbolic vs. flat k=4 Crofton phase-transition shift d*(L) (12911 -> 253).
2. Numerically checks hypMu integral on UpperHalfPlane against 1/2 * sum(croftonDist_sides).
3. Runs adversarial complex ALS trying to compress Z = Y_d + 2*G_int into complex slice-rank (d-1).
"""

import math
import numpy as np


def critical_d_k4(gamma: float, max_d: int = 20000) -> int:
    """Smallest integer d >= 2 where d^gamma > 4^gamma * (d - 1)."""
    for d in range(2, max_d + 1):
        if (d ** gamma) > (4.0 ** gamma) * (d - 1):
            return d
    return -1


def check_hyperbolic_k4_phase_shift() -> None:
    print("=== 1. Hyperbolic AdS_3 (H^2) vs Flat (R^2) k=4 Entanglement Crossover ===")
    gamma_flat = 2.0 / (1.0 + math.sqrt(2.0) / 2.0)
    print(f"Flat R^2 square:       D_diag/L = {math.sqrt(2):.4f} | gamma = {gamma_flat:.5f} | d* = {critical_d_k4(gamma_flat)}")

    for L in [0.5, 1.0, 2.0, 3.0, 5.0, 8.0, 12.0]:
        # Regular hyperbolic square with side L and right-angled bulk center:
        # cosh(L) = (cosh(D_diag) + 1) / 2  =>  D_diag = acosh(2*cosh(L) - 1)
        d_diag = math.acosh(2.0 * math.cosh(L) - 1.0)
        gamma_hyp = (2.0 * L) / (L + 0.5 * d_diag)
        d_star = critical_d_k4(gamma_hyp)
        print(f"Hyperbolic H^2 L={L:4.1f}: D_diag/L = {d_diag/L:.4f} | gamma = {gamma_hyp:.5f} | d* = {d_star}")

    s = 600.0
    L_600 = math.acosh(((s ** 2 + 1.0) ** 2) / (4.0 * (s ** 2)))
    d_diag_600 = 2.0 * math.log(s)
    gamma_600 = (2.0 * L_600) / (L_600 + 0.5 * d_diag_600)
    print(f"Finite H^2 witness s=600: L={L_600:.4f}, D_diag={d_diag_600:.4f} | gamma = {gamma_600:.5f} | d* = {critical_d_k4(gamma_600)} (< 360)")

    gamma_ideal = 4.0 / 3.0
    print(f"Ideal AdS_3 boundary:  D_diag/L -> 1.0000 | gamma = {gamma_ideal:.5f} | d* = {critical_d_k4(gamma_ideal)}\n")


def critical_d_kgon(k: int, gamma: float) -> int:
    """Smallest integer d >= 2 where gamma * log(d / k) > log(d - 1)."""
    def gap(d: int) -> float:
        return gamma * math.log(d / k) - math.log(d - 1)
    lo, hi = k, 10 ** 12
    while lo < hi:
        mid = (lo + hi) // 2
        if gap(mid) > 0.0:
            hi = mid
        else:
            lo = mid + 1
    return lo


def check_hyperbolic_k5_phase_shift() -> None:
    print("=== 1b. Hyperbolic AdS_3 (H^2) vs Flat (R^2) k=5 Pentagon Crossover ===")
    gamma_flat5 = 2.5 / (1.5 + math.cos(math.pi / 5.0))
    d_flat5 = critical_d_kgon(5, gamma_flat5)
    print(f"Flat R^2 pentagon:     gamma = {gamma_flat5:.6f} | d*_E(5) = {d_flat5:,}")

    r = 9999.0 / 10000.0
    L5 = math.acosh(1.0 + 8.0 * r * r * (math.sin(math.pi / 5.0) ** 2) / ((1.0 - r * r) ** 2))
    D5 = math.acosh(1.0 + 8.0 * r * r * (math.sin(2.0 * math.pi / 5.0) ** 2) / ((1.0 - r * r) ** 2))
    gamma_r = (2.5 * L5) / (0.5 * (3.0 * L5 + D5))
    d_fin5 = critical_d_kgon(5, gamma_r)
    print(f"Finite H^2 r=0.9999:   L = {L5:.6f}, D = {D5:.6f} | gamma = {gamma_r:.6f} | d* = {d_fin5:,} (< 5,000)")

    gamma_ideal5 = 5.0 / 4.0
    print(f"Ideal AdS_3 pentagon:  gamma = {gamma_ideal5:.6f} | d*_H(5) = {critical_d_kgon(5, gamma_ideal5):,}\n")


def hyp_dist(z1: complex, z2: complex) -> float:
    """Exact hyperbolic distance on UpperHalfPlane."""
    num = abs(z1 - z2) ** 2
    den = 2.0 * z1.imag * z2.imag
    return math.acosh(1.0 + num / den)


def verify_horocycle_quad_integral() -> None:
    print("=== 2. Direct Quadrature Check of croftonWidth_convex_quad on UpperHalfPlane ===")
    # Four points ordered along horocycle Im(z) = 1.0: crossingWalls = empty set!
    pts = [-1.5 + 1j, -0.4 + 1j, 0.6 + 1j, 1.8 + 1j]
    theory_width = 0.5 * sum(hyp_dist(pts[i], pts[(i + 1) % 4]) for i in range(4))

    # Midpoint grid integration over u < v in [-28, 28]
    U_lim, N = 28.0, 1400
    du = (2.0 * U_lim) / N
    grid = np.linspace(-U_lim + 0.5 * du, U_lim - 0.5 * du, N)
    U, V = np.meshgrid(grid, grid, indexing="ij")
    mask_uv = U < V
    u_vals = U[mask_uv]
    v_vals = V[mask_uv]
    weights = 2.0 / ((v_vals - u_vals) ** 2) * (du * du)

    sides = np.stack(
        [((z.real - u_vals) * (z.real - v_vals) + (z.imag ** 2)) < 0.0 for z in pts],
        axis=0,
    )
    # Check crossingWalls = {s0 == s2 and s1 == s3 and s0 != s1}
    crossing = (sides[0] == sides[2]) & (sides[1] == sides[3]) & (sides[0] != sides[1])
    separating = np.any(sides != sides[0:1, :], axis=0)
    num_width = 0.5 * float(np.sum(weights[separating]))

    print(f"Crossing walls count on {u_vals.size:,} geodesics: {int(np.sum(crossing))} (exact 0)")
    print(f"Quadrature croftonWidth: {num_width:.5f} | 1/2 sum(side dists): {theory_width:.5f}\n")


def stress_test_mod2_slice_rank(d: int = 3, trials: int = 8, steps: int = 600) -> None:
    print(f"=== 3. Adversarial Complex Slice-Rank-{d-1} Attack on Z = Y_{d} + 2*G_int ===")
    rng = np.random.default_rng(42)
    Y = np.zeros((d, d, d), dtype=np.complex128)
    for j in range(d):
        Y[j, j, j] = 1.0

    min_abs_err = float("inf")
    for t in range(trials):
        G_int = rng.integers(-3, 4, size=(d, d, d)) if t > 0 else np.zeros((d, d, d), dtype=int)
        Z = Y + 2.0 * G_int

        # Attempt to fit Z_{ijk} ≈ u_i A_{jk} + v_j B_{ik} (for d=3, slice-rank 2: one mode-0 + one mode-1)
        u = rng.normal(size=d) + 1j * rng.normal(size=d)
        v = rng.normal(size=d) + 1j * rng.normal(size=d)
        A = np.zeros((d, d), dtype=np.complex128)
        B = np.zeros((d, d), dtype=np.complex128)

        for _ in range(steps):
            # Exact least-squares update for A given (u, v, B)
            res_A = Z - np.einsum("j,ik->ijk", v, B)
            A = np.einsum("i,ijk->jk", np.conj(u), res_A) / (np.vdot(u, u) + 1e-15)
            # Update u
            u = np.einsum("jk,ijk->i", np.conj(A), res_A) / (np.vdot(A, A) + 1e-15)
            # Exact least-squares update for B given (u, A, v)
            res_B = Z - np.einsum("i,jk->ijk", u, A)
            B = np.einsum("j,ijk->ik", np.conj(v), res_B) / (np.vdot(v, v) + 1e-15)
            # Update v
            v = np.einsum("ik,ijk->j", np.conj(B), res_B) / (np.vdot(B, B) + 1e-15)

        approx = np.einsum("i,jk->ijk", u, A) + np.einsum("j,ik->ijk", v, B)
        rel_err = np.linalg.norm(Z - approx) / np.linalg.norm(Z)
        abs_err = np.linalg.norm(Z - approx)
        min_abs_err = min(min_abs_err, abs_err)
        print(f"Trial {t}: ||G_int||_inf={np.max(np.abs(G_int))} | Residual ||Z - Z_slice2||_F = {abs_err:.6f} (rel {rel_err:.4f})")

    print(f"Minimum absolute Frobenius residual across all mod-2 perturbations: {min_abs_err:.6f}\n")


def verify_closed_form_ideal_thresholds() -> None:
    print("=== 4. Exact Integer Verification of Closed-Form Ideal Threshold d*(k) = k^k - k + 1 ===")
    for k in range(3, 9):
        d = (k ** k) - k + 1
        lhs_hi = d ** k
        rhs_hi = (k ** k) * ((d - 1) ** (k - 1))
        lhs_lo = (d - 1) ** k
        rhs_lo = (k ** k) * ((d - 2) ** (k - 1))
        assert lhs_hi > rhs_hi, f"Upper threshold failed at k={k}"
        assert lhs_lo < rhs_lo, f"Lower sharpness failed at k={k}"
        print(f"k={k}: d*(k) = {d:>10,d} | ratio_gap_hi={lhs_hi / rhs_hi:.12f} > 1 | ratio_gap_lo={lhs_lo / rhs_lo:.12f} < 1")
    print()


def verify_quartet_tree_reconstruction() -> None:
    print("=== 5. Inverse Quartet Bulk Weight Reconstruction on Weighted Trees ===")
    rng = np.random.default_rng(123)
    for trial in range(5):
        w = rng.uniform(0.25, 4.5, size=5)
        # fourLeafQuartetSide: edges 0..3 pendant on leaves 0..3, edge 4 separates {0,1} | {2,3}
        def d(u: int, v: int) -> float:
            if u == v:
                return 0.0
            dist_uv = w[u] + w[v]
            if (u in (0, 1)) != (v in (0, 1)):
                dist_uv += w[4]
            return float(dist_uv)

        w4_rec = 0.5 * (d(0, 2) + d(1, 3) - d(0, 1) - d(2, 3))
        err = abs(w4_rec - w[4])
        assert err < 1e-12, f"Quartet reconstruction error {err}"
        print(f"Trial {trial}: true w_4={w[4]:.6f} | reconstructed={w4_rec:.6f} | abs_err={err:.2e}")
    print()


if __name__ == "__main__":
    check_hyperbolic_k4_phase_shift()
    check_hyperbolic_k5_phase_shift()
    verify_horocycle_quad_integral()
    stress_test_mod2_slice_rank(d=3)
    verify_closed_form_ideal_thresholds()
    verify_quartet_tree_reconstruction()
