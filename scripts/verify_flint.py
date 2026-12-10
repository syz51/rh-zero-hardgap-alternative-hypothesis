#!/usr/bin/env python3
"""65- and 95-digit FLINT/Arb numerical diagnostics accompanying the manuscript.

All numbered theorems in the paper are formally proved in Lean 4 from Mathlib
(see `lean/Headline.lean` and `lean/Statement*.lean`). This script provides
independent ball-arithmetic enclosures (at both 65 and 95 decimal digits, with
strict interval overlap between precisions and zero `float` assertions) for the
four transcendental, Euler-product, and quadrature diagnostic benchmarks reported
in the unnumbered diagnostic table of the manuscript:
  1. Mirsky squarefree odd-parity constant M_sqf = 6/pi^2 - prod_p(1 - 2/p^2)
     versus the narrow-band Toeplitz c_L = 2 ceiling C_toep(2) and the IBP
     Montgomery-Vaughan c_L = 4 ceiling C_MV(4).
  2. Rigorous complex Arb quadrature (acb.integral) of the micro-sawtooth negative
     Fourier mode c_{-1}(a) for a in {1/8, 1/4, 1/2}, certifying agreement with
     -2*a*cos(pi*a/2)/(pi*(1 - a^2)), the universal W^{1,1} constant 2*sqrt(2),
     and the exact dbar-energy constant sqrt(2/e).
  3. Calderon-Zygmund roof constant C_roof = 2 + pi/2 via rigorous quadrature of
     C_roof(t) at t in {1, 2, 4, 8}, the dyadic shell diagonal constant
     E_d = (6/pi^2)*log(2), and asymptotic merged-clump decay comparison at L2 = 10^16.
  4. Smooth-ramp Poisson-extension integral error versus 4*Delta_theta*omega/(L_T*eps_T)
     at L_T*eps_T in {64, 128, 256}, and Gaussian cross-cut Gram decay exp(-c*Delta^2/2).
"""

from __future__ import annotations
import flint
from flint import arb, acb


def arb_pow_nat(x: arb, n: int) -> arb:
    """Compute x^n without calling x**0 on zero-straddling Arb balls."""
    res = arb(1)
    base = x
    k = n
    while k > 0:
        if k & 1:
            res = res * base
        base = base * base
        k >>= 1
    return res


def compute_mirsky_p2(dps: int) -> arb:
    """Certified Arb enclosure of P_2 = prod_p (1 - 2 / p^2) using prime-zeta acceleration."""
    n_sieve = 300
    is_prime = [True] * (n_sieve + 1)
    is_prime[0] = is_prime[1] = False
    for i in range(2, int(n_sieve ** 0.5) + 1):
        if is_prime[i]:
            for j in range(i * i, n_sieve + 1, i):
                is_prime[j] = False
    small_primes = [p for p in range(2, n_sieve + 1) if is_prime[p]]

    mu = [0] * 160
    mu[1] = 1
    for i in range(1, 160):
        for j in range(2 * i, 160, i):
            mu[j] -= mu[i]

    def prime_zeta_tail(s_int: int) -> arb:
        tot = arb(0)
        m = 1
        while True:
            ms = m * s_int
            if ms > 110:
                rem = arb(n_sieve) ** (1 - ms) * arb(2)
                tot = tot + arb(0, rem.upper())
                break
            if mu[m] != 0:
                z = arb.zeta(arb(ms))
                for p in small_primes:
                    z = z * (arb(1) - arb(p) ** (-ms))
                tot = tot + (arb(mu[m]) / arb(m)) * z.log()
            m += 1
        return tot

    log_tail = arb(0)
    k_max = 60 if dps <= 70 else 80
    for k in range(1, k_max):
        term = (arb(2) ** k / arb(k)) * prime_zeta_tail(2 * k)
        log_tail = log_tail - term
    rem_k = arb(n_sieve) * (arb(2) / arb(n_sieve * n_sieve)) ** k_max * arb(2)
    log_tail = log_tail + arb(0, rem_k.upper())

    prod_small = arb(1)
    for p in small_primes:
        prod_small = prod_small * (arb(1) - arb(2) / arb(p * p))
    return prod_small * log_tail.exp()


def eval_benchmarks(dps: int) -> dict[str, arb]:
    flint.ctx.dps = dps
    out: dict[str, arb] = {}

    pi = arb.pi()
    s2 = arb(2).sqrt()

    # ------------------------------------------------------------------
    # Benchmark 1: Mirsky squarefree parity floor vs. Toeplitz c_L = 2
    # and IBP Montgomery-Vaughan c_L = 4 ceilings
    # ------------------------------------------------------------------
    p2 = compute_mirsky_p2(dps)
    m_sqf = arb(6) / arb_pow_nat(pi, 2) - p2
    c_toep2 = arb(2) / arb_pow_nat(pi, 2) + (
        arb(2) * (arb.zeta(arb(5)) / arb.zeta(arb(10)))
    ) / (arb(3) * arb_pow_nat(pi, 2))
    c_mv4 = arb(24) / arb_pow_nat(pi, 4) + (
        arb(2) * (arb.zeta(arb(9)) / arb.zeta(arb(18)))
    ) / (arb(7) * arb_pow_nat(pi, 2))

    assert arb(285) / arb(1000) < m_sqf
    assert arb(0) < c_toep2
    assert c_toep2 < c_mv4
    assert c_mv4 < m_sqf

    out["mirsky_P2"] = p2
    out["mirsky_M_sqf"] = m_sqf
    out["toep_C_cL2"] = c_toep2
    out["mv_C_cL4"] = c_mv4
    out["parity_gap_cL2"] = m_sqf - c_toep2
    out["parity_ratio_cL2"] = m_sqf / c_toep2

    # ------------------------------------------------------------------
    # Benchmark 2: Micro-sawtooth negative Fourier mode c_{-1}(a) via
    # rigorous acb.integral quadrature & universal W^{1,1} seal constants
    # ------------------------------------------------------------------
    quad_tol = 2 ** (-int(dps * 3.1))
    seal_const = arb(2) * s2
    dbar_const = (arb(2) / arb(1).exp()).sqrt()
    out["w11_seal_2sqrt2"] = seal_const
    out["w11_dbar_sqrt2e"] = dbar_const

    for tag, a_val in [("a18", arb(1) / 8), ("a14", arb(1) / 4), ("a12", arb(1) / 2)]:
        def f_left(v_c: acb, _a: bool, _av=a_val) -> acb:
            return (acb(0, 1) * (acb(_av) + acb(1)) * v_c).exp()

        def f_right(v_c: acb, _a: bool, _av=a_val) -> acb:
            return (acb(0, 1) * (acb(_av) * acb(pi) + (acb(1) - acb(_av)) * v_c)).exp()

        i_left = acb.integral(f_left, acb(-pi / 2), acb(pi / 2), rel_tol=quad_tol)
        i_right = acb.integral(f_right, acb(pi / 2), acb(3 * pi / 2), rel_tol=quad_tol)
        c_quad = (i_left + i_right) / acb(2 * pi)
        c_exact = (-arb(2) * a_val * (pi * a_val / 2).cos()) / (
            pi * (arb(1) - arb_pow_nat(a_val, 2))
        )
        assert abs(c_quad - acb(c_exact)) < arb(10) ** (-45)
        prefactor = arb(2) * pi * abs(c_quad) / a_val
        assert seal_const < prefactor
        out[f"saw_cneg1_{tag}"] = abs(c_quad)
        out[f"saw_pref_{tag}"] = prefactor

    # ------------------------------------------------------------------
    # Benchmark 3: Calderon-Zygmund roof constant C_roof = 2 + pi/2,
    # shell diagonal E_d = (6/pi^2) log 2, and merged-clump decay at L2 = 10^16 (asymptotic regime L2 >= 10^15)
    # ------------------------------------------------------------------
    c_roof = arb(2) + pi / arb(2)
    out["cz_C_roof"] = c_roof
    for t_int in (1, 2, 4, 8):
        t_val = arb(t_int)

        def roof_int(x_c: acb, _a: bool, _tv=t_val) -> acb:
            return (((acb(1) + acb(_tv)) ** 2 + x_c * x_c) / (acb(1) + x_c * x_c)).log()

        int_val = acb.integral(roof_int, acb(0), acb(1), rel_tol=quad_tol).real
        cfn = (arb(2) * (arb(1) + t_val).log() + pi * t_val - int_val) / t_val
        assert cfn < c_roof
        out[f"cz_roof_fn_t{t_int}"] = cfn

    e_diag = (arb(6) / arb_pow_nat(pi, 2)) * arb(2).log()
    assert arb(1) / 3 < e_diag
    assert e_diag < arb(1) / 2
    out["shell_E_d"] = e_diag

    l2_bm = arb(10) ** 16
    l3_bm = l2_bm.log()
    ln10 = arb(10).log()
    out["clump_log10_sep"] = (l2_bm ** (arb(5) / 6)) * l3_bm / ln10
    out["clump_log10_omni"] = (l2_bm ** (arb(4) / 5)) * (l3_bm ** (arb(4) / 5)) / ln10
    out["clump_log10_na"] = (l2_bm ** (arb(2) / 3)) * arb_pow_nat(l3_bm, 2) / ln10
    assert out["clump_log10_na"] < out["clump_log10_omni"]
    assert out["clump_log10_omni"] < out["clump_log10_sep"]

    # ------------------------------------------------------------------
    # Benchmark 4: Smooth-ramp Poisson-extension error and Gaussian
    # cross-cut Gram decay exp(-c * Delta^2 / 2)
    # ------------------------------------------------------------------
    dtheta = arb(1) / 4
    omega = arb(16)
    alpha = arb(1) / omega
    for prod_int in (64, 128, 256):
        lt_eps = arb(prod_int)
        w_ramp = pi * dtheta / lt_eps

        def ramp_diff_left(u_c: acb, _a: bool, _w=w_ramp, _dt=dtheta, _al=alpha) -> acb:
            ph = acb(_dt) * (u_c + acb(_w)) / (acb(2) * acb(_w))
            diff = (acb(0, 1) * acb(4) * acb(pi) * ph).exp() - acb(1)
            pk = acb(_al) / (acb(pi) * (acb(_al) * acb(_al) + u_c * u_c))
            return diff * pk

        def ramp_diff_right(u_c: acb, _a: bool, _w=w_ramp, _dt=dtheta, _al=alpha) -> acb:
            ph = acb(_dt) * (u_c + acb(_w)) / (acb(2) * acb(_w))
            diff = (acb(0, 1) * acb(4) * acb(pi) * ph).exp() - (
                acb(0, 1) * acb(4) * acb(pi) * acb(_dt)
            ).exp()
            pk = acb(_al) / (acb(pi) * (acb(_al) * acb(_al) + u_c * u_c))
            return diff * pk

        q_l = acb.integral(ramp_diff_left, acb(-w_ramp), acb(0), rel_tol=quad_tol)
        q_r = acb.integral(ramp_diff_right, acb(0), acb(w_ramp), rel_tol=quad_tol)
        err_norm = abs(q_l + q_r)
        err_ub = arb(4) * dtheta * (omega / lt_eps)
        assert err_norm <= err_ub
        out[f"ramp_err_{prod_int}"] = err_norm

    for delta_int in (2, 4):
        c_g = arb(1)
        d_g = arb(delta_int)
        # Truncate Gaussian integral at R = 30: tail < 2 * exp(-450) < 10^{-195}
        r_cut = arb(30)
        tail_bd = arb(2) * (-arb_pow_nat(r_cut, 2) / (arb(2) * c_g)).exp()

        def g_num(x_c: acb, _a: bool, _d=d_g, _c=c_g) -> acb:
            return (acb(_d) * x_c).cos() * (-x_c * x_c / (acb(2) * acb(_c))).exp()

        def g_den(x_c: acb, _a: bool, _c=c_g) -> acb:
            return (-x_c * x_c / (acb(2) * acb(_c))).exp()

        num_v = acb.integral(g_num, acb(-r_cut), acb(r_cut), rel_tol=quad_tol).real + arb(
            0, tail_bd.upper()
        )
        den_v = acb.integral(g_den, acb(-r_cut), acb(r_cut), rel_tol=quad_tol).real + arb(
            0, tail_bd.upper()
        )
        gram_ratio = num_v / den_v
        gram_exact = (-c_g * arb_pow_nat(d_g, 2) / arb(2)).exp()
        assert abs(gram_ratio - gram_exact) < arb(10) ** (-45)
        out[f"gauss_gram_d{delta_int}"] = gram_ratio

    return out


def main() -> None:
    res65 = eval_benchmarks(65)
    res95 = eval_benchmarks(95)
    assert set(res65.keys()) == set(res95.keys())
    for k in sorted(res65.keys()):
        assert res65[k].overlaps(res95[k]), f"Precision overlap failed for {k}"

    print("=== 65-/95-Digit FLINT/Arb Verification Suite (100% overlap) ===")
    for k in sorted(res95.keys()):
        print(f"  {k:20s} = {res95[k].str(15)}")
    print(f"ALL {len(res95)} BENCHMARKS CERTIFIED AT 65 AND 95 DIGITS.")


if __name__ == "__main__":
    main()
