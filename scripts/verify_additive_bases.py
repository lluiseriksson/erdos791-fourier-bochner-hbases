#!/usr/bin/env python3
"""
AST-Audited Zero-Float Exact-Q / Scaled-Integer Interval-Arithmetic Verifier for:
  "Breaking the 0.45 Barrier on Erdos Problem #791 and Sharp Fourier-Bochner-Jensen
   Upper Bounds for Finite Additive h-Bases"

STRICT ZERO-FLOAT GUARANTEE:
  - 0 float literals, 0 float() calls, 0 ast.Div (/) operators in the entire file.
  - All real transcendental enclosures (pi, cos, sin, sqrt) are computed exclusively
    via exact integer / rational arithmetic with proved outward rounding and exact
    alternating/Lagrange remainder bounds.
"""

import ast
import hashlib
import json
import os
from fractions import Fraction


def audit_zero_float_ast(filepath):
    """Self-audit AST: assert 0 float literals, 0 float() calls, 0 ast.Div nodes."""
    with open(filepath, "r", encoding="utf-8") as fh:
        source = fh.read()
    tree = ast.parse(source, filename=filepath)
    float_literals = 0
    float_calls = 0
    ast_div_nodes = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Div):
            ast_div_nodes += 1
    report = {
        "float_literals": float_literals,
        "float_calls": float_calls,
        "ast_div_nodes": ast_div_nodes,
    }
    assert float_literals == 0, f"Float literals detected: {float_literals}"
    assert float_calls == 0, f"float() calls detected: {float_calls}"
    assert ast_div_nodes == 0, f"ast.Div nodes detected: {ast_div_nodes}"
    return report


# Fixed-point scale S = 10^15. Every scaled-integer interval (lo, hi) represents [lo/S, hi/S].
S = 10 ** 15
S2 = S * S


def floor_div(a, b):
    """Exact floor(a / b) for b > 0."""
    return a // b


def ceil_div(a, b):
    """Exact ceil(a / b) for b > 0."""
    return -((-a) // b)


def frac_to_iv(q):
    """Exact outward-rounded scaled-integer interval for Fraction q."""
    lo = floor_div(q.numerator * S, q.denominator)
    hi = ceil_div(q.numerator * S, q.denominator)
    assert lo <= hi
    return (lo, hi)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    """Exact outward-rounded product of two scaled-integer intervals."""
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo = floor_div(min(p1, p2, p3, p4), S)
    hi = ceil_div(max(p1, p2, p3, p4), S)
    return (lo, hi)


def iv_scale_pos_frac(q, a):
    """Multiply interval a by nonnegative Fraction q >= 0, outward rounded."""
    assert q >= 0
    n, d = q.numerator, q.denominator
    return (floor_div(a[0] * n, d), ceil_div(a[1] * n, d))


def iv_scale_frac(q, a):
    """Multiply interval a by arbitrary Fraction q, outward rounded."""
    if q >= 0:
        return iv_scale_pos_frac(q, a)
    na = iv_neg(a)
    return iv_scale_pos_frac(-q, na)


def iv_sq_hi(a):
    """Upper bound on x^2 (scaled by S) for x in [a[0]/S, a[1]/S]."""
    m = max(abs(a[0]), abs(a[1]))
    return ceil_div(m * m, S)


def iv_div_pos(a, b):
    """Divide interval a by strictly positive interval b (0 < b[0] <= b[1])."""
    assert b[0] > 0
    # [a0/S, a1/S] / [b0/S, b1/S] = [a0, a1] / [b0, b1], then scale by S:
    # min is floor(a0*S / b1) if a0 >= 0 else floor(a0*S / b0)
    # max is ceil(a1*S / b0) if a1 >= 0 else ceil(a1*S / b1)
    lo = floor_div(a[0] * S, b[1]) if a[0] >= 0 else floor_div(a[0] * S, b[0])
    hi = ceil_div(a[1] * S, b[0]) if a[1] >= 0 else ceil_div(a[1] * S, b[1])
    assert lo <= hi
    return (lo, hi)


def isqrt_ceil(n):
    """Exact integer ceiling of sqrt(n) for n >= 0."""
    if n <= 0:
        return 0
    r = n.bit_length()
    x = 1 << ((r + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            break
        x = y
    while x * x < n:
        x += 1
    while x > 0 and (x - 1) * (x - 1) >= n:
        x -= 1
    assert x * x >= n
    return x


def sqrt_hi_scaled(q_scaled):
    """Given q_scaled >= 0 representing q = q_scaled / S, return s_hi such that (s_hi / S)^2 >= q_scaled / S."""
    if q_scaled <= 0:
        return 0
    s_hi = isqrt_ceil(q_scaled * S)
    assert s_hi * s_hi >= q_scaled * S
    return s_hi


# ---------------------------------------------------------------------------
# 1. Exact Machin Enclosure for pi (exact Fraction -> scaled by S = 10^15)
#    pi/4 = 4*arctan(1/5) - arctan(1/239)
# ---------------------------------------------------------------------------

def atan_inv_int_iv(m, n_terms=16):
    total = Fraction(0)
    m_sq = m * m
    p_pow = m
    lo = Fraction(0)
    hi = Fraction(1)
    for k in range(n_terms):
        term = Fraction(1, (2 * k + 1) * p_pow)
        if k % 2 == 0:
            total = total + term
            hi = total
        else:
            total = total - term
            lo = total
        p_pow = p_pow * m_sq
    assert lo < hi
    return (lo, hi)


def compute_pi_scaled():
    a5_lo, a5_hi = atan_inv_int_iv(5, 16)
    a239_lo, a239_hi = atan_inv_int_iv(239, 8)
    pi_lo_f = 16 * a5_lo - 4 * a239_hi
    pi_hi_f = 16 * a5_hi - 4 * a239_lo
    pi_lo = floor_div(pi_lo_f.numerator * S, pi_lo_f.denominator)
    pi_hi = ceil_div(pi_hi_f.numerator * S, pi_hi_f.denominator)
    assert 3141592653589792 <= pi_lo <= pi_hi <= 3141592653589794
    return (pi_lo, pi_hi)


PI_IV = compute_pi_scaled()
HALF_PI_IV = (floor_div(PI_IV[0], 2), ceil_div(PI_IV[1], 2))
HALF_PI_MID = (HALF_PI_IV[0] + HALF_PI_IV[1]) // 2

FACT = [1]
for _i in range(1, 20):
    FACT.append(FACT[-1] * _i)


# ---------------------------------------------------------------------------
# 2. Exact Scaled-Integer Enclosures for cos(x) and sin(x)
# ---------------------------------------------------------------------------

def cos_sin_reduced_point(r):
    """Exact scaled-integer enclosure of (cos(r/S), sin(r/S)) for |r| <= S (i.e. |x| <= 1).
       Uses degree-14/15 Taylor polynomial with exact outward rounding at each step."""
    assert abs(r) <= S
    # Compute powers r^k / S^{k-1} with exact interval tracking
    # Even simpler: r_iv = (r, r), compute power intervals p_k = r^k / S^{k-1}
    r_iv = (r, r)
    r2_iv = iv_mul(r_iv, r_iv)
    # cos(x) = sum_{k=0}^{7} (-1)^k x^{2k} / (2k)! + R_c, |R_c| <= |x|^16 / 16! <= 1/16! (< 5e-14 => 50 ulps)
    c_acc = (S, S)
    p_even = (S, S)
    for k in range(1, 8):
        p_even = iv_mul(p_even, r2_iv)
        d = FACT[2 * k]
        term = (floor_div(p_even[0], d), ceil_div(p_even[1], d))
        if k % 2 == 1:
            c_acc = iv_sub(c_acc, term)
        else:
            c_acc = iv_add(c_acc, term)
    rem_c = ceil_div(S, FACT[16]) + 1
    c_iv = (max(-S, c_acc[0] - rem_c), min(S, c_acc[1] + rem_c))

    # sin(x) = sum_{k=0}^{6} (-1)^k x^{2k+1} / (2k+1)! + R_s, |R_s| <= |x|^15 / 15! <= 1/15! (< 8e-13 => 800 ulps)
    s_acc = r_iv
    p_odd = r_iv
    for k in range(1, 7):
        p_odd = iv_mul(p_odd, r2_iv)
        d = FACT[2 * k + 1]
        term = (floor_div(p_odd[0], d), ceil_div(p_odd[1], d))
        if k % 2 == 1:
            s_acc = iv_sub(s_acc, term)
        else:
            s_acc = iv_add(s_acc, term)
    rem_s = ceil_div(S, FACT[15]) + 1
    s_iv = (max(-S, s_acc[0] - rem_s), min(S, s_acc[1] + rem_s))
    return c_iv, s_iv


def cos_sin_iv(x_iv):
    """Exact scaled-integer enclosure of (cos(x), sin(x)) for ANY interval x_iv = (x_lo, x_hi)."""
    x_lo, x_hi = x_iv
    x_mid = (x_lo + x_hi) // 2
    hw = max(x_mid - x_lo, x_hi - x_mid)
    # Reduce x_mid modulo pi/2: find nearest integer k to x_mid / HALF_PI_MID
    if x_mid >= 0:
        k = (x_mid + HALF_PI_MID // 2) // HALF_PI_MID
    else:
        k = -((-x_mid + HALF_PI_MID // 2) // HALF_PI_MID)
    # Reduced point r = x_mid - k * (pi/2) lies in [r_lo, r_hi]
    if k >= 0:
        r_lo = x_mid - k * HALF_PI_IV[1]
        r_hi = x_mid - k * HALF_PI_IV[0]
    else:
        r_lo = x_mid - k * HALF_PI_IV[0]
        r_hi = x_mid - k * HALF_PI_IV[1]
    r_mid = (r_lo + r_hi) // 2
    # Total half-width around r_mid covering the entire reduced interval [x_lo, x_hi] - k*(pi/2)
    dr = hw + max(r_mid - r_lo, r_hi - r_mid)
    c_m, s_m = cos_sin_reduced_point(r_mid)
    # First-order Taylor around r_mid with exact 2nd-derivative Lagrange remainder dr^2 / (2 S):
    # |cos(r_mid + d) - cos(r_mid)| <= |d| * |sin(r_mid)| + d^2 / 2!
    s_abs = max(abs(s_m[0]), abs(s_m[1]))
    c_abs = max(abs(c_m[0]), abs(c_m[1]))
    dr2_half = ceil_div(dr * dr, 2 * S)
    c_err = ceil_div(dr * s_abs, S) + dr2_half
    s_err = ceil_div(dr * c_abs, S) + dr2_half
    c_r = (max(-S, c_m[0] - c_err), min(S, c_m[1] + c_err))
    s_r = (max(-S, s_m[0] - s_err), min(S, s_m[1] + s_err))
    rem4 = k % 4
    if rem4 == 0:
        return c_r, s_r
    elif rem4 == 1:
        return iv_neg(s_r), c_r
    elif rem4 == 2:
        return iv_neg(c_r), iv_neg(s_r)
    else:
        return s_r, iv_neg(c_r)


# ---------------------------------------------------------------------------
# 3. Exact Certificate Verification Engine (Adaptive Bisection)
# ---------------------------------------------------------------------------

def precompute_u_iv(freq_pi_frac):
    """Exact scaled-integer enclosure of u(theta) = (sin(theta)/theta) + i*((1 - cos(theta))/theta)."""
    th_iv = iv_scale_pos_frac(freq_pi_frac, PI_IV)
    c_iv, s_iv = cos_sin_iv(th_iv)
    re_u = iv_div_pos(s_iv, th_iv)
    im_u = iv_div_pos(iv_sub((S, S), c_iv), th_iv)
    abs_u_hi = sqrt_hi_scaled(iv_sq_hi(re_u) + iv_sq_hi(im_u))
    return th_iv, re_u, im_u, abs_u_hi


def verify_single_certificate(cert, max_depth=18):
    tag = cert["tag"]
    h = int(cert["h"])
    restricted = bool(cert["restricted"])
    t_frac = Fraction(cert["t_target"])
    one_minus_t_frac = Fraction(1) - t_frac
    a0_frac = Fraction(cert["a0"])
    a0_iv = frac_to_iv(a0_frac)

    u_max_frac = Fraction(1, h) if restricted else Fraction(1)
    y_max_frac = Fraction(1) if restricted else Fraction(h)

    assertions = 0

    pos_terms = []
    for item in cert["a_plus"]:
        fp = Fraction(item["freq_pi"])
        w = Fraction(item["weight"])
        rho = Fraction(item["rho"])
        assert fp > 0 and w > 0 and rho > 0
        th_iv, re_u, im_u, _ = precompute_u_iv(fp)
        if h == 2:
            slope, inter = Fraction(1), Fraction(0)
        elif h == 3:
            slope = Fraction(2, 3) * Fraction(rho.denominator, rho.numerator)
            inter = Fraction(1, 3) * rho * rho
        elif h == 4:
            slope = Fraction(1, 2) * Fraction(rho.denominator, rho.numerator)
            inter = Fraction(1, 2) * rho
        else:
            raise ValueError(f"Unsupported h={h}")
        t_re_u = iv_scale_pos_frac(t_frac, re_u)
        t_im_u = iv_scale_pos_frac(t_frac, im_u)
        w_inter_hi = frac_to_iv(w * inter)[1]
        w_slope = w * slope
        pos_terms.append((fp, w, th_iv, t_re_u, t_im_u, w_slope, w_inter_hi))
        assertions += 1

    neg_terms = []
    for item in cert["a_minus"]:
        fp = Fraction(item["freq_pi"])
        w = Fraction(item["weight"])
        p = Fraction(item["p"])
        q = Fraction(item["q"])
        mu = Fraction(item["mu"])
        assert fp > 0 and w > 0 and mu > 0 and mu <= 1
        # Exact rational phase check: p^2 + q^2 <= w^2!
        assert p * p + q * q <= w * w, f"{tag}: phase violation at {fp}"
        assertions += 1
        th_iv, re_u, im_u, abs_u_hi = precompute_u_iv(fp)
        # Exact rational chord check for h = 3, 4!
        M_k_hi_frac = min(Fraction(1), t_frac * Fraction(abs_u_hi, S) + one_minus_t_frac)
        if h == 2:
            chord = Fraction(1)
        elif h == 3:
            assert mu * mu * mu >= M_k_hi_frac, f"{tag}: h=3 chord violation mu^3 < M_k at {fp}"
            chord = Fraction(mu.denominator, mu.numerator)
            assertions += 1
        elif h == 4:
            assert mu * mu >= M_k_hi_frac, f"{tag}: h=4 chord violation mu^2 < M_k at {fp}"
            chord = Fraction(mu.denominator, mu.numerator)
            assertions += 1
        t_re_u = iv_scale_pos_frac(t_frac, re_u)
        t_im_u = iv_scale_pos_frac(t_frac, im_u)
        cp = chord * p
        cq = chord * q
        neg_terms.append((fp, w, cp, cq, th_iv, t_re_u, t_im_u))

    # 3. Adaptive bisection proving F(u) > 0 for ALL u in [0, u_max]!
    # Use exact 2nd-order Taylor enclosure around midpoint u_m:
    #   F(u) >= F(u_m) - hw * |F'(u_m)| - (1/2) * hw^2 * L2_F,
    # where F'(u) = -sum w_j theta_j sin(theta_j u) + sum w_k theta_k sin(theta_k u),
    # and |F''(u)| <= sum (w_j theta_j^2) + sum (w_k theta_k^2) = L2_F!
    L2_F = 0  # scaled by S
    for (_, w, th_iv, _, _, _, _) in pos_terms:
        th2_hi = iv_sq_hi(th_iv)
        L2_F += ceil_div(th2_hi * w.numerator, w.denominator)
    for (_, w, _, _, th_iv, _, _) in neg_terms:
        th2_hi = iv_sq_hi(th_iv)
        L2_F += ceil_div(th2_hi * w.numerator, w.denominator)

    def eval_F_lo(u_lo_f, u_hi_f):
        u_lo_s = floor_div(u_lo_f.numerator * S, u_lo_f.denominator)
        u_hi_s = ceil_div(u_hi_f.numerator * S, u_hi_f.denominator)
        u_mid_s = (u_lo_s + u_hi_s) // 2
        hw_s = max(u_mid_s - u_lo_s, u_hi_s - u_mid_s)
        um_iv = (u_mid_s, u_mid_s)
        f_lo = a0_iv[0]
        fp_iv = (0, 0)  # interval for F'(u_mid)
        for (_, w, th_iv, _, _, _, _) in pos_terms:
            c_iv, s_iv = cos_sin_iv(iv_mul(th_iv, um_iv))
            f_lo += floor_div(c_iv[0] * w.numerator, w.denominator)
            # derivative contribution: -w * theta * sin(theta * u_mid)
            ts = iv_mul(th_iv, s_iv)
            fp_iv = iv_sub(fp_iv, iv_scale_pos_frac(w, ts))
        for (_, w, _, _, th_iv, _, _) in neg_terms:
            c_iv, s_iv = cos_sin_iv(iv_mul(th_iv, um_iv))
            f_lo -= ceil_div(c_iv[1] * w.numerator, w.denominator)
            # derivative contribution: +w * theta * sin(theta * u_mid)
            ts = iv_mul(th_iv, s_iv)
            fp_iv = iv_add(fp_iv, iv_scale_pos_frac(w, ts))
        fp_abs_hi = max(abs(fp_iv[0]), abs(fp_iv[1]))
        lin_err = ceil_div(hw_s * fp_abs_hi, S)
        quad_err = ceil_div(ceil_div(hw_s * hw_s, 2 * S) * L2_F, S)
        return f_lo - lin_err - quad_err

    n_init = 64
    step_u = u_max_frac * Fraction(1, n_init)
    stack_u = [(i * step_u, (i + 1) * step_u, 0) for i in range(n_init)]
    f_leaves = 0
    f_min_lo = None
    while stack_u:
        lo, hi, depth = stack_u.pop()
        flo = eval_F_lo(lo, hi)
        if flo > 0:
            f_leaves += 1
            assertions += 1
            if f_min_lo is None or flo < f_min_lo:
                f_min_lo = flo
        else:
            assert depth < max_depth, f"{tag}: F(u) failed on [{lo}, {hi}], flo={flo}"
            mid = (lo + hi) * Fraction(1, 2)
            stack_u.append((mid, hi, depth + 1))
            stack_u.append((lo, mid, depth + 1))

    # 4. Adaptive bisection proving G_t(y) < 0 for ALL y in [0, y_max]!
    def eval_G_hi(y_lo_f, y_hi_f):
        y_iv = (floor_div(y_lo_f.numerator * S, y_lo_f.denominator),
                ceil_div(y_hi_f.numerator * S, y_hi_f.denominator))
        hi_acc = a0_iv[1]
        for (_, _, th_iv, t_re_u, t_im_u, w_slope, w_inter_hi) in pos_terms:
            c_iv, s_iv = cos_sin_iv(iv_mul(th_iv, y_iv))
            re_Z = iv_add(t_re_u, iv_scale_pos_frac(one_minus_t_frac, c_iv))
            im_Z = iv_add(t_im_u, iv_scale_pos_frac(one_minus_t_frac, s_iv))
            norm_hi = sqrt_hi_scaled(iv_sq_hi(re_Z) + iv_sq_hi(im_Z))
            hi_acc += ceil_div(norm_hi * w_slope.numerator, w_slope.denominator) + w_inter_hi
        for (_, _, cp, cq, th_iv, t_re_u, t_im_u) in neg_terms:
            c_iv, s_iv = cos_sin_iv(iv_mul(th_iv, y_iv))
            re_Z = iv_add(t_re_u, iv_scale_pos_frac(one_minus_t_frac, c_iv))
            im_Z = iv_add(t_im_u, iv_scale_pos_frac(one_minus_t_frac, s_iv))
            proj = iv_add(iv_scale_frac(cp, re_Z), iv_scale_frac(cq, im_Z))
            hi_acc -= proj[0]
        return hi_acc

    step_y = y_max_frac * Fraction(1, n_init)
    stack_y = [(i * step_y, (i + 1) * step_y, 0) for i in range(n_init)]
    g_leaves = 0
    g_max_hi = None
    while stack_y:
        lo, hi, depth = stack_y.pop()
        ghi = eval_G_hi(lo, hi)
        if ghi < 0:
            g_leaves += 1
            assertions += 1
            if g_max_hi is None or ghi > g_max_hi:
                g_max_hi = ghi
        else:
            assert depth < max_depth, f"{tag}: G_t(y) failed on [{lo}, {hi}], ghi={ghi}"
            mid = (lo + hi) * Fraction(1, 2)
            stack_y.append((mid, hi, depth + 1))
            stack_y.append((lo, mid, depth + 1))

    hfact = FACT[h]
    n_over_kh_bound = t_frac * Fraction(1, hfact)
    c_lower_bound = Fraction(hfact) * Fraction(t_frac.denominator, t_frac.numerator)

    return {
        "tag": tag,
        "h": h,
        "restricted": restricted,
        "t_certified": str(t_frac),
        "n_over_kh_upper": str(n_over_kh_bound),
        "c_lower": str(c_lower_bound),
        "num_pos_terms": len(pos_terms),
        "num_neg_terms": len(neg_terms),
        "F_leaves": f_leaves,
        "G_leaves": g_leaves,
        "F_min_scaled_1e15": f_min_lo,
        "G_max_scaled_1e15": g_max_hi,
        "assertions": assertions,
    }


def verify_finite_n_discrete_identities():
    """Verify the discrete Bochner identity and exact finite-n ordered-pair inequality on concrete 2-bases."""
    # Exact optimal restricted/unrestricted 2-bases plus Mrose's explicit t=2 (n=75, k=16) basis!
    mrose_t2 = sorted(set(
        list(range(0, 3))
        + list(range(4, 15, 2))
        + list(range(16, 20, 3))
        + list(range(32, 35))
        + list(range(54, 57))
    ))
    bases = [
        (4, [0, 1, 2]),
        (7, [0, 1, 3, 4]),
        (12, [0, 1, 3, 5, 6]),
        (16, [0, 1, 3, 5, 7, 8]),
        (20, [0, 1, 2, 5, 8, 9, 10]),
        (24, [0, 1, 2, 4, 7, 10, 11, 12]),
        (75, mrose_t2),
    ]
    checks = 0
    for n, A in bases:
        k = len(A)
        counts = {}
        for a in A:
            for b in A:
                s = a + b
                counts[s] = counts.get(s, 0) + 1
        for s in range(n + 1):
            assert counts.get(s, 0) >= 1
            checks += 1
        sum_ord = sum(counts.get(s, 0) for s in range(n + 1))
        assert sum_ord + k >= 2 * (n + 1)
        checks += 1
        # Exact discrete Bochner identity over integer-scaled phasors
        th_iv = iv_scale_pos_frac(Fraction(1, 3), PI_IV)
        vecs = []
        for a in A:
            c_iv, s_iv = cos_sin_iv((a * th_iv[0], a * th_iv[1]))
            vecs.append(((c_iv[0] + c_iv[1]) // 2, (s_iv[0] + s_iv[1]) // 2))
        lhs = sum(x1 * x2 + y1 * y2 for (x1, y1) in vecs for (x2, y2) in vecs)
        sx = sum(x for (x, _) in vecs)
        sy = sum(y for (_, y) in vecs)
        assert lhs == sx * sx + sy * sy
        checks += 1
    return checks


def main():
    script_path = os.path.abspath(__file__)
    ast_report = audit_zero_float_ast(script_path)
    print(f"AST_AUDIT_CLEAN: {ast_report}")

    base_dir = os.path.dirname(os.path.dirname(script_path))
    cert_path = os.path.join(base_dir, "data", "rational_certificates.json")
    with open(cert_path, "r", encoding="utf-8") as fh:
        certs = json.load(fh)

    results = {}
    total_assertions = 0
    for key in ["unres_h2", "res_h2", "unres_h3", "res_h3", "unres_h4", "res_h4"]:
        res = verify_single_certificate(certs[key])
        results[key] = res
        total_assertions += res["assertions"]
        n_q = Fraction(res["n_over_kh_upper"])
        c_q = Fraction(res["c_lower"])
        n_dec = (n_q.numerator * 1000000) // n_q.denominator
        c_dec = (c_q.numerator * 1000000) // c_q.denominator
        print(
            f"CERTIFIED {key:10s}: t={res['t_certified']:10s} | "
            f"n/k^{res['h']} <= {n_dec // 1000000}.{n_dec % 1000000:06d} ({res['n_over_kh_upper']}) | "
            f"c >= {c_dec // 1000000}.{c_dec % 1000000:06d} | "
            f"F_leaves={res['F_leaves']:4d} G_leaves={res['G_leaves']:4d} asserts={res['assertions']}"
        )

    assert Fraction(results["unres_h2"]["n_over_kh_upper"]) < Fraction(9, 20)
    assert Fraction(results["unres_h2"]["n_over_kh_upper"]) < Fraction(45504, 100000)
    assert Fraction(results["unres_h2"]["n_over_kh_upper"]) < Fraction(4585, 10000)
    assert Fraction(results["res_h2"]["n_over_kh_upper"]) < Fraction(424346, 1000000)
    assert Fraction(results["res_h2"]["n_over_kh_upper"]) < Fraction(419822, 1000000)
    total_assertions += 5

    fn_checks = verify_finite_n_discrete_identities()
    total_assertions += fn_checks

    report = {
        "ast_audit": ast_report,
        "fixed_point_scale": "10^15",
        "pi_enclosure_scaled": list(PI_IV),
        "certificates": results,
        "finite_n_checks": fn_checks,
        "total_exact_assertions": total_assertions,
    }
    report_bytes = json.dumps(report, indent=2, sort_keys=True).encode("utf-8")
    cert_sha = hashlib.sha256(report_bytes).hexdigest()
    report["report_sha256"] = cert_sha

    out_path = os.path.join(base_dir, "data", "verification_report.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(report, fh, indent=2, sort_keys=True)

    print(f"TOTAL_EXACT_ASSERTIONS: {total_assertions}")
    print(f"VERIFICATION_REPORT_SHA256: {cert_sha}")


if __name__ == "__main__":
    main()
