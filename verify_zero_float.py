"""Zero-float exact-Q verification suite for Mission #9:
The 2^d-Granular Parseval Theorem for Boolean Degree vs Block Sensitivity.

Audited by Python AST to contain zero floating-point literals, zero float() calls,
and zero floating-point library imports (pure stdlib int/Fraction arithmetic only).
"""

import ast
import json
import math
import os
from fractions import Fraction


def min_int_sq_sum(s_abs: int, count_n: int) -> int:
    """Exact minimum of sum_{i=1}^N m_i^2 over integers m_i with sum m_i = s_abs."""
    q, rem = divmod(s_abs, count_n)
    return rem * (q + 1) * (q + 1) + (count_n - rem) * q * q


def krawtchouk_exact(j: int, k: int, n: int) -> int:
    """Exact integer Krawtchouk polynomial K_j(k; n)."""
    total = 0
    upper = j if j < k else k
    for r in range(upper + 1):
        if j - r <= n - k:
            term = math.comb(k, r) * math.comb(n - k, j - r)
            total = total + term if (r % 2 == 0) else total - term
    return total


def eval_mg_binom_exact(n: int, d: int, t0: Fraction, sigma: list, r: int) -> Fraction:
    """Exact value of M_{t0, sigma}(C(., r)) in Fraction arithmetic."""
    cnr = Fraction(math.comb(n, r), 1 << r)
    res = (2 * t0 - 1) * cnr
    pow2d = Fraction(1 << d)
    upper = d if d < r else r
    for j in range(1, upper + 1):
        val = math.comb(r, j) * cnr
        if j % 2 == 1:
            val = -val
        res += sigma[j - 1] * val / pow2d
    return res


def walsh_hadamard_exact(f_vals: list) -> list:
    """Exact integer Walsh-Hadamard transform: returns w[S] = 2^n * hat_f(S)."""
    n_len = len(f_vals)
    w = [int(v) for v in f_vals]
    step = 1
    while step < n_len:
        for i in range(0, n_len, step * 2):
            for j in range(step):
                u = w[i + j]
                v = w[i + j + step]
                w[i + j] = u + v
                w[i + j + step] = u - v
        step *= 2
    return w


def verify_boolean_witness(name: str, n: int, d: int, f_vals: list, expect_zero_margin: bool) -> dict:
    """Verify exact degree, 2^d-integrality, Parseval, and Granular Parseval on a Boolean function."""
    size = 1 << n
    assert len(f_vals) == size
    assert f_vals[0] == 0
    for i in range(n):
        assert f_vals[1 << i] == 1
    for v in f_vals:
        assert v == 0 or v == 1

    w = walsh_hadamard_exact(f_vals)
    max_deg = 0
    for s_mask in range(size):
        if w[s_mask] != 0:
            pop = bin(s_mask).count("1")
            if pop > max_deg:
                max_deg = pop
            assert (w[s_mask] * (1 << d)) % size == 0, f"{name}: 2^d*hat_f not integer at mask {s_mask}"
    assert max_deg <= d

    layer_counts = [0] * (n + 1)
    for x in range(size):
        if f_vals[x] == 1:
            layer_counts[bin(x).count("1")] += 1

    f0 = Fraction(sum(layer_counts), size)
    exact_parseval = Fraction(0)
    granular_lb = Fraction(0)
    for j in range(d + 1):
        true_fj = Fraction(sum(w[s] for s in range(size) if bin(s).count("1") == j), size)
        kraw_fj = Fraction(sum(layer_counts[k] * krawtchouk_exact(j, k, n) for k in range(n + 1)), size)
        assert true_fj == kraw_fj
        s_int_frac = true_fj * (1 << d)
        assert s_int_frac.denominator == 1
        s_abs = abs(s_int_frac.numerator)
        granular_lb += Fraction(min_int_sq_sum(s_abs, math.comb(n, j)), 1 << (2 * d))
        exact_parseval += Fraction(sum(w[s] * w[s] for s in range(size) if bin(s).count("1") == j), size * size)

    assert exact_parseval == f0
    margin = f0 - granular_lb
    assert margin >= 0
    if expect_zero_margin:
        assert margin == 0, f"{name}: expected zero margin, got {margin}"
    return {
        "name": name,
        "n": n,
        "d": d,
        "max_deg": max_deg,
        "F0": str(f0),
        "granular_lb": str(granular_lb),
        "margin": str(margin),
    }


def verify_sharpness_witnesses() -> list:
    """Verify NAE_3 (3,2), Kushilevitz h (6,3), and NAE_3 o NAE_3 (9,4)."""
    f_nae3 = [1 if (bin(x).count("1") in (1, 2)) else 0 for x in range(8)]
    f_kush = [
        0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0,
        1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0,
        1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0,
        1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    ]
    f_gg = []
    for x in range(512):
        b0 = f_nae3[x & 7]
        b1 = f_nae3[(x >> 3) & 7]
        b2 = f_nae3[(x >> 6) & 7]
        f_gg.append(f_nae3[b0 | (b1 << 1) | (b2 << 2)])

    return [
        verify_boolean_witness("NAE_3", 3, 2, f_nae3, expect_zero_margin=True),
        verify_boolean_witness("Kushilevitz", 6, 3, f_kush, expect_zero_margin=True),
        verify_boolean_witness("NAE_3_comp_NAE_3", 9, 4, f_gg, expect_zero_margin=False),
    ]


def verify_single_lagrange_certificate(cert: dict) -> dict:
    """Independently verify one sparse (d+1)-node exact-Q Lagrange-Farkas certificate."""
    d = int(cert["d"])
    n = int(cert["n"])
    bound = int(cert["bound"])
    assert bound == n - 1
    t0 = Fraction(int(cert["t0"][0]), int(cert["t0"][1]))
    assert Fraction(0) <= t0 <= Fraction(1)

    sigma = [Fraction(int(pair[0]), int(pair[1])) for pair in cert["sigma"]]
    assert len(sigma) == d
    for s in sigma:
        assert Fraction(-1) <= s <= Fraction(1)

    weights = {}
    for k_str, pair in cert["weights"].items():
        k = int(k_str)
        assert 0 <= k <= n
        weights[k] = Fraction(int(pair[0]), int(pair[1]))
    assert 1 in weights

    # Verify all (d + 1) exact binomial-basis polynomial identities:
    #   sum_{k in supp} w_k * C(k, r) == M_{t0, sigma}(C(., r))  for r = 0..d.
    for r in range(d + 1):
        lhs = sum(weights[k] * math.comb(k, r) for k in weights)
        rhs = eval_mg_binom_exact(n, d, t0, sigma, r)
        assert lhs == rhs, f"d={d}, n={n}: binomial moment identity failed at r={r}"

    # Verify exact strict Farkas contradiction:
    #   w_1 + sum_{k >= 2} min(w_k, 0) > t0^2.
    neg_sum = sum(weights[k] for k in weights if k >= 2 and weights[k] < 0)
    lb = weights[1] + neg_sum
    margin = lb - t0 * t0
    assert margin > 0, f"d={d}, n={n}: non-positive margin {margin}"

    recorded_margin = Fraction(int(cert["margin"][0]), int(cert["margin"][1]))
    assert margin == recorded_margin

    return {
        "d": d,
        "n": n,
        "bound": bound,
        "supp_size": len(weights),
        "t0": str(t0),
        "margin": str(margin),
    }


def verify_all_certificates(cert_path: str) -> list:
    """Verify all 21 exact-Q certificates covering d = 4..24."""
    with open(cert_path, "r", encoding="utf-8") as f:
        certs = json.load(f)
    assert len(certs) == 21
    expected_bounds = {
        4: 9, 5: 14, 6: 20, 7: 26, 8: 33, 9: 42, 10: 51,
        11: 62, 12: 73, 13: 86, 14: 99, 15: 114, 16: 129,
        17: 145, 18: 162, 19: 180, 20: 198, 21: 217,
        22: 238, 23: 260, 24: 283,
    }
    results = []
    seen_d = set()
    for cert in certs:
        res = verify_single_lagrange_certificate(cert)
        d = res["d"]
        assert res["bound"] == expected_bounds[d], f"Unexpected bound at d={d}"
        seen_d.add(d)
        results.append(res)
    assert seen_d == set(range(4, 25))
    # Confirm exact (1/2)*d^2 at d = 18 and strict sub-(1/2)*d^2 for d = 19..24!
    assert expected_bounds[18] * 2 == 18 * 18
    for d in range(19, 25):
        assert expected_bounds[d] * 2 < d * d
    return results


def verify_exact_layer_pruning_d4_d5() -> dict:
    """Exact integer enumeration of Newton-basis layer profiles for (10,4), (15,5), (14,5)."""
    def eval_int_parseval_margin(n: int, d: int, a_vec: list) -> int:
        s_vals = []
        for j in range(d + 1):
            val = sum(math.comb(r, j) * (1 << (d - r)) * a_vec[r] for r in range(j, d + 1))
            if j % 2 == 1:
                val = -val
            s_vals.append(val)
        lhs = sum(min_int_sq_sum(abs(s_vals[j]), math.comb(n, j)) for j in range(d + 1))
        rhs = (1 << d) * s_vals[0]
        return rhs - lhs

    # (10, 4): exact box A2 in [-45, -45], A3 in [70, 70], A4 in [-35, -35]
    # Check wider box to be completely self-contained:
    # Since c_2 = 90 + A_2 in [0, 45] => A_2 in [-90, -45]
    cnt_10_4 = 0
    surv_10_4 = 0
    max_m_10_4 = None
    for a2 in range(-90, -44):
        c2 = 90 + a2
        # c_3 = 360 + 8*a2 + a3 in [0, 120] => a3 in [-360-8*a2, 120-360-8*a2]
        a3_lo = -360 - 8 * a2
        a3_hi = 120 - 360 - 8 * a2
        for a3 in range(a3_lo, a3_hi + 1):
            c3 = 360 + 8 * a2 + a3
            a4_lo = -(840 + 28 * a2 + 7 * a3)
            a4_hi = 210 - (840 + 28 * a2 + 7 * a3)
            for a4 in range(a4_lo, a4_hi + 1):
                ok = True
                for k in range(4, 11):
                    ck = (10 * math.comb(9, k - 1) + a2 * math.comb(8, k - 2)
                          + a3 * math.comb(7, k - 3) + a4 * math.comb(6, k - 4))
                    if ck < 0 or ck > math.comb(10, k):
                        ok = False
                        break
                if ok:
                    cnt_10_4 += 1
                    m = eval_int_parseval_margin(10, 4, [0, 10, a2, a3, a4])
                    if max_m_10_4 is None or m > max_m_10_4:
                        max_m_10_4 = m
                    if m >= 0:
                        surv_10_4 += 1
    assert cnt_10_4 == 1 and surv_10_4 == 0 and max_m_10_4 == -10  # -10 / 256 = -5/128!

    # (15, 5) and (14, 5) over exact verified Newton bounds:
    def enum_d5(n: int, a2_rng, a3_rng, a4_rng, a5_rng):
        cnt = 0
        surv = 0
        max_m = None
        for a2 in range(a2_rng[0], a2_rng[1] + 1):
            for a3 in range(a3_rng[0], a3_rng[1] + 1):
                c3 = n * math.comb(n - 1, 2) + a2 * (n - 2) + a3
                if c3 < 0 or c3 > math.comb(n, 3):
                    continue
                for a4 in range(a4_rng[0], a4_rng[1] + 1):
                    c4 = n * math.comb(n - 1, 3) + a2 * math.comb(n - 2, 2) + a3 * (n - 3) + a4
                    if c4 < 0 or c4 > math.comb(n, 4):
                        continue
                    for a5 in range(a5_rng[0], a5_rng[1] + 1):
                        ok = True
                        for k in range(5, n + 1):
                            ck = (n * math.comb(n - 1, k - 1) + a2 * math.comb(n - 2, k - 2)
                                  + a3 * math.comb(n - 3, k - 3) + a4 * math.comb(n - 4, k - 4)
                                  + a5 * math.comb(n - 5, k - 5))
                            if ck < 0 or ck > math.comb(n, k):
                                ok = False
                                break
                        if ok:
                            cnt += 1
                            m = eval_int_parseval_margin(n, 5, [0, n, a2, a3, a4, a5])
                            if max_m is None or m > max_m:
                                max_m = m
                            if m >= 0:
                                surv += 1
        return cnt, surv, max_m

    cnt_15_5, surv_15_5, max_m_15_5 = enum_d5(15, (-106, -105), (277, 284), (-320, -307), (121, 128))
    assert cnt_15_5 == 8 and surv_15_5 == 0 and max_m_15_5 == -70  # -70 / 1024 = -35/512!

    cnt_14_5, surv_14_5, max_m_14_5 = enum_d5(14, (-98, -91), (222, 262), (-295, -226), (81, 118))
    assert cnt_14_5 == 247 and surv_14_5 == 29 and max_m_14_5 == 28  # +28 / 1024 = +7/256!

    return {
        "10_4": {"profiles": cnt_10_4, "survivors": surv_10_4, "max_margin_scaled": max_m_10_4, "scale": 256},
        "15_5": {"profiles": cnt_15_5, "survivors": surv_15_5, "max_margin_scaled": max_m_15_5, "scale": 1024},
        "14_5": {"profiles": cnt_14_5, "survivors": surv_14_5, "max_margin_scaled": max_m_14_5, "scale": 1024},
    }


def audit_zero_float_ast(filepath: str) -> tuple:
    """AST-audit a Python file to guarantee zero float literals, zero float() calls, zero float imports."""
    with open(filepath, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=filepath)

    float_literals = 0
    float_calls = 0
    banned_imports = []
    banned_modules = {"numpy", "scipy", "mpmath", "decimal", "cmath", "statistics"}
    banned_math_attrs = {"exp", "log", "log2", "log10", "sin", "cos", "tan", "sqrt", "lgamma", "gamma", "erf"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                if node.func.value.id == "math" and node.func.attr in banned_math_attrs:
                    banned_imports.append(f"math.{node.func.attr}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_modules:
                    banned_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in banned_modules:
                    banned_imports.append(node.module)

    return (float_literals, float_calls, banned_imports)


def main() -> None:
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "c37_exact_q_certs_d4_d24.json")
    ast_res = audit_zero_float_ast(os.path.abspath(__file__))
    assert ast_res == (0, 0, []), f"AST audit failed: {ast_res}"
    sharp = verify_sharpness_witnesses()
    certs = verify_all_certificates(cert_path)
    pruning = verify_exact_layer_pruning_d4_d5()
    print(f"AST audit: {ast_res} [PASS]")
    print(f"Sharpness witnesses verified: {len(sharp)}/3 (NAE_3 margin=0, Kushilevitz margin=0) [PASS]")
    print(f"Exact-Q Lagrange-Farkas certificates verified: {len(certs)}/21 (d=4..24, bs(d=19..24) < d^2/2) [PASS]")
    print(f"Exact integer layer pruning verified: (10,4)->0/1, (15,5)->0/8, (14,5)->29/247 [PASS]")


if __name__ == "__main__":
    main()
