import copy
import json
import os
import sys
from fractions import Fraction
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import verify_additive_bases as vab


def test_ast_zero_float_clean():
    report = vab.audit_zero_float_ast(os.path.join(ROOT, "scripts", "verify_additive_bases.py"))
    assert report == {"float_literals": 0, "float_calls": 0, "ast_div_nodes": 0}


def test_pi_and_trig_enclosures():
    # pi in (3.141592653589792, 3.141592653589794)
    assert vab.PI_IV[0] < vab.PI_IV[1]
    assert vab.PI_IV[1] - vab.PI_IV[0] <= 2
    # cos(0) == 1, sin(0) == 0
    c0, s0 = vab.cos_sin_iv((0, 0))
    assert c0[0] <= vab.S <= c0[1]
    assert s0[0] <= 0 <= s0[1]
    # cos(pi) == -1, sin(pi) == 0
    cp, sp = vab.cos_sin_iv(vab.PI_IV)
    assert cp[0] <= -vab.S <= cp[1]
    assert sp[0] <= 0 <= sp[1]
    # cos(pi/3) == 1/2
    th3 = vab.iv_scale_pos_frac(Fraction(1, 3), vab.PI_IV)
    c3, _ = vab.cos_sin_iv(th3)
    assert c3[0] <= vab.S // 2 <= c3[1]


def test_unrestricted_h2_erdos791_world_record():
    with open(os.path.join(ROOT, "data", "rational_certificates.json"), "r", encoding="utf-8") as fh:
        certs = json.load(fh)
    res = vab.verify_single_certificate(certs["unres_h2"])
    assert Fraction(res["n_over_kh_upper"]) == Fraction(1121, 2500)
    assert Fraction(res["n_over_kh_upper"]) < Fraction(9, 20)
    assert Fraction(res["n_over_kh_upper"]) < Fraction(45504, 100000)
    assert Fraction(res["c_lower"]) == Fraction(2500, 1121)
    assert res["F_min_scaled_1e15"] > 0
    assert res["G_max_scaled_1e15"] < 0


def test_restricted_h2_world_record():
    with open(os.path.join(ROOT, "data", "rational_certificates.json"), "r", encoding="utf-8") as fh:
        certs = json.load(fh)
    res = vab.verify_single_certificate(certs["res_h2"])
    assert Fraction(res["n_over_kh_upper"]) == Fraction(4109, 10000)
    assert Fraction(res["n_over_kh_upper"]) < Fraction(424346, 1000000)
    assert Fraction(res["c_lower"]) == Fraction(10000, 4109)
    assert res["F_min_scaled_1e15"] > 0
    assert res["G_max_scaled_1e15"] < 0


def test_higher_order_h3_and_h4_certificates():
    with open(os.path.join(ROOT, "data", "rational_certificates.json"), "r", encoding="utf-8") as fh:
        certs = json.load(fh)
    r3u = vab.verify_single_certificate(certs["unres_h3"])
    r3r = vab.verify_single_certificate(certs["res_h3"])
    r4u = vab.verify_single_certificate(certs["unres_h4"])
    r4r = vab.verify_single_certificate(certs["res_h4"])
    assert Fraction(r3u["n_over_kh_upper"]) == Fraction(607, 4000)
    assert Fraction(r3r["n_over_kh_upper"]) == Fraction(46, 375)
    assert Fraction(r4u["n_over_kh_upper"]) == Fraction(1843, 48000)
    assert Fraction(r4r["n_over_kh_upper"]) == Fraction(79, 3000)


def test_adversarial_rejection_of_corrupted_certificates():
    with open(os.path.join(ROOT, "data", "rational_certificates.json"), "r", encoding="utf-8") as fh:
        certs = json.load(fh)
    # 1. Corrupt phase norm (violate p^2 + q^2 <= w^2) -> MUST raise AssertionError!
    bad_phase = copy.deepcopy(certs["res_h2"])
    bad_phase["a_minus"][0]["p"] = str(Fraction(bad_phase["a_minus"][0]["weight"]) + Fraction(1, 1000))
    with pytest.raises(AssertionError):
        vab.verify_single_certificate(bad_phase)

    # 2. Shift a0 down by 0.01 (violates F(u) > 0) -> MUST raise AssertionError!
    bad_f = copy.deepcopy(certs["res_h2"])
    bad_f["a0"] = str(Fraction(bad_f["a0"]) - Fraction(1, 100))
    with pytest.raises(AssertionError):
        vab.verify_single_certificate(bad_f, max_depth=8)

    # 3. Shift a0 up by 0.01 (violates G_t(y) < 0) -> MUST raise AssertionError!
    bad_g = copy.deepcopy(certs["res_h2"])
    bad_g["a0"] = str(Fraction(bad_g["a0"]) + Fraction(1, 100))
    with pytest.raises(AssertionError):
        vab.verify_single_certificate(bad_g, max_depth=8)


def test_finite_n_discrete_identities():
    checks = vab.verify_finite_n_discrete_identities()
    assert checks >= 90
