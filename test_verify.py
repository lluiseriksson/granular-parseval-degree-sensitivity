"""Pytest suite for zero-float exact-Q verification of Mission #9."""

import os
from fractions import Fraction
import verify_zero_float as vzf


HERE = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(HERE, "c37_exact_q_certs_d4_d24.json")


def test_ast_zero_float():
    res = vzf.audit_zero_float_ast(os.path.abspath(vzf.__file__))
    assert res == (0, 0, [])


def test_sharpness_nae3_and_kushilevitz():
    out = vzf.verify_sharpness_witnesses()
    assert len(out) == 3
    assert out[0]["name"] == "NAE_3" and out[0]["margin"] == "0"
    assert out[1]["name"] == "Kushilevitz" and out[1]["margin"] == "0"
    assert out[2]["name"] == "NAE_3_comp_NAE_3" and Fraction(out[2]["margin"]) > 0


def test_all_21_lagrange_certificates_d4_to_d24():
    res = vzf.verify_all_certificates(CERT_PATH)
    assert len(res) == 21
    by_d = {r["d"]: r for r in res}
    assert by_d[4]["bound"] == 9 and by_d[4]["margin"] == "5/128"
    assert by_d[5]["bound"] == 14
    assert by_d[6]["bound"] == 20
    assert by_d[7]["bound"] == 26
    assert by_d[8]["bound"] == 33
    assert by_d[18]["bound"] == 162
    assert by_d[19]["bound"] == 180
    assert by_d[20]["bound"] == 198
    assert by_d[24]["bound"] == 283


def test_exact_layer_pruning():
    res = vzf.verify_exact_layer_pruning_d4_d5()
    assert res["10_4"]["profiles"] == 1 and res["10_4"]["survivors"] == 0
    assert res["15_5"]["profiles"] == 8 and res["15_5"]["survivors"] == 0
    assert res["14_5"]["profiles"] == 247 and res["14_5"]["survivors"] == 29


def test_negative_control_rejects_corrupted_cert():
    import json
    with open(CERT_PATH, "r", encoding="utf-8") as f:
        certs = json.load(f)
    bad = json.loads(json.dumps(certs[0]))
    bad["weights"]["1"][0] -= 1000  # break identity / margin
    try:
        vzf.verify_single_lagrange_certificate(bad)
        assert False, "Corrupted certificate should have been rejected"
    except AssertionError:
        pass
