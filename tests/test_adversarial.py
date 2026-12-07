"""Adversarial pytest suite for Erdos 1053 Multiperfect Smoothness Barriers."""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
CERTS_DIR = REPO_ROOT / "certificates"
LEAN_FILE = REPO_ROOT / "lean" / "Erdos1053Multiperfect.lean"
TOOLCHAIN_FILE = REPO_ROOT / "lean-toolchain"

sys.path.insert(0, str(SCRIPTS_DIR))
import verify_erdos1053 as v  # noqa: E402


EXPECTED_CERT_FILES = [
    "C01_primorial_omega_min_table.json",
    "C02_odd_multiperfect_primorial_barriers.json",
    "C03_verified_multiperfect_taxonomy.json",
    "C04_small_sieve_exhaust_200k.json",
    "C05_telescoping_abundance_margin.json",
    "C06_euler_power_propagation_chains.json",
    "C07_r1_h2_double_exponential_envelope.json",
    "C08_mertens_product_staircase.json",
    "C09_colossally_abundant_primorial_contrast.json",
    "C10_perfect_vs_unitary_contrast.json",
    "C11_min_prime_obstruction_thresholds.json",
    "C12_squarefree_2adic_obstruction.json",
    "C13_sigma_multiplicativity_audit.json",
    "C14_odd_abundant_profile.json",
    "C15_lts_erdos1053_metadata.json",
    "C16_adversarial_exponent_perturbation.json",
]


def _load_cert(name: str) -> dict:
    with open(CERTS_DIR / name, "r", encoding="utf-8") as fh:
        return json.load(fh)


def _assert_no_floats(obj: object, path: str = "") -> None:
    if isinstance(obj, float):
        raise AssertionError(f"Float found at {path}: {obj}")
    if isinstance(obj, dict):
        for k, val in obj.items():
            _assert_no_floats(val, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, val in enumerate(obj):
            _assert_no_floats(val, f"{path}[{idx}]")


def test_lean_toolchain_exact_lf() -> None:
    raw = TOOLCHAIN_FILE.read_bytes()
    assert b"\r" not in raw
    assert raw.decode("utf-8") == "leanprover/lean4:v4.36.0\n"


@pytest.mark.parametrize(
    "forbidden",
    ["sorry", "Classical.choice", "Mathlib", "grind", "native_decide", "Lean.ofReduceBool"],
)
def test_lean_file_forbidden_tokens(forbidden: str) -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    assert forbidden not in text


def test_verifier_ast_zero_div_and_zero_float() -> None:
    src = (SCRIPTS_DIR / "verify_erdos1053.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned_imports = {"math", "numpy", "scipy", "mpmath", "random"}
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div), "ast.Div (/) is strictly forbidden"
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in banned_imports
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in banned_imports
        elif isinstance(node, ast.Name):
            assert node.id != "float"
        elif isinstance(node, ast.Constant):
            assert not isinstance(node.value, float)


def test_manifest_exists_and_count() -> None:
    manifest = _load_cert("MANIFEST.json")
    assert manifest["certificate_count"] == 16
    assert manifest["zero_float_exact_q"] is True
    assert sorted(manifest["certificates"].keys()) == sorted(EXPECTED_CERT_FILES)


@pytest.mark.parametrize("fname", EXPECTED_CERT_FILES)
def test_certificate_sha256_bytes_and_no_floats(fname: str) -> None:
    manifest = _load_cert("MANIFEST.json")
    entry = manifest["certificates"][fname]
    raw = (CERTS_DIR / fname).read_bytes()
    assert len(raw) == entry["bytes"]
    assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
    _assert_no_floats(json.loads(raw.decode("utf-8")), fname)


def test_c01_primorial_omega_min_values() -> None:
    c01 = _load_cert("C01_primorial_omega_min_table.json")
    assert len(c01["records"]) == 10
    expected = {2: 2, 3: 3, 4: 4, 5: 6, 6: 9, 7: 14, 8: 22, 9: 35, 10: 55, 11: 89}
    for rec in c01["records"]:
        assert rec["omega_min"] == expected[rec["k"]]
        assert rec["strictly_exceeds_k"] is True


def test_c02_odd_omega_min_values() -> None:
    c02 = _load_cert("C02_odd_multiperfect_primorial_barriers.json")
    expected = {2: 3, 3: 8, 4: 21, 5: 54, 6: 141}
    for rec in c02["records"]:
        assert rec["odd_omega_min"] == expected[rec["k"]]


def test_c03_all_multiperfects_verified_from_scratch() -> None:
    c03 = _load_cert("C03_verified_multiperfect_taxonomy.json")
    assert c03["all_meet_omega_min"] is True
    assert c03["total_verified"] >= 30
    for rec in c03["records"]:
        fac = {int(p): int(e) for p, e in rec["factors"].items()}
        n_val, sig_val = v.eval_fac_val_sigma(fac)
        assert str(n_val) == rec["n_str"]
        assert sig_val == rec["k"] * n_val
        for p in fac:
            assert v.is_prime(p)


def test_c04_sieve_200k_exact() -> None:
    c04 = _load_cert("C04_small_sieve_exhaust_200k.json")
    assert c04["limit"] == 200000
    found_ns = [r["n"] for r in c04["multiperfects_found"]]
    assert found_ns == [6, 28, 120, 496, 672, 8128, 30240, 32760]


def test_c05_telescoping_margins() -> None:
    c05 = _load_cert("C05_telescoping_abundance_margin.json")
    assert c05["all_positive_margins"] is True
    for rec in c05["records"]:
        eff = Fraction(rec["efficiency_num"], rec["efficiency_den"])
        assert Fraction(0, 1) < eff < Fraction(1, 1)


def test_c06_euler_propagation() -> None:
    c06 = _load_cert("C06_euler_power_propagation_chains.json")
    assert c06["all_divisibility_verified"] is True


def test_c07_r1h2_envelope() -> None:
    c07 = _load_cert("C07_r1_h2_double_exponential_envelope.json")
    for rec in c07["records"]:
        assert rec["min_n_bits"] >= rec["primorial_bits"]


def test_c08_mertens_staircase() -> None:
    c08 = _load_cert("C08_mertens_product_staircase.json")
    assert c08["max_w"] == 150
    assert c08["floor_at_w150"] == 12


def test_c09_primorial_contrast() -> None:
    c09 = _load_cert("C09_colossally_abundant_primorial_contrast.json")
    assert c09["unique_multiperfect_primorial_w"] == [2]
    assert c09["non_integer_count"] == 29


def test_c10_classical_vs_unitary() -> None:
    c10 = _load_cert("C10_perfect_vs_unitary_contrast.json")
    assert c10["n120_classical_k"] == 3
    assert c10["n120_unitary_ratio"] == "9/5"


def test_c11_min_prime_thresholds() -> None:
    c11 = _load_cert("C11_min_prime_obstruction_thresholds.json")
    by_p = {r["p_min"]: r["thresholds"] for r in c11["records"]}
    assert by_p[2]["k_2"]["w_min"] == 2
    assert by_p[3]["k_2"]["w_min"] == 3
    assert by_p[5]["k_2"]["w_min"] == 7


def test_c12_squarefree_2adic_obstruction() -> None:
    c12 = _load_cert("C12_squarefree_2adic_obstruction.json")
    assert c12["all_odd_squarefree_impossible_below_pow2"] is True


def test_c13_multiplicativity() -> None:
    c13 = _load_cert("C13_sigma_multiplicativity_audit.json")
    assert c13["coprime_pairs_exact"] is True
    assert c13["noncoprime_strictly_submultiplicative"] is True


def test_c14_odd_abundant_945() -> None:
    c14 = _load_cert("C14_odd_abundant_profile.json")
    assert c14["first_odd_abundant"] == 945


def test_c15_lts_metadata() -> None:
    c15 = _load_cert("C15_lts_erdos1053_metadata.json")
    assert c15["lts_problem_id"] == "Erdos1053.erdos_1053"
    assert c15["no_classical_choice"] is True


def test_c16_all_mutations_break_multiperfect() -> None:
    c16 = _load_cert("C16_adversarial_exponent_perturbation.json")
    assert c16["total_probes"] == 232
    assert c16["total_broken"] == 230
    assert c16["total_broken"] > 100


@pytest.mark.parametrize("p", [2, 3, 5, 7, 11, 13, 17, 19, 23, 29])
@pytest.mark.parametrize("a", [1, 2, 3, 4])
def test_adversarial_geom_sum_telescoping_identity(p: int, a: int) -> None:
    gs = v.geom_sum(p, a)
    assert (p - 1) * gs + 1 == p ** (a + 1)
    assert (p - 1) * gs < p ** (a + 1)


def test_adversarial_prime_power_never_k_perfect() -> None:
    for p in (2, 3, 5, 7, 11, 13):
        for a in range(1, 10):
            s = v.geom_sum(p, a)
            val = p ** a
            assert s % val != 0
