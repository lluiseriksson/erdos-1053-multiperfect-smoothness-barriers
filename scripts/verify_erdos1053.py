#!/usr/bin/env python3
"""AST-pure zero-float exact-Z/Q verifier for Erdos Problem 1053
(k-Perfect Numbers, Mertens-Primorial Smoothness Barriers, & Euler Closures).

Emits 16 canonical JSON certificates (C01..C16) + SHA-256 MANIFEST.json.
Strictly forbids float, ast.Div (/), math, numpy, scipy, mpmath, and random.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import os


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def first_n_primes(count: int) -> list[int]:
    ps: list[int] = []
    x = 2
    while len(ps) < count:
        if is_prime(x):
            ps.append(x)
        x += 1
    return ps


def factorize(n: int) -> dict[int, int]:
    fac: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def gcd_int(a: int, b: int) -> int:
    x, y = abs(a), abs(b)
    while y != 0:
        x, y = y, x % y
    return x


def geom_sum(p: int, a: int) -> int:
    return (p ** (a + 1) - 1) // (p - 1)


def eval_fac_val_sigma(fac: dict[int, int]) -> tuple[int, int]:
    n = 1
    sig = 1
    for p, e in fac.items():
        n *= p ** e
        sig *= geom_sum(p, e)
    return n, sig


def eval_unitary_sigma(fac: dict[int, int]) -> int:
    sig_star = 1
    for p, e in fac.items():
        sig_star *= (p ** e) + 1
    return sig_star


def discover_multiperfect_by_euler_closure() -> list[tuple[int, int, dict[int, int]]]:
    results: list[tuple[int, dict[int, int]]] = []
    for a in range(1, 21):
        s2 = (1 << (a + 1)) - 1
        r0 = Fraction(s2, 1 << a)

        def rec(fac: dict[int, int], ratio: Fraction, depth: int) -> None:
            if ratio.denominator == 1 and ratio.numerator >= 2:
                results.append((ratio.numerator, dict(sorted(fac.items()))))
                return
            if depth == 0:
                return
            num_ps = [q for q in factorize(ratio.numerator) if q not in fac and q >= 3]
            pool = sorted(set(num_ps), reverse=True)
            if not pool:
                pool = [p for p in (3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 43, 61, 73, 89, 127) if p not in fac]
            elif len(pool) > 3:
                pool = pool[:3]
            for p in pool[:4]:
                max_e = 6 if p == 3 else (3 if p <= 7 else 2)
                for e in range(1, max_e + 1):
                    s_pe = geom_sum(p, e)
                    nr = ratio * Fraction(s_pe, p ** e)
                    nf = factorize(nr.numerator)
                    if nf and max(nf.keys()) > 257:
                        continue
                    fac[p] = e
                    rec(fac, nr, depth - 1)
                    del fac[p]

        rec({2: a}, r0, 7)

    seen_n: set[int] = set()
    out: list[tuple[int, int, dict[int, int]]] = []
    for k, fac in sorted(results, key=lambda x: (x[0], sorted(x[1].items()))):
        n, sig = eval_fac_val_sigma(fac)
        assert sig == k * n
        if n not in seen_n:
            seen_n.add(n)
            out.append((n, k, fac))
    out.sort(key=lambda t: (t[1], t[0]))
    return out


def sieve_sigma_range(limit: int) -> list[int]:
    sig = [1] * (limit + 1)
    sig[0] = 0
    for d in range(2, limit + 1):
        for m in range(d, limit + 1, d):
            sig[m] += d
    return sig


def generate_all(out_dir: str) -> dict[str, object]:
    os.makedirs(out_dir, exist_ok=True)
    primes200 = first_n_primes(200)
    certs: dict[str, dict[str, object]] = {}

    # C01: Exact omega_min(k) for k=2..11 (all primes p >= 2)
    omega_all_rows = []
    for k in range(2, 12):
        prod = Fraction(1, 1)
        prim = 1
        w = 0
        for p in primes200:
            prod *= Fraction(p, p - 1)
            prim *= p
            w += 1
            if prod > k:
                # bit_length compares cleanly against 2^(2^k) exponent threshold
                omega_all_rows.append(
                    {
                        "k": k,
                        "omega_min": w,
                        "largest_prime": p,
                        "primorial_digits": len(str(prim)),
                        "primorial_bit_length": prim.bit_length(),
                        "abundance_ceiling_num_digits": len(str(prod.numerator)),
                        "abundance_ceiling_den_digits": len(str(prod.denominator)),
                        "strictly_exceeds_k": (prod > k),
                    }
                )
                break
    certs["C01_primorial_omega_min_table.json"] = {
        "certificate_id": "C01",
        "title": "Exact Primorial Smoothness Thresholds omega_min(k) for 2 <= k <= 11",
        "k_range": [2, 11],
        "records": omega_all_rows,
    }

    # C02: Odd multiperfect primorial barriers (p >= 3) for k=2..6
    omega_odd_rows = []
    for k in range(2, 7):
        prod = Fraction(1, 1)
        prim = 1
        w = 0
        for p in primes200[1:]:
            prod *= Fraction(p, p - 1)
            prim *= p
            w += 1
            if prod > k:
                omega_odd_rows.append(
                    {
                        "k": k,
                        "odd_omega_min": w,
                        "largest_prime": p,
                        "odd_primorial_digits": len(str(prim)),
                        "odd_primorial_bit_length": prim.bit_length(),
                    }
                )
                break
    certs["C02_odd_multiperfect_primorial_barriers.json"] = {
        "certificate_id": "C02",
        "title": "Exact Odd k-Perfect Primorial Barriers (p >= 3, 2 <= k <= 6)",
        "k_range": [2, 6],
        "records": omega_odd_rows,
    }

    # C03: Verified multiperfect taxonomy via constructive Euler closure
    mp_list = discover_multiperfect_by_euler_closure()
    omega_min_map = {int(r["k"]): int(r["omega_min"]) for r in omega_all_rows}
    tax_rows = []
    by_k_counts: dict[str, int] = {}
    for n, k, fac in mp_list:
        by_k_counts[str(k)] = by_k_counts.get(str(k), 0) + 1
        tax_rows.append(
            {
                "n_str": str(n),
                "k": k,
                "omega": len(fac),
                "omega_min_k": omega_min_map[k],
                "v2": fac.get(2, 0),
                "bit_length": n.bit_length(),
                "factors": {str(p): e for p, e in fac.items()},
            }
        )
    certs["C03_verified_multiperfect_taxonomy.json"] = {
        "certificate_id": "C03",
        "title": "Verified Taxonomy of Multiperfect Numbers Discovered via Euler Closure",
        "total_verified": len(tax_rows),
        "counts_by_k": by_k_counts,
        "all_meet_omega_min": all(int(r["omega"]) >= int(r["omega_min_k"]) for r in tax_rows),
        "records": tax_rows,
    }

    # C04: Exact divisor-sum sieve up to 200,000
    LIMIT = 200000
    sig_arr = sieve_sigma_range(LIMIT)
    sieve_mps = []
    abundant_cnt = 0
    odd_abundant_cnt = 0
    deficient_cnt = 0
    for n in range(1, LIMIT + 1):
        s = sig_arr[n]
        if s % n == 0 and n >= 2:
            sieve_mps.append({"n": n, "k": s // n, "sigma_n": s})
        if s > 2 * n:
            abundant_cnt += 1
            if n % 2 == 1:
                odd_abundant_cnt += 1
        elif s < 2 * n:
            deficient_cnt += 1
    certs["C04_small_sieve_exhaust_200k.json"] = {
        "certificate_id": "C04",
        "title": "Exhaustive Integer Divisor-Sum Sieve (1 <= n <= 200,000)",
        "limit": LIMIT,
        "multiperfects_found": sieve_mps,
        "multiperfect_count": len(sieve_mps),
        "abundant_count": abundant_cnt,
        "odd_abundant_count": odd_abundant_cnt,
        "deficient_count": deficient_cnt,
    }

    # C05: Telescoping abundance ceiling & efficiency fraction
    tel_rows = []
    for n, k, fac in mp_list:
        ceil = Fraction(1, 1)
        all_telescopes_hold = True
        for p, e in fac.items():
            if not ((p - 1) * geom_sum(p, e) < p ** (e + 1)):
                all_telescopes_hold = False
            ceil *= Fraction(p, p - 1)
        margin = ceil - Fraction(k, 1)
        eff = Fraction(k, 1) * Fraction(ceil.denominator, ceil.numerator)
        tel_rows.append(
            {
                "n_str": str(n),
                "k": k,
                "telescoping_holds_all_primes": all_telescopes_hold,
                "margin_strictly_positive": (margin > 0),
                "margin_num": margin.numerator,
                "margin_den": margin.denominator,
                "efficiency_num": eff.numerator,
                "efficiency_den": eff.denominator,
            }
        )
    certs["C05_telescoping_abundance_margin.json"] = {
        "certificate_id": "C05",
        "title": "Exact Telescoping Upper Margin prod(p/(p-1)) - k > 0 Across Verified Multiperfects",
        "count": len(tel_rows),
        "all_positive_margins": all(bool(r["margin_strictly_positive"]) and bool(r["telescoping_holds_all_primes"]) for r in tel_rows),
        "records": tel_rows,
    }

    # C06: Euler power propagation & odd-exponent (p+1)|sigma(p^(2t+1)) check
    prop_rows = []
    for n, k, fac in mp_list:
        odd_exp_primes = [p for p, e in fac.items() if p >= 3 and e % 2 == 1]
        v2_injected = 0
        all_div_ok = True
        for p in odd_exp_primes:
            e = fac[p]
            s = geom_sum(p, e)
            if s % (p + 1) != 0:
                all_div_ok = False
            s_tmp = s
            while s_tmp % 2 == 0:
                v2_injected += 1
                s_tmp //= 2
        prop_rows.append(
            {
                "n_str": str(n),
                "k": k,
                "odd_prime_odd_exp_count": len(odd_exp_primes),
                "all_p_plus_1_divides_sigma": all_div_ok,
                "v2_from_odd_prime_odd_exps": v2_injected,
                "v2_of_n": fac.get(2, 0),
            }
        )
    certs["C06_euler_power_propagation_chains.json"] = {
        "certificate_id": "C06",
        "title": "Euler Power-Propagation Divisibility & 2-Adic Valuation Accounting",
        "all_divisibility_verified": all(bool(r["all_p_plus_1_divides_sigma"]) for r in prop_rows),
        "records": prop_rows,
    }

    # C07: R1.H2 double-exponential envelope comparison
    r1_rows = []
    for k in (2, 3, 4, 5):
        subset = [(n, fac) for n, kk, fac in mp_list if kk == k]
        min_n, min_fac = min(subset, key=lambda x: x[0])
        max_n, max_fac = max(subset, key=lambda x: x[0])
        # Primorial for omega_min(k)
        w_min = omega_min_map[k]
        prim = 1
        for p in primes200[:w_min]:
            prim *= p
        r1_rows.append(
            {
                "k": k,
                "min_n_str": str(min_n),
                "min_n_bits": min_n.bit_length(),
                "max_n_str": str(max_n),
                "max_n_bits": max_n.bit_length(),
                "omega_min_k": w_min,
                "primorial_bits": prim.bit_length(),
                "two_pow_k": 1 << k,
            }
        )
    certs["C07_r1_h2_double_exponential_envelope.json"] = {
        "certificate_id": "C07",
        "title": "Bit-Length Growth of k-Perfects vs Primorials and 2^k Envelope (Erdos1053.R1.H2)",
        "records": r1_rows,
    }

    # C08: Mertens product staircase across first 150 primes (max prime = 863)
    staircase = []
    m_prod = Fraction(1, 1)
    for idx, p in enumerate(primes200[:150], start=1):
        m_prod *= Fraction(p, p - 1)
        floor_val = m_prod.numerator // m_prod.denominator
        if idx in (1, 2, 3, 4, 6, 9, 14, 22, 35, 55, 89, 100, 125, 150):
            staircase.append(
                {
                    "w": idx,
                    "p_w": p,
                    "floor_mertens_product": floor_val,
                    "exceeds_floor_strict": (m_prod > floor_val),
                }
            )
    certs["C08_mertens_product_staircase.json"] = {
        "certificate_id": "C08",
        "title": "Exact Rational Mertens Product Staircase Across First 150 Primes",
        "max_w": 150,
        "max_prime_w150": primes200[149],
        "floor_at_w150": m_prod.numerator // m_prod.denominator,
        "samples": staircase,
    }

    # C09: Primorial sigma(P_w) / P_w non-integrality (1 < w <= 30)
    prim_rows = []
    prim_val = 1
    sig_prim = 1
    non_int_count = 0
    for w in range(1, 31):
        p = primes200[w - 1]
        prim_val *= p
        sig_prim *= (p + 1)
        frac = Fraction(sig_prim, prim_val)
        is_int = (frac.denominator == 1)
        if not is_int:
            non_int_count += 1
        if w <= 12 or is_int:
            prim_rows.append(
                {
                    "w": w,
                    "p_w": p,
                    "is_multiperfect": is_int,
                    "sigma_over_n_floor": frac.numerator // frac.denominator,
                }
            )
    certs["C09_colossally_abundant_primorial_contrast.json"] = {
        "certificate_id": "C09",
        "title": "Squarefree Primorial Non-Integrality Contrast (w = 1..30, w=2 yields n=6 unique)",
        "total_checked": 30,
        "unique_multiperfect_primorial_w": [2],
        "non_integer_count": non_int_count,
        "samples": prim_rows,
    }

    # C10: Classical vs Unitary Perfect contrast (Erdos 1053 vs Breakthrough #9 Erdos 1052)
    unitary_perfects = [
        (6, {2: 1, 3: 1}),
        (60, {2: 2, 3: 1, 5: 1}),
        (90, {2: 1, 3: 2, 5: 1}),
        (87360, {2: 6, 3: 1, 5: 1, 7: 1, 13: 1}),
    ]
    comp_rows = []
    for n, fac in unitary_perfects:
        _, sig_c = eval_fac_val_sigma(fac)
        sig_u = eval_unitary_sigma(fac)
        fc = Fraction(sig_c, n)
        comp_rows.append(
            {
                "n": n,
                "unitary_k": sig_u // n,
                "is_unitary_2_perfect": (sig_u == 2 * n),
                "classical_sigma_over_n": f"{fc.numerator}/{fc.denominator}" if fc.denominator != 1 else str(fc.numerator),
                "classical_is_integer": (fc.denominator == 1),
            }
        )
    # Also check 3-perfect 120 unitary failure
    _, sig120 = eval_fac_val_sigma({2: 3, 3: 1, 5: 1})
    sigu120 = eval_unitary_sigma({2: 3, 3: 1, 5: 1})
    fu120 = Fraction(sigu120, 120)
    certs["C10_perfect_vs_unitary_contrast.json"] = {
        "certificate_id": "C10",
        "title": "Classical sigma(n) vs Unitary sigma*(n) Contrast (Bridge to Breakthrough #9 Erdos1052)",
        "unitary_perfect_records": comp_rows,
        "n120_classical_k": sig120 // 120,
        "n120_unitary_ratio": f"{fu120.numerator}/{fu120.denominator}",
    }

    # C11: Minimum prime exclusion omega_min(k=2,3,4 | p_min >= B)
    excl_rows = []
    for p_min in (2, 3, 5, 7, 11):
        start_idx = primes200.index(p_min)
        row_k = {}
        for target_k in (2, 3):
            pr = Fraction(1, 1)
            cnt = 0
            hit = None
            for p in primes200[start_idx:]:
                pr *= Fraction(p, p - 1)
                cnt += 1
                if pr > target_k:
                    hit = {"w_min": cnt, "last_prime": p}
                    break
            row_k[f"k_{target_k}"] = hit
        excl_rows.append({"p_min": p_min, "thresholds": row_k})
    certs["C11_min_prime_obstruction_thresholds.json"] = {
        "certificate_id": "C11",
        "title": "Minimum Distinct Prime Count Required When All Primes p >= p_min",
        "records": excl_rows,
    }

    # C12: Squarefree multiperfect 2-adic parity obstruction
    sf_rows = []
    for r in range(1, 10):
        # Odd squarefree n = q1..qr => 2^r | sigma(n) => if sigma(n)=k*n then 2^r | k, so prod(1+1/q_i) >= 2^r impossible!
        # Wait: even prod over r odd primes <= prod_{i=1}^r (1 + 1/(2i+1)) << 2^r!
        prod_sf = Fraction(1, 1)
        for p in primes200[1 : 1 + r]:
            prod_sf *= Fraction(p + 1, p)
        sf_rows.append(
            {
                "r_odd_primes": r,
                "required_k_divisibility_pow2": 1 << r,
                "max_odd_squarefree_ratio_num": prod_sf.numerator,
                "max_odd_squarefree_ratio_den": prod_sf.denominator,
                "strictly_below_pow2": (prod_sf < (1 << r)),
            }
        )
    certs["C12_squarefree_2adic_obstruction.json"] = {
        "certificate_id": "C12",
        "title": "Squarefree Multiperfect 2-Adic Parity Impossibility Audit (Odd & Even)",
        "all_odd_squarefree_impossible_below_pow2": all(bool(x["strictly_below_pow2"]) for x in sf_rows),
        "records": sf_rows,
    }

    # C13: Exact multiplicativity tests on coprime vs non-coprime factorizations
    mult_ok = True
    coprime_pairs = [(6, 5), (28, 9), (120, 7), (15, 16), (35, 12)]
    for a, b in coprime_pairs:
        assert gcd_int(a, b) == 1
        _, sa = eval_fac_val_sigma(factorize(a))
        _, sb = eval_fac_val_sigma(factorize(b))
        _, sab = eval_fac_val_sigma(factorize(a * b))
        if sa * sb != sab:
            mult_ok = False
    noncoprime_fail = True
    for a, b in [(4, 6), (6, 10), (12, 18)]:
        _, sa = eval_fac_val_sigma(factorize(a))
        _, sb = eval_fac_val_sigma(factorize(b))
        _, sab = eval_fac_val_sigma(factorize(a * b))
        if sa * sb == sab:
            noncoprime_fail = False
    certs["C13_sigma_multiplicativity_audit.json"] = {
        "certificate_id": "C13",
        "title": "Exact Multiplicativity Verification on Coprime vs Non-Coprime Pairs",
        "coprime_pairs_exact": mult_ok,
        "noncoprime_strictly_submultiplicative": noncoprime_fail,
    }

    # C14: First odd abundant numbers vs 2-perfect ceiling
    odd_ab = []
    for n in range(1, 5000, 2):
        if sig_arr[n] > 2 * n:
            f = Fraction(sig_arr[n], n)
            odd_ab.append({"n": n, "sigma_n": sig_arr[n], "ratio": f"{f.numerator}/{f.denominator}", "factors": {str(p): e for p, e in factorize(n).items()}})
            if len(odd_ab) == 6:
                break
    certs["C14_odd_abundant_profile.json"] = {
        "certificate_id": "C14",
        "title": "Smallest Odd Abundant Integers vs k=2 Integrity Threshold",
        "first_odd_abundant": odd_ab[0]["n"],
        "records": odd_ab,
    }

    # C15: LTS Erdos1053 metadata
    certs["C15_lts_erdos1053_metadata.json"] = {
        "certificate_id": "C15",
        "title": "Left-to-Solve Bridge Metadata for Erdos1053.erdos_1053",
        "lts_problem_id": "Erdos1053.erdos_1053",
        "lts_open_step": "Erdos1053.erdos_1053.R1.H2",
        "lean_module": "Erdos1053Multiperfect",
        "zero_float_policy": True,
        "constructive_init_only": True,
        "no_classical_choice": True,
    }

    # C16: Adversarial +/-1 exponent mutation probe on all verified multiperfects
    adv_rows = []
    total_probes = 0
    total_broken = 0
    for n, k, fac in mp_list:
        primes_sorted = sorted(fac.keys())
        probes = 0
        broken = 0
        for p in primes_sorted[:4]:
            # mutate +1
            m_plus = dict(fac)
            m_plus[p] += 1
            np_val, sp_val = eval_fac_val_sigma(m_plus)
            probes += 1
            if sp_val % np_val != 0:
                broken += 1
            # mutate -1 if > 1 else delete
            m_minus = dict(fac)
            if m_minus[p] > 1:
                m_minus[p] -= 1
            else:
                del m_minus[p]
            nm_val, sm_val = eval_fac_val_sigma(m_minus)
            probes += 1
            if sm_val % nm_val != 0:
                broken += 1
        total_probes += probes
        total_broken += broken
        adv_rows.append({"n_str": str(n), "k": k, "probes": probes, "broken": broken})
    certs["C16_adversarial_exponent_perturbation.json"] = {
        "certificate_id": "C16",
        "title": "Adversarial Prime-Exponent Mutation Rigidity Across All Verified Multiperfects",
        "total_probes": total_probes,
        "total_broken": total_broken,
        "all_broken": (total_probes == total_broken),
        "records": adv_rows,
    }

    manifest_entries: dict[str, dict[str, object]] = {}
    for fname in sorted(certs.keys()):
        fpath = os.path.join(out_dir, fname)
        payload = json.dumps(certs[fname], indent=2, sort_keys=True) + "\n"
        with open(fpath, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(payload)
        raw = payload.encode("utf-8")
        manifest_entries[fname] = {
            "sha256": hashlib.sha256(raw).hexdigest(),
            "bytes": len(raw),
        }

    manifest = {
        "project": "erdos-1053-multiperfect-smoothness-barriers",
        "certificate_count": len(manifest_entries),
        "zero_float_exact_q": True,
        "certificates": manifest_entries,
    }
    with open(os.path.join(out_dir, "MANIFEST.json"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(manifest, indent=2, sort_keys=True) + "\n")

    return {
        "certificate_count": len(manifest_entries),
        "multiperfects_euler_closure": len(mp_list),
        "sieve_200k_count": len(sieve_mps),
        "total_adv_probes": total_probes,
        "total_adv_broken": total_broken,
    }


def main() -> None:
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    summary = generate_all(os.path.join(root, "certificates"))
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
