# Erdős Problem 1053: Constructive Multiperfect Smoothness Barriers & Exact-$\mathbb{Q}$ Certificates

> **Targeted `Left-to-Solve` Artifact:** `Erdos1053.erdos_1053` — open sub-goal `Erdos1053.erdos_1053.R1.H2` (`∀ C ≥ 1, ∃ N, ∀ n ≥ N, σ(n) = k·n ⇒ 2^(2^(C·k)) ≤ n`), bridged to Breakthrough #9 ([`erdos-1052-unitary-abundant-kernels`](https://github.com/lluiseriksson/erdos-1052-unitary-abundant-kernels)).

## Overview

This repository provides a **purely constructive, `Init`-only Lean 4.36.0 formalization** (`-DwarningAsError=true`, **0 `sorryAx`**, **0 `Classical.choice`**, **0 `Mathlib`**, **0 `native_decide`**) paired with a **zero-float, zero-division exact integer/rational (`Z`/`Q`) Python verifier** producing **16 SHA-256-indexed JSON certificates (`C01–C16`)**, **82 adversarial `pytest` checks**, **3 publication-grade figures**, and a compiled LaTeX monograph (`paper/main.pdf`).

## Key Verified Results

1. **Constructive Cross-Multiplied Primorial Obstruction (`Erdos1053Multiperfect.lean`):**
   - `abundance_nonempty_strict_bound` and `k_perfect_primorial_obstruction` prove constructively in `Nat` that any factorized $k$-perfect integer $n = \prod_i p_i^{a_i}$ satisfies the strict integer barrier
     $$k \prod_{p \mid n} (p - 1) < \prod_{p \mid n} p.$$
   - `no_prime_power_k_perfect` proves $\omega(n) \ge 2$ for every $k \ge 2$; `two_primes_never_3_perfect` proves $\omega(n) \ge 3$ for every $k \ge 3$; and `odd_two_primes_never_k_perfect` proves $\omega(n) \ge 3$ for every odd $k$-perfect integer ($k \ge 2$).
   - `geomSum_odd_exp_factor` proves $\sigma(p^{2t+1}) = (p+1)\cdot \mathrm{evenBlockSum}\ p\ t$, driving exact 2-adic parity propagation $(p+1) \mid \sigma(n)$.
2. **Exact Primorial Smoothness Thresholds (`C01`, `C02`, `C08`):**
   - Even/general $\omega_{\min}(k)$ for $k = 2,\dots,11$: **`[2, 3, 4, 6, 9, 14, 22, 35, 55, 89]`** (at $k=11$, largest prime `461`, required primorial has **191 decimal digits / 632 bits**).
   - Odd $k$-perfect ($p \ge 3$) $\omega_{\min}^{\mathrm{odd}}(k)$ for $k = 2,\dots,6$: **`[3, 8, 21, 54, 141]`** (at $k=6$, largest prime `821`, odd primorial has **339 decimal digits / 1,124 bits**).
   - Mertens ceiling staircase across the first 150 primes ($p_{150} = 863$): $\lfloor \prod_{i=1}^{150} \frac{p_i}{p_i - 1}\rfloor = 12$.
3. **Zero-Float Verified Multiperfect Taxonomy & Adversarial Auditing (`C03–C16`):**
   - **33** factorized multiperfects verified ($k=2..5$: counts `7, 6, 14, 6`), exhaustive sieve over $1 \le n \le 200{,}000$ (`8` multiperfects, `49,481` abundant, `391` odd abundant), and **230 / 232** single-exponent ($\pm 1$) adversarial perturbations breaking exact $k$-perfectness.

## Repository Structure

```text
erdos-1053-multiperfect-smoothness-barriers/
├── lean/
│   └── Erdos1053Multiperfect.lean      # Init-only constructive Lean 4.36.0 proofs (0 Classical.choice)
├── scripts/
│   ├── verify_erdos1053.py             # Zero-float / zero-div exact Z/Q verifier -> C01..C16
│   └── generate_figures.py             # Matplotlib 300-DPI plots from certificates/*.json
├── certificates/
│   ├── MANIFEST.json                   # SHA-256 digests & exact byte sizes (16 certificates)
│   └── C01_...json .. C16_...json
├── tests/
│   └── test_adversarial.py             # 82 adversarial + AST-purity + Lean-token tests
├── figures/
│   ├── fig1_primorial_omega_and_mertens_staircase.png
│   ├── fig2_multiperfect_scaling_and_r1h2_envelope.png
│   └── fig3_exponent_lattice_and_parity_obstructions.png
├── paper/
│   ├── main.tex
│   └── main.pdf
├── lean-toolchain                      # leanprover/lean4:v4.36.0
└── lakefile.lean
```

## Reproducing All Checks

```bash
# 1. Build Lean 4.36.0 module with warnings as errors
lake build

# 2. Regenerate all 16 SHA-256 certificates in exact rational arithmetic
python3 scripts/verify_erdos1053.py

# 3. Run all 82 adversarial & purity checks
pytest -v tests/test_adversarial.py

# 4. Generate figures
python3 scripts/generate_figures.py
```
