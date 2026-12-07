#!/usr/bin/env python3
"""Generate 3 publication-quality 300-DPI figures from certificates/*.json."""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

REPO_ROOT = Path(__file__).resolve().parent.parent
CERTS = REPO_ROOT / "certificates"
FIGS = REPO_ROOT / "figures"


def load_cert(name: str) -> dict:
    with open(CERTS / name, "r", encoding="utf-8") as fh:
        return json.load(fh)


def setup_style() -> None:
    plt.rcParams.update(
        {
            "font.size": 10,
            "axes.titlesize": 11,
            "axes.labelsize": 10,
            "xtick.labelsize": 9,
            "ytick.labelsize": 9,
            "legend.fontsize": 8.4,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "figure.dpi": 300,
        }
    )


def make_fig1() -> None:
    c01 = load_cert("C01_primorial_omega_min_table.json")
    c02 = load_cert("C02_odd_multiperfect_primorial_barriers.json")
    c08 = load_cert("C08_mertens_product_staircase.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.4))

    ks_all = [r["k"] for r in c01["records"]]
    w_all = [r["omega_min"] for r in c01["records"]]
    ks_odd = [r["k"] for r in c02["records"]]
    w_odd = [r["odd_omega_min"] for r in c02["records"]]

    ax1.semilogy(ks_all, w_all, "o-", color="#1f4e78", linewidth=1.8, label="All k-perfect (p_1 = 2)")
    ax1.semilogy(ks_odd, w_odd, "s--", color="#c0392b", linewidth=1.8, label="Odd k-perfect (p_1 = 3)")
    for k, w in zip(ks_odd, w_odd):
        ax1.text(k, w * 1.18, str(w), ha="center", fontsize=8, color="#922b21")
    for k, w in zip(ks_all, w_all):
        if k in (2, 4, 6, 8, 10, 11):
            ax1.text(k, w * 0.72, str(w), ha="center", fontsize=8, color="#154360")
    ax1.set_xticks(ks_all)
    ax1.set_ylim(1.2, 240)
    ax1.set_title("A. Minimum Prime Factors omega_min(k) (Log Scale)")
    ax1.set_xlabel("Multiplicity k = sigma(n)/n")
    ax1.set_ylabel("Minimum distinct primes omega(n)")
    ax1.legend(loc="upper left", frameon=False)
    ax1.grid(alpha=0.25, linewidth=0.5)

    samples = c08["samples"]
    ws = [s["w"] for s in samples]
    fls = [s["floor_mertens_product"] for s in samples]
    ax2.step(ws, fls, where="post", color="#2471a3", linewidth=1.8, label="floor(prod_{i=1..w} p_i/(p_i-1))")
    ax2.scatter(ws, fls, color="#2471a3", s=32, zorder=4)
    ax2.set_title("B. Exact Mertens Product Staircase (1 <= w <= 150 Primes)")
    ax2.set_xlabel("Number of smallest primes w")
    ax2.set_ylabel("Integer floor of abundance ceiling")
    ax2.legend(loc="upper left", frameon=False)
    ax2.grid(alpha=0.25, linewidth=0.5)

    fig.tight_layout(pad=1.6)
    fig.savefig(FIGS / "fig1_primorial_omega_and_mertens_staircase.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    c03 = load_cert("C03_verified_multiperfect_taxonomy.json")
    c05 = load_cert("C05_telescoping_abundance_margin.json")
    c07 = load_cert("C07_r1_h2_double_exponential_envelope.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.4))

    recs3 = c03["records"]
    ks3 = [r["k"] for r in recs3]
    bits3 = [r["bit_length"] for r in recs3]
    ax1.scatter(ks3, bits3, color="#1f4e78", alpha=0.82, s=46, label="Verified multiperfects (n bit_length)")

    recs7 = c07["records"]
    ks7 = [r["k"] for r in recs7]
    prim_b = [r["primorial_bits"] for r in recs7]
    pow2k = [r["two_pow_k"] for r in recs7]
    ax1.plot(ks7, prim_b, "s--", color="#27ae60", linewidth=1.6, label="Minimum primorial p_w# bits")
    ax1.plot(ks7, pow2k, "^:", color="#c0392b", linewidth=1.6, label="2^k threshold (Erdos1053.R1.H2)")
    ax1.set_xticks([2, 3, 4, 5])
    ax1.set_title("A. Multiperfect Bit-Length vs Primorial & 2^k Threshold")
    ax1.set_xlabel("Multiplicity k")
    ax1.set_ylabel("Bit length ceil(log2 n)")
    ax1.legend(loc="upper left", frameon=False)
    ax1.grid(alpha=0.25, linewidth=0.5)

    recs5 = c05["records"]
    effs = [r["efficiency_num"] / r["efficiency_den"] for r in recs5]
    v2s = [r["v2"] for r in recs3]
    scatter = ax2.scatter(v2s, effs, c=ks3, cmap="viridis", s=55, edgecolors="#222222", linewidths=0.5)
    cbar = fig.colorbar(scatter, ax=ax2)
    cbar.set_label("Multiplicity k")
    cbar.set_ticks([2, 3, 4, 5])
    ax2.set_title("B. Telescoping Efficiency vs 2-Adic Valuation v_2(n)")
    ax2.set_xlabel("2-adic valuation v_2(n)")
    ax2.set_ylabel("k / prod_{p|n} p/(p-1)")
    ax2.grid(alpha=0.25, linewidth=0.5)

    fig.tight_layout(pad=1.6)
    fig.savefig(FIGS / "fig2_multiperfect_scaling_and_r1h2_envelope.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    c11 = load_cert("C11_min_prime_obstruction_thresholds.json")
    c12 = load_cert("C12_squarefree_2adic_obstruction.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.4))

    recs12 = c12["records"]
    rs = [r["r_odd_primes"] for r in recs12]
    req_pow2 = [r["required_k_divisibility_pow2"] for r in recs12]
    max_rat = [r["max_odd_squarefree_ratio_num"] / r["max_odd_squarefree_ratio_den"] for r in recs12]
    ax1.semilogy(rs, req_pow2, "o-", color="#c0392b", linewidth=1.8, label="Required 2^r divisibility ceiling")
    ax1.semilogy(rs, max_rat, "s-", color="#2471a3", linewidth=1.8, label="Max odd squarefree prod(1+1/q_i)")
    ax1.fill_between(rs, max_rat, req_pow2, color="#f5b7b1", alpha=0.32, label="Forbidden parity gap")
    ax1.set_xticks(rs)
    ax1.set_title("A. Odd Squarefree 2-Adic Parity Impossibility Gap")
    ax1.set_xlabel("Number of distinct odd primes r")
    ax1.set_ylabel("Ratio / required divisor (log scale)")
    ax1.legend(loc="upper left", frameon=False)
    ax1.grid(alpha=0.25, linewidth=0.5)

    recs11 = c11["records"]
    pmins = [r["p_min"] for r in recs11]
    k2_w = [r["thresholds"]["k_2"]["w_min"] for r in recs11]
    k3_raw = [r["thresholds"]["k_3"]["w_min"] if r["thresholds"]["k_3"] is not None else None for r in recs11]
    x = list(range(len(pmins)))
    w = 0.36
    b1 = ax2.bar([i - w / 2 for i in x], k2_w, width=w, color="#27ae60", label="Target k = 2")
    k3_idx = [i for i, v in enumerate(k3_raw) if v is not None]
    k3_vals = [v for v in k3_raw if v is not None]
    b2 = ax2.bar([i + w / 2 for i in k3_idx], k3_vals, width=w, color="#1f4e78", label="Target k = 3")
    for bar, val in zip(b1, k2_w):
        ax2.text(bar.get_x() + bar.get_width() / 2, val + 1.8, str(val), ha="center", fontsize=8)
    for bar, val in zip(b2, k3_vals):
        ax2.text(bar.get_x() + bar.get_width() / 2, val + 1.8, str(val), ha="center", fontsize=8)
    for i, v in enumerate(k3_raw):
        if v is None:
            ax2.bar([i + w / 2], [150], width=w, color="none", edgecolor="#1f4e78", linestyle="--", hatch="//")
            ax2.text(i + w / 2, 152.5, ">150", ha="center", fontsize=8, color="#1f4e78", fontweight="bold")
    ax2.set_xticks(x)
    ax2.set_xticklabels([f"p >= {p}" for p in pmins])
    ax2.set_ylim(0, max(k3_vals + [155]) + 22)
    ax2.set_title("B. Minimum Distinct Primes Under Small-Prime Exclusion")
    ax2.set_ylabel("Minimum omega(n) needed")
    ax2.legend(loc="upper left", frameon=False)
    ax2.grid(axis="y", alpha=0.25, linewidth=0.5)

    fig.tight_layout(pad=1.6)
    fig.savefig(FIGS / "fig3_exponent_lattice_and_parity_obstructions.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    FIGS.mkdir(parents=True, exist_ok=True)
    setup_style()
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures cleanly.")


if __name__ == "__main__":
    main()
