# Breaking the 0.45 Barrier on Erdős Problem #791 and Sharp Joint-Jensen Fourier–Bochner Upper Bounds for Finite Additive $h$-Bases

[![CI](https://github.com/lluiseriksson/erdos791-fourier-bochner-hbases/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/erdos791-fourier-bochner-hbases/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete machine-verified companion repository (standalone choice-free Lean 4.36.0 + AST-audited zero-float exact scaled-integer continuum verifier + 300-DPI figures + LaTeX paper) proving six new exact rational upper bounds on finite additive $h$-bases, including the first proof breaking the 89-year $0.45$ barrier on **Erdős Problem #791**.

## Main Certified Theorems

| Regime | $h$ | Cert. Terms | Exact $t_{\mathrm{cert}}$ | $\limsup n/k^h \le$ | $\liminf g_h^h/n \ge$ | Reduction vs. $1/h!$ | Prior Record |
|---|---:|---:|---|---|---|---|---|
| **Unrestricted (Erdős #791)** | $2$ | $7+10$ | $1121/1250$ | **$1121/2500 = 0.4484$** | **$2.230151\dots$** | $-10.32\%$ | $0.45504$ (Alzahrani 2016), $0.4585$ (Yu 2015) |
| **Restricted ($A \subseteq [0, n/2]$)** | $2$ | $6+5$ | $4109/5000$ | **$4109/10000 = 0.4109$** | **$2.433682\dots$** | $-17.82\%$ | $0.419822$ (Yu 2009), $0.424346$ (MPR 1969) |
| Unrestricted | $3$ | $8+7$ | $1821/2000$ | **$607/4000 = 0.151750$** | **$6.589785\dots$** | $-8.95\%$ | $1/6 = 0.166667$ |
| Restricted ($A \subseteq [0, n/3]$) | $3$ | $3+4$ | $92/125$ | **$46/375 \approx 0.122667$** | **$8.152173\dots$** | $-26.40\%$ | $1/6 = 0.166667$ |
| Unrestricted | $4$ | $7+7$ | $1843/2000$ | **$1843/48000 \approx 0.038396$** | **$26.044492\dots$** | $-7.85\%$ | $1/24 = 0.041667$ |
| Restricted ($A \subseteq [0, n/4]$) | $4$ | $2+5$ | $79/125$ | **$79/3000 \approx 0.026333$** | **$37.974683\dots$** | $-36.80\%$ | $1/24 = 0.041667$ |

Every asymptotic bound is derived directly at finite $n$ (requiring no weak-* compactness) and yields an explicit threshold $N_0$ beyond which $|A|^h > (h!/t_{\mathrm{cert}})(n + 1)$ holds strictly with no $o(n)$ loss.

## Verification Layers

### 1. Choice-Free `Init`-Only Lean 4.36.0 (`lean/`, 59 theorems)
Zero external dependencies (no Mathlib), compiled under `-DwarningAsError=true`, with **0 `sorryAx`**, **0 `Classical.choice`**, and **0 `Lean.ofReduceBool`**:
```bash
cd lean
lake build
lake env lean AuditAxioms.lean
```

### 2. Independent `mpmath.iv` (30-dps) Wide-Margin Continuum Verifier (`scripts/verify_mpmath_iv.py`)
Uses the established directed-rounding interval library `mpmath.iv` at 30 decimal digits (100-bit precision) to certify wide strict margins (`>= +5.01e-5` / `<= -5.01e-5` for Erdős #791 in 583/364 leaves; `>= +7.02e-5` / `<= -7.08e-5` for restricted $h=2$ in 394/186 leaves; explicit finite-$n$ thresholds $N_0 \le 7.89 \times 10^{10}$ and $N_0^* \le 2.46 \times 10^{10}$):
```bash
python scripts/verify_mpmath_iv.py
```

### 3. AST-Audited Zero-Float Continuum Verifier (`scripts/verify_additive_bases.py`)
Self-audits its own Python AST (`float_literals = 0`, `float_calls = 0`, `ast_div_nodes = 0`) and proves $F(u) > 0$ on $[0, u_{\max}]$ and $G_t(y) < 0$ on $[0, y_{\max}]$ across all six exact certificates in scaled integer arithmetic ($S = 10^{15}$, $12{,}322$ exact assertions):
```bash
python scripts/verify_additive_bases.py
pytest -v tests/test_verify.py
```

## Repository Structure

- `data/rational_certificates.json` — All 6 exact rational certificates (frequencies, weights, complex phases, Young tangents $\rho_j$, concave chords $\mu_k$).
- `data/verification_report.json` — Reproducible continuum verification audit report (SHA-256 checksummed).
- `scripts/verify_additive_bases.py` — AST-audited zero-float continuum interval-arithmetic verifier.
- `scripts/generate_figures.py` — Publication-grade 300-DPI figure generator.
- `tests/test_verify.py` — Adversarial & regression `pytest` suite (including corrupted-certificate rejection).
- `lean/` — Standalone `Init`-only Lean 4.36.0 library (`BochnerAndJensenAlgebra`, `FiniteNCounting`, `RationalEnclosures`, `CertificatePhases`, `AuditAxioms`).
- `figures/` — Publication PDF/PNG figures.
- `paper/` — Complete self-contained LaTeX source (`paper.tex`) and compiled PDF (`paper.pdf`).

## License

MIT License — see [LICENSE](LICENSE).
