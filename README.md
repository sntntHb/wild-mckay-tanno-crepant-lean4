# ARXM-30115: Necessary Condition for Crepant Resolutions of Wild $\mathbb{Z}/p^n\mathbb{Z}$-Quotient Varieties (Lean 4)

[![unsolved-science PR](https://img.shields.io/badge/unsolved--science-PR%20%234716-blue)](https://github.com/Okidoki9903/unsolved-science/pull/4716)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24990834.svg)](https://doi.org/10.5281/zenodo.24990834)
[![Verify Lean 4](https://github.com/sntntHb/wild-mckay-tanno-crepant-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/wild-mckay-tanno-crepant-lean4/actions/workflows/verify.yml)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) formalization and complete affirmative resolution of **Problem 4.4** from Takehiko Yasuda, *Open problems in the wild McKay correspondence and related fields* ([arXiv:2107.07073v1](https://arxiv.org/abs/2107.07073v1), `source/McKay_Proceedings-4.tex` lines 486–493; *Adv. Stud. Pure Math.* 88, 2023).

> **Note on Scope:** Problem 7.3 (`source/McKay_Proceedings-4.tex` line 681, comparing the two definitions of the $w$-function) is excluded from this repository.

## Problem Statement (Problem 4.4)

> Is there a necessary condition expressed by using Tanno's invariants $D_V^{(0)}, D_V^{(1)}, \dots, D_V^{(n-1)}$ for the existence of a crepant resolution of $\mathbb{A}^d / (\mathbb{Z}/p^n\mathbb{Z})$ over $k$?

## Summary of Results (Answer: YES — $S_V^{(n-1)} = p$)

For every prime $p \ge 2$, every $n \ge 1$, and every faithful pseudo-reflection-free linear $\mathbb{Z}/p^n\mathbb{Z}$-representation $V = \bigoplus_\alpha V_{d_\alpha}$ ($1 \le d_\alpha \le p^n$):

1. **Universal Base $p$ Digit Monotonicity & Convergence Collapse (`S_rep_antitone`, `tanno_convergence_collapse`):**
   An explicit digit-swap involution proves $S_V^{(0)} \ge S_V^{(1)} \ge \dots \ge S_V^{(n-1)}$, collapsing all $n$ convergence inequalities of Tanno (`arXiv:2101.06971`, Theorem 1.1) to the single highest-level condition $S_V^{(n-1)} \ge p$.
2. **Exact Discrepancy Trichotomy (`main_discrepancy_trichotomy`):**
   - $S_V^{(n-1)} < p$: infinitely many $H_1$-strata satisfy $v \le \dim$ (motivic integral diverges; not log-terminal).
   - $S_V^{(n-1)} = p$: every nontrivial stratum ($1 \le k \le n$) has $v \ge \dim + 1$, every higher-step stratum ($k \ge 2$) has $v \ge \dim + 2$, and $H_1$ at $u_0 = p - 1$ attains $v = \dim + 1$, giving $\mathrm{discrep}(X) = 0$.
   - $S_V^{(n-1)} > p$: every nontrivial stratum has $v \ge \dim + 2$, giving $\mathrm{discrep}(X) \ge 1$ (terminal).
3. **Necessary Condition for Crepant Resolutions (`crepant_resolution_necessary_condition`):**
   Existence of a crepant resolution forces $\mathrm{discrep}(X) = 0$, hence

   $$S_V^{(n-1)} = p \iff A_V^{(n-1)} = p \iff B_V^{(n-1)} = p^n,$$

   generalizing Yasuda's condition $D_V = p$ from $n = 1$ to all $n \ge 1$.
4. **Sharpness (`z4_same_tanno_invariants`, `z4_V4_not_polynomial_motive`):**
   For $p = 2, n = 2$, $V_4$ and $V_3 \oplus V_3$ have identical Tanno invariants $(S_V^{(0)}, S_V^{(1)}) = (2, 2)$, yet $\mathcal{M}_{\mathrm{st}}(\mathbb{A}^4 / (\mathbb{Z}/4\mathbb{Z})) = \mathbb{L}^3(\mathbb{L}^2 + 2\mathbb{L} + 3)/(\mathbb{L} + 1)$ has a non-cancelling pole at $\mathbb{L} = -1$, so $\mathbb{A}^4 / (\mathbb{Z}/4\mathbb{Z})$ has no crepant resolution.

## Exported Theorems (`TannoCrepantNecessary.lean`)

All 15 exported theorems reside in [TannoCrepantNecessary.lean](TannoCrepantNecessary.lean) (1,957 lines, `Init`-only, standard axioms `[propext, Classical.choice, Quot.sound]` / `[propext, Quot.sound]` / `[]` only):

- `WildMcKayTanno.S_block_step_le`, `WildMcKayTanno.S_rep_antitone`, `WildMcKayTanno.S_block_top_le_tri`
- `WildMcKayTanno.N_val_mod_injective`, `WildMcKayTanno.pk_mul_v_rep_ge`, `WildMcKayTanno.connected_higher_step_bound`
- `WildMcKayTanno.step_one_divergence`, `WildMcKayTanno.step_one_canonical_bound`, `WildMcKayTanno.step_one_canonical_exact`, `WildMcKayTanno.step_one_terminal_bound`
- `WildMcKayTanno.main_discrepancy_trichotomy`, `WildMcKayTanno.crepant_resolution_necessary_condition`, `WildMcKayTanno.tanno_convergence_collapse`
- `WildMcKayTanno.z4_same_tanno_invariants`, `WildMcKayTanno.z4_V4_not_polynomial_motive`

See [REPORT.md](REPORT.md) for the complete proofs and prior-art audit.

## Verification

```bash
lean TannoCrepantNecessary.lean
python3 verify_all.py
```
