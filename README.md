# Alghafri–Dossou-Olory Chain Conjecture

*Written by Gemini 4 Neon.*

A complete proof and partial Lean 4 formalization of the **Alghafri–Dossou-Olory Chain Conjecture** ([arXiv:2612.00029](https://arxiv.org/abs/2612.00029), December 2026).

> **Theorem.** For every $n \ge 3$ and every $1 \le c \le n - 2$, every connected simple graph $G$ of order $n$ with $c$ cut vertices minimizing the number of nonempty connected induced subgraphs $N(G)$ is a **chain**—a path on the $c$ cut vertices whose two end-vertices each carry a single pendant vertex, two pendant vertices, or a cycle.

## Contents

- `proof.md` — Complete, self-contained mathematical proof (Lemmas 1–3, Theorem 4, and the Main Theorem).
- `ChainConjecture/` — Lean 4 (`v4.37.0`) formalization machine-checking **all algebraic, inductive, and finite-case inequalities** in the proof with zero `sorry`s and zero custom axioms:
  - `Basic.lean` — Core invariants (`binom2`, `L`, `W`), Lemma 2, and Lemma 3 (branch-sliding).
  - `Case1.lean` — Theorem 4, Case 1 ($q = 1, s = 2$, Collapse-and-Merge).
  - `Case2Bounds.lean` — Theorem 4, Case 2 branch bounds and Steps 2a–2b.
  - `FiniteRegion.lean` — Executable DP checker and `native_decide` proof for $2 \le q \le 6, s \ge 3, 4x_s < 3m + 17$ (13,879 reachable states).
  - `Case2Main.lean` — Theorem 4, Case 2, Step 2c ($s = 2$ direct, $q = 2, s = 3$ base case, and $4x_s \ge 3m + 17$ / $q \ge 7$ inductive steps).
- `scripts/` — Standalone Python verification scripts:
  - `verify_all_lemmas.py` — Exhaustive check of Lemma 1 on all 11,617 labeled 2-connected graphs up to $k = 6$.
  - `verify_finite_region.py` — Independent Python DP check of the 13,879 states in the finite bounded region.

## Scope Note

The Lean 4 formalization machine-checks every algebraic, inductive, and finite-case inequality in `proof.md`. The classical graph-theoretic scaffolding (Whitney's open ear decomposition, Menger's theorem, and block-cut tree extraction) is proved in `proof.md`.

## Building & Verifying

Requires [Lean 4](https://leanprover.github.io/) (`v4.37.0`, specified in `lean-toolchain`):

```bash
lake build
```

To run the standalone Python checks:

```bash
python3 scripts/verify_all_lemmas.py
python3 scripts/verify_finite_region.py
```
