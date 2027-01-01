# Erdős Problem #699: Global Unconditional Sub-Quadratic Counterexample Bound ($n^{15} < 125^{15} j^{29}$)

A standalone, pure-Mathlib, zero-`sorry`, zero-`native_decide` Lean `v4.36.0` formalization proving an **unconditional global sub-quadratic counterexample bound** for [Erdős Problem #699](https://www.erdosproblems.com/699) (Erdős and Szekeres, 1978; Guy, *Unsolved Problems in Number Theory*, B31), valid across **all** $1 \le i < j \le \lfloor n / 2 \rfloor$ with zero lower thresholds on $i$ or $j$.

> **Honest Scope:** The full Erdős Problem #699 conjecture remains **open** and is not claimed here. This repository proves the unconditional sub-quadratic threshold $125^{15} j^{29} \le n^{15}$ (equivalently, every counterexample satisfies $n^{15} < 125^{15} j^{29}$, exponent $29/15 = 1.9333\ldots < 2$) using only standard Mathlib primitives and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Main Theorem (`Challenge.lean` / `Solution.lean`)

The compared declaration matches `Erdos699.erdos_699` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/699.lean) word-for-word, adding the single hypothesis `125 ^ 15 * j ^ 29 ≤ n ^ 15` (directly paralleling `Erdos699.erdos_699.variants.of_sq_lt` with `j ^ 2 < n`):

```lean
namespace Erdos699

theorem erdos_699.variants.of_pow_29_le :
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      125 ^ 15 * j ^ 29 ≤ n ^ 15 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)

end Erdos699
```

### Relation to the Classical $n \le j^2$ Bound and Prior Formalizations

- **Breaking the 1978 global $j^2$ exponent:** By Erdős–Szekeres (1978) and Kummer's valuation bound, every prime $p < i$ contributes at most $p^{v_p(\binom{n}{i})} \le n$, yielding
  $$n^{i - \pi(i - 1)} < j^i, \qquad\text{i.e.}\qquad n < j^{\,i / (i - \pi(i - 1))}.$$
  Because $\pi(i - 1) / i \le 1/2$ for all $i \ge 3$ with equality **precisely** at $i \in \{4, 6, 8\}$, pure prime-counting stalls globally at the quadratic exponent $n \le j^2$ (formalized in [`Paulee314/erdos699-lean`](https://github.com/Paulee314/erdos699-lean), `PALOMAR-2026-10-27-000020`, and `Erdos699.erdos_699.variants.of_sq_lt`). Earlier Lean sub-power formalizations (`PALOMAR-2026-12-14-000063`) require lower thresholds such as $i \ge 256$ or $i \ge 2^{6b}$.
- **Removing all $i$-thresholds:** By resolving all three bottleneck indices $i \in \{4, 6, 8\}$ algebraically and arithmetically in pure Mathlib, this formalization lowers the unconditional global counterexample exponent across all $1 \le i < j \le \lfloor n / 2 \rfloor$ from $2$ to $29/15 = 1.9333\ldots$.
- **Explicit constant crossover:** Because the $i = 8$ branch carries the explicit constant $125^{15}$, the inequality $125^{15} j^{29} \le n^{15}$ strictly improves on $j^2 < n$ for all $j > 125^{15} \approx 2.84 \times 10^{31}$ (saving a factor $j^{1/15}/125 \to \infty$ as $j \to \infty$). For $j \le 125^{15}$, the classical quadratic threshold $j^2 < n$ (also proved internally as `Erdos699Track1.counterexample_lt_sq`) is smaller.

---

## Proof Architecture (`Erdos699Track1.lean`)

The standalone module `Erdos699Track1.lean` (4,026 lines, Lean 4 `module` system, minimal stock-Mathlib imports) proves `Erdos699Track1.erdos_699_of_pow_29_lt` via a five-stage DAG, establishing sharper branch bounds along the way:

| Stage | Lean Theorem (`Erdos699Track1.*`) | Result Proved |
|---|---|---|
| **L1** | `L1_outside_4_6_8` / `L1_outside_4_6_8_9` | Prime-counting + Kummer bound: $n^5 < j^9$ for all $i \notin \{4, 6, 8\}$ (and $n^4 < j^7$ for $i \notin \{4, 6, 8, 9\}$), using the 30-wheel argument (`wheel30Residues`, `numPrimesLt_wheel30`) for $i \ge 62$ and kernel-checked finite prime-table and count checks (`primesLt62`, `prime_lt62_mem`, `seven_mul_primesLt62_small` via `decide`) for $i < 62$, plus `counterexample_lt_sq` ($n < j^2$). |
| **L2** | `L2_smooth_allocation`, `L2_equation_E`, `L2_bound_zero_mem`, `L2_bound_last_not_mem` | Smooth-part allocation ($s_S \mid (i - 1)!$) and Kummer shift-gap factorization $M_t = \prod_{r < i} \gcd(M_t, j - r)$, eliminating $0 \in S$ and $i - 1 \notin S$ for composite even $i$. |
| **L3** | `L3_build` | Master congruence elimination ($k \equiv Q s_{S'} \pmod{c}$), positivity of the quotient $m$, quadratic parameterization of $n$, and $x = -1$ residue divisibilities. |
| **L4** | `L4_case_i4` | Exact $i = 4$ closure: $n^6 < 10^6 j^{11}$ (exponent $11/6 \approx 1.8333$) via $S = \{1, 3\}$ elimination, $S = \{2, 3\}$ integer quadratic discriminant analysis, and a self-contained proof of Levi ben Gerson's theorem ($\lvert 2^a - 3^b \rvert = 1 \Rightarrow \max(2^a, 3^b) < 40$). |
| **L5** | `L5_case_i6` / `L5_case_i8` | Uniform $i = 6$ ($n^{11} < 33^{11} j^{21}$, exponent $21/11 \approx 1.9091$) and $i = 8$ ($n^{15} < 125^{15} j^{29}$, exponent $29/15 \approx 1.9333$) closure via pure-$\mathbb{N}$ power-sum/Bernoulli bounds and $p_0 = i - 1 \in \{5, 7\}$ divisibility on degenerate zero branches ($A_0 = 0$, $A_1 = 0$); in the $A_1 = 0$ branches (`L5_zero_A1`), the divisibility argument reduces $m = u = 1$ ($b^2 \mid 120$ with $5 \mid (1 + b)b^2$, forcing $b < 11$, at $i = 6$; and $b^3 \mid 5040$ with $7 \mid (1 + b)b^3$, forcing $b < 18$, at $i = 8$) to bounded finite checks discharged by Lean's `decide`. |
| **Main** | `counterexample_pow_15_lt` / `erdos_699_of_pow_29_lt` | Global stitch across $i = 4$, $i = 6$, $i = 8$, and $i \notin \{4, 6, 8\}$ into $n^{15} < 125^{15} j^{29}$ and `Erdos699.erdos_699.variants.of_pow_29_le`. |

---

## Repository Files

| File | Purpose |
|---|---|
| `Challenge.lean` | Short auditable statement module (only Mathlib `Nat.Choose`, `Nat.GCD`, `Nat.Prime` imports; deliberate `sorry` placeholder for Palomar Comparator). |
| `Solution.lean` | Proved statement module exporting `Erdos699.erdos_699.variants.of_pow_29_le` without importing `Challenge.lean`. |
| `Erdos699Track1.lean` | Complete standalone Lean `v4.36.0` `module` proof (zero `sorry`, zero `native_decide`, zero custom axioms). |
| `AxiomAudit.lean` | `#print axioms` audit on `Erdos699.erdos_699.variants.of_pow_29_le` and all headline lemmas. |
| `comparator.json` | Palomar Comparator configuration for `Erdos699.erdos_699.variants.of_pow_29_le`. |
| `formalization.yaml` | Structured `v0.4` metadata, provenance, literature references, and AI disclosure. |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Pinned Lean `v4.36.0` + Mathlib `v4.36.0` build environment. |
| `LICENSE` | Apache License 2.0. |

---

## Reproducing the Verification

Requires [elan](https://github.com/leanprover/elan) (which reads `lean-toolchain` = `leanprover/lean4:v4.36.0`):

```bash
lake exe cache get
lake build Erdos699Track1 Solution AxiomAudit
lake build Challenge
lake env lean AxiomAudit.lean
```

Every audited declaration in `AxiomAudit.lean` reports only standard Lean axioms: `[propext, Classical.choice, Quot.sound]`.

---

## Authorship, AI Disclosure, and License

- **Author & Maintainer:** Chris Hunt (`CoderofTheWest`).
- **AI Disclosure:** The proof strategy, Lean 4 formalization, and verification scripts were developed by Chris Hunt with AI assistance (Google Antigravity / Gemini). Every theorem in `Erdos699Track1.lean` and `Solution.lean` is checked directly by the Lean `v4.36.0` kernel without `sorry`, `native_decide`, or non-standard axioms. No independent human mathematician has peer-reviewed the proof yet.
- **License:** Apache-2.0 (see [`LICENSE`](LICENSE)).
