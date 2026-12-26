/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Chris Hunt.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adaptation notice: the statement below is `Erdos699.erdos_699` from
google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/699.lean`
(commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`), with the single extra hypothesis
`125 ^ 15 * j ^ 29 ≤ n ^ 15`.
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Erdos699Track1

/-!
# Erdős Problem #699: Global Unconditional Sub-Quadratic Exponent (Proved Statement)

The declaration below has the exact same name and type as in `Challenge.lean` (which this module
does not import). The complete, sorry-free, pure-Mathlib proof is
`Erdos699Track1.erdos_699_of_pow_29_lt` in `Erdos699Track1.lean`.
-/

@[expose] public section

namespace Erdos699

/--
Erdős Problem #699 holds unconditionally whenever $125^{15} j^{29} \le n^{15}$; equivalently,
every counterexample $(n, i, j)$ with $1 \le i < j \le \lfloor n / 2 \rfloor$ satisfies
$n^{15} < 125^{15} j^{29}$ (improving the global counterexample exponent from $2$ to $29/15$
across all $i$, with zero lower threshold on $i$ or $j$).
-/
theorem erdos_699.variants.of_pow_29_le :
    ∀ n i j : ℕ,
      1 ≤ i →
      i < j →
      j ≤ n / 2 →
      125 ^ 15 * j ^ 29 ≤ n ^ 15 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) :=
  Erdos699Track1.erdos_699_of_pow_29_lt

end Erdos699
