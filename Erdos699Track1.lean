/-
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
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #699 — Global Unconditional Sub-Quadratic Exponent (`n^15 < 125^15 * j^29`)

Standalone, pure-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4.36.0 proof of:
```
∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → 125 ^ 15 * j ^ 29 ≤ n ^ 15 →
  ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)
```
following the 5-lemma DAG:
- **L1**: 30-wheel prime counting + Kummer bound (`n^5 < j^9` outside `{4, 6, 8}`, `n^4 < j^7` outside `{4, 6, 8, 9}`).
- **L2**: Smooth-part allocation (`s_S ∣ (i - 1)!`) + Kummer shift-gap factorization.
- **L3**: Master congruence elimination + quadratic parameterization + `x = -1` residue laws.
- **L4**: Exact `i = 4` closure (`n^6 < 10^6 * j^11`) via quadratic discriminant + Levi ben Gerson.
- **L5**: Uniform `i = 6` (`n^11 < 33^11 * j^21`) and `i = 8` (`n^15 < 125^15 * j^29`) closure via `p_0 = i - 1` valuation.
-/

namespace Erdos699Track1

/-! ## Section: L1_Outside468.lean -/

/-- A counterexample triple `(n, i, j)` to Erdős Problem #699:
`1 ≤ i < j ≤ n / 2` with no prime `p ≥ i` dividing `Nat.gcd (n.choose i) (n.choose j)`. -/
@[expose] public def IsCounterexample (n i j : ℕ) : Prop :=
  1 ≤ i ∧ i < j ∧ j ≤ n / 2 ∧
  ∀ p : ℕ, p.Prime → i ≤ p → ¬ (p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j))

lemma descFactorial_eq_prod_range (n k : ℕ) :
    n.descFactorial k = ∏ t ∈ Finset.range k, (n - t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, mul_comm, ih]

lemma choose_le_gcd_mul_choose {n i j : ℕ} (h1 : i ≤ j) (h2 : j ≤ n) :
    Nat.choose n i ≤ Nat.gcd (Nat.choose n i) (Nat.choose n j) * Nat.choose j i := by
  set g := Nat.gcd (Nat.choose n i) (Nat.choose n j)
  have hni : 0 < Nat.choose n i := Nat.choose_pos (le_trans h1 h2)
  have hji : 0 < Nat.choose j i := Nat.choose_pos h1
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hni
  set a := Nat.choose n i / g
  set b := Nat.choose n j / g
  have ha : g * a = Nat.choose n i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : g * b = Nat.choose n j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have hmul : Nat.choose n j * Nat.choose j i = Nat.choose n i * Nat.choose (n - i) (j - i) :=
    Nat.choose_mul h1
  have hmul' : g * (b * Nat.choose j i) = g * (a * Nat.choose (n - i) (j - i)) := by
    calc g * (b * Nat.choose j i)
        = (g * b) * Nat.choose j i := by ring
      _ = Nat.choose n j * Nat.choose j i := by rw [hb]
      _ = Nat.choose n i * Nat.choose (n - i) (j - i) := hmul
      _ = (g * a) * Nat.choose (n - i) (j - i) := by rw [ha]
      _ = g * (a * Nat.choose (n - i) (j - i)) := by ring
  have hEq : b * Nat.choose j i = a * Nat.choose (n - i) (j - i) :=
    Nat.eq_of_mul_eq_mul_left hg hmul'
  have hdvd : a ∣ b * Nat.choose j i := ⟨Nat.choose (n - i) (j - i), hEq⟩
  have hdvd' : a ∣ Nat.choose j i := hcop.dvd_of_dvd_mul_left hdvd
  have hale : a ≤ Nat.choose j i := Nat.le_of_dvd hji hdvd'
  calc Nat.choose n i = g * a := ha.symm
    _ ≤ g * Nat.choose j i := Nat.mul_le_mul_left g hale

lemma choose_mul_pow_lt_choose_mul_pow {n i j : ℕ} (hi : 2 ≤ i) (hij : i < j) (hjn : j < n) :
    Nat.choose j i * n ^ i < Nat.choose n i * j ^ i := by
  have h1mem : (1 : ℕ) ∈ Finset.range i := Finset.mem_range.mpr (by omega)
  have hlt1 : (j - 1) * n < (n - 1) * j := by
    have h1 : 1 ≤ j := by omega
    have h2 : 1 ≤ n := by omega
    zify [h1, h2]
    nlinarith
  have hrest_le :
      ∏ t ∈ (Finset.range i).erase 1, ((j - t) * n) ≤
      ∏ t ∈ (Finset.range i).erase 1, ((n - t) * j) := by
    apply Finset.prod_le_prod
    intro t ht
    have hti : t < i := Finset.mem_range.mp (Finset.mem_of_mem_erase ht)
    have h1 : t ≤ j := by omega
    have h2 : t ≤ n := by omega
    zify [h1, h2]
    nlinarith
  have hrest_pos : 0 < ∏ t ∈ (Finset.range i).erase 1, ((n - t) * j) := by
    apply Nat.pos_of_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    have hti : t < i := Finset.mem_range.mp (Finset.mem_of_mem_erase ht)
    exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  have hprod : ∏ t ∈ Finset.range i, ((j - t) * n) < ∏ t ∈ Finset.range i, ((n - t) * j) := by
    rw [← Finset.mul_prod_erase _ _ h1mem, ← Finset.mul_prod_erase _ _ h1mem]
    calc (j - 1) * n * ∏ t ∈ (Finset.range i).erase 1, ((j - t) * n)
        ≤ (j - 1) * n * ∏ t ∈ (Finset.range i).erase 1, ((n - t) * j) :=
          Nat.mul_le_mul_left _ hrest_le
      _ < (n - 1) * j * ∏ t ∈ (Finset.range i).erase 1, ((n - t) * j) :=
          Nat.mul_lt_mul_of_pos_right hlt1 hrest_pos
  have hLHS : ∏ t ∈ Finset.range i, ((j - t) * n) = i.factorial * (Nat.choose j i * n ^ i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  have hRHS : ∏ t ∈ Finset.range i, ((n - t) * j) = i.factorial * (Nat.choose n i * j ^ i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  rw [hLHS, hRHS] at hprod
  exact Nat.lt_of_mul_lt_mul_left hprod

lemma pow_lt_gcd_mul_pow {n i j : ℕ} (hi : 2 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) :
    n ^ i < Nat.gcd (Nat.choose n i) (Nat.choose n j) * j ^ i := by
  have hjn_lt : j < n := by omega
  have h1 : Nat.choose j i * n ^ i < Nat.choose n i * j ^ i :=
    choose_mul_pow_lt_choose_mul_pow hi hij hjn_lt
  have h2 : Nat.choose n i ≤ Nat.gcd (Nat.choose n i) (Nat.choose n j) * Nat.choose j i :=
    choose_le_gcd_mul_choose (le_of_lt hij) (le_of_lt hjn_lt)
  have h3 : Nat.choose j i * n ^ i <
      Nat.choose j i * (Nat.gcd (Nat.choose n i) (Nat.choose n j) * j ^ i) := by
    calc Nat.choose j i * n ^ i
        < Nat.choose n i * j ^ i := h1
      _ ≤ (Nat.gcd (Nat.choose n i) (Nat.choose n j) * Nat.choose j i) * j ^ i :=
          Nat.mul_le_mul_right _ h2
      _ = Nat.choose j i * (Nat.gcd (Nat.choose n i) (Nat.choose n j) * j ^ i) := by ring
  exact Nat.lt_of_mul_lt_mul_left h3

lemma counterexample_three_le {n i j : ℕ} (h : IsCounterexample n i j) : 3 ≤ i := by
  rcases h with ⟨hi1, hij, hjn, hno⟩
  by_contra hlt
  push Not at hlt
  set g := Nat.gcd (Nat.choose n i) (Nat.choose n j)
  have hle : Nat.choose n i ≤ g * Nat.choose j i :=
    choose_le_gcd_mul_choose (le_of_lt hij) (by omega)
  have hg2 : 2 ≤ g := by
    interval_cases i
    · simp only [Nat.choose_one_right] at hle
      have h2j : 2 * j ≤ n := by omega
      nlinarith
    · have hlt2 : Nat.choose j 2 < Nat.choose n 2 := by
        have hjn' : j < n := by omega
        have hdj : 2 * Nat.choose j 2 = j * (j - 1) := by
          have := Nat.descFactorial_eq_factorial_mul_choose j 2
          rw [descFactorial_eq_prod_range] at this
          simpa [Finset.prod_range_succ, Nat.factorial] using this.symm
        have hdn : 2 * Nat.choose n 2 = n * (n - 1) := by
          have := Nat.descFactorial_eq_factorial_mul_choose n 2
          rw [descFactorial_eq_prod_range] at this
          simpa [Finset.prod_range_succ, Nat.factorial] using this.symm
        have h1 : 1 ≤ j := by omega
        have h2 : 1 ≤ n := by omega
        have : j * (j - 1) < n * (n - 1) := by zify [h1, h2]; nlinarith
        omega
      by_contra hg1
      have : g ≤ 1 := by omega
      nlinarith
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (by omega : g ≠ 1)
  have hip : i ≤ p := le_trans (by omega : i ≤ 2) hp.two_le
  exact hno p hp hip hpg

/-- Number of primes strictly less than `m` (equals `π(m - 1)` for `m ≥ 1`). -/
def numPrimesLt (m : ℕ) : ℕ :=
  ((Finset.range m).filter Nat.Prime).card

lemma gcd_le_pow_numPrimesLt {n i j : ℕ} (h : IsCounterexample n i j) :
    Nat.gcd (Nat.choose n i) (Nat.choose n j) ≤ n ^ numPrimesLt i := by
  rcases h with ⟨hi1, hij, hjn, hno⟩
  set g := Nat.gcd (Nat.choose n i) (Nat.choose n j)
  have hni_pos : 0 < Nat.choose n i := Nat.choose_pos (by omega)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hni_pos
  have hg_ne : g ≠ 0 := Nat.ne_of_gt hg_pos
  have hn_pos : 0 < n := by omega
  have hprod_eq : ∏ p ∈ g.primeFactors, p ^ g.factorization p = g := by
    have := Nat.prod_factorization_pow_eq_self hg_ne
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this
  have hsub : g.primeFactors ⊆ (Finset.range i).filter Nat.Prime := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rcases hp with ⟨hp_prime, hp_dvd, _⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hp_prime⟩
    by_contra hge
    push Not at hge
    exact hno p hp_prime hge hp_dvd
  have hpt : ∀ p ∈ g.primeFactors, p ^ g.factorization p ≤ n := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    have hdvd : g ∣ Nat.choose n i := Nat.gcd_dvd_left _ _
    have hfle : g.factorization p ≤ (Nat.choose n i).factorization p :=
      (Nat.factorization_le_iff_dvd hg_ne (Nat.ne_of_gt hni_pos)).mpr hdvd p
    calc p ^ g.factorization p
        ≤ p ^ (Nat.choose n i).factorization p := Nat.pow_le_pow_right hp.1.pos hfle
      _ ≤ n := Nat.pow_factorization_choose_le hn_pos
  calc g = ∏ p ∈ g.primeFactors, p ^ g.factorization p := hprod_eq.symm
    _ ≤ ∏ _p ∈ g.primeFactors, n := Finset.prod_le_prod hpt
    _ = n ^ g.primeFactors.card := by simp
    _ ≤ n ^ numPrimesLt i := Nat.pow_le_pow_right hn_pos (Finset.card_le_card hsub)

lemma pow_sub_numPrimesLt_lt {n i j : ℕ} (h : IsCounterexample n i j) :
    n ^ (i - numPrimesLt i) < j ^ i := by
  have hi3 : 3 ≤ i := counterexample_three_le h
  rcases h with ⟨hi1, hij, hjn, hno⟩
  have h1 : n ^ i < Nat.gcd (Nat.choose n i) (Nat.choose n j) * j ^ i :=
    pow_lt_gcd_mul_pow (by omega) hij hjn
  have h2 : Nat.gcd (Nat.choose n i) (Nat.choose n j) ≤ n ^ numPrimesLt i :=
    gcd_le_pow_numPrimesLt ⟨hi1, hij, hjn, hno⟩
  have hpi_le : numPrimesLt i ≤ i := by
    unfold numPrimesLt
    calc ((Finset.range i).filter Nat.Prime).card
        ≤ (Finset.range i).card := Finset.card_filter_le _ _
      _ = i := Finset.card_range i
  have h3 : n ^ numPrimesLt i * n ^ (i - numPrimesLt i) < n ^ numPrimesLt i * j ^ i := by
    calc n ^ numPrimesLt i * n ^ (i - numPrimesLt i)
        = n ^ (numPrimesLt i + (i - numPrimesLt i)) := (pow_add _ _ _).symm
      _ = n ^ i := by rw [Nat.add_sub_of_le hpi_le]
      _ < Nat.gcd (Nat.choose n i) (Nat.choose n j) * j ^ i := h1
      _ ≤ n ^ numPrimesLt i * j ^ i := Nat.mul_le_mul_right _ h2
  exact Nat.lt_of_mul_lt_mul_left h3

lemma numPrimesLt_succ (m : ℕ) :
    numPrimesLt (m + 1) = numPrimesLt m + if m.Prime then 1 else 0 := by
  unfold numPrimesLt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

lemma not_prime_of_even_ge_four {m : ℕ} (hm : 4 ≤ m) (heven : m % 2 = 0) : ¬ m.Prime := by
  intro hp
  have hdvd : 2 ∣ m := Nat.dvd_of_mod_eq_zero heven
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega

lemma two_mul_numPrimesLt_le : ∀ {i : ℕ}, 3 ≤ i → 2 * numPrimesLt i ≤ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h5 : i < 5
    · interval_cases i <;> decide
    · have hi5 : 5 ≤ i := by omega
      have hprev : 2 * numPrimesLt (i - 2) ≤ i - 2 := ih (i - 2) (by omega) (by omega)
      have hstep : numPrimesLt i =
          numPrimesLt (i - 2) + (if (i - 2).Prime then 1 else 0) +
          (if (i - 1).Prime then 1 else 0) := by
        have hEq : i = (i - 2) + 1 + 1 := by omega
        conv_lhs => rw [hEq]
        rw [numPrimesLt_succ, numPrimesLt_succ]
        have : (i - 2) + 1 = i - 1 := by omega
        rw [this]
      have hnot_both : ¬ ((i - 2).Prime ∧ (i - 1).Prime) := by
        rintro ⟨hp1, hp2⟩
        by_cases hpar : (i - 2) % 2 = 0
        · by_cases h4 : 4 ≤ i - 2
          · exact not_prime_of_even_ge_four h4 hpar hp1
          · omega
        · have hpar2 : (i - 1) % 2 = 0 := by omega
          exact not_prime_of_even_ge_four (by omega) hpar2 hp2
      by_cases hp1 : (i - 2).Prime <;> by_cases hp2 : (i - 1).Prime
      · exact False.elim (hnot_both ⟨hp1, hp2⟩)
      · simp only [hp1, hp2, ↓reduceIte] at hstep; omega
      · simp only [hp1, hp2, ↓reduceIte] at hstep; omega
      · simp only [hp1, hp2, ↓reduceIte] at hstep; omega

public lemma counterexample_lt_sq {n i j : ℕ} (h : IsCounterexample n i j) : n < j ^ 2 := by
  have hi3 : 3 ≤ i := counterexample_three_le h
  have h1 : n ^ (i - numPrimesLt i) < j ^ i := pow_sub_numPrimesLt_lt h
  have h2 : 2 * numPrimesLt i ≤ i := two_mul_numPrimesLt_le hi3
  have hn_pos : 1 ≤ n := by rcases h with ⟨_, hij, hjn, _⟩; omega
  have hpow : n ^ i < (j ^ 2) ^ i := by
    calc n ^ i
        ≤ n ^ (2 * (i - numPrimesLt i)) := Nat.pow_le_pow_right hn_pos (by omega)
      _ = (n ^ (i - numPrimesLt i)) ^ 2 := by rw [mul_comm, pow_mul]
      _ < (j ^ i) ^ 2 := Nat.pow_lt_pow_left h1 (by omega)
      _ = (j ^ 2) ^ i := by rw [← pow_mul, mul_comm, pow_mul]
  exact (Nat.pow_lt_pow_iff_left (by omega : i ≠ 0)).mp hpow

lemma numPrimesLt_mono {a b : ℕ} (hab : a ≤ b) : numPrimesLt a ≤ numPrimesLt b := by
  unfold numPrimesLt
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

private def primesLt62 : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61}

lemma prime_lt62_mem {p : ℕ} (hp : p.Prime) (hlt : p < 62) : p ∈ primesLt62 := by
  have h2 : p = 2 ∨ p % 2 ≠ 0 := by
    by_cases h0 : p % 2 = 0
    · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    · exact Or.inr h0
  have h3 : p = 3 ∨ p % 3 ≠ 0 := by
    by_cases h0 : p % 3 = 0
    · rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    · exact Or.inr h0
  have h5 : p = 5 ∨ p % 5 ≠ 0 := by
    by_cases h0 : p % 5 = 0
    · rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    · exact Or.inr h0
  have h7 : p = 7 ∨ p % 7 ≠ 0 := by
    by_cases h0 : p % 7 = 0
    · rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    · exact Or.inr h0
  have hp2 : 2 ≤ p := hp.two_le
  have hdec : ∀ m ∈ Finset.range 62, 2 ≤ m →
      (m = 2 ∨ m % 2 ≠ 0) → (m = 3 ∨ m % 3 ≠ 0) →
      (m = 5 ∨ m % 5 ≠ 0) → (m = 7 ∨ m % 7 ≠ 0) → m ∈ primesLt62 := by decide
  exact hdec p (Finset.mem_range.mpr hlt) hp2 h2 h3 h5 h7

lemma numPrimesLt_le_primesLt62 {m : ℕ} (hm : m ≤ 62) :
    numPrimesLt m ≤ (primesLt62.filter (· < m)).card := by
  unfold numPrimesLt
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter, Finset.mem_range] at hp
  rw [Finset.mem_filter]
  exact ⟨prime_lt62_mem hp.2 (lt_of_lt_of_le hp.1 hm), hp.1⟩

private def wheel30Residues : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

lemma wheel30_block_card (q : ℕ) :
    ((Finset.Ico (30 * (q + 1)) (30 * (q + 2))).filter Nat.Prime).card ≤ 8 := by
  have hsub :
      (Finset.Ico (30 * (q + 1)) (30 * (q + 2))).filter Nat.Prime ⊆
      wheel30Residues.image (fun r => 30 * (q + 1) + r) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨hlo, hhi⟩, hprime⟩
    rw [Finset.mem_image]
    set r := p % 30
    refine ⟨r, ?_, by omega⟩
    have hrlt : r < 30 := Nat.mod_lt p (by omega)
    have hp_eq : p = 30 * (p / 30) + r := (Nat.div_add_mod p 30).symm
    have h2 : r % 2 ≠ 0 := by
      intro h0
      have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hprime.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
    have h3 : r % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hprime.eq_one_or_self_of_dvd 3 hdvd with h1 | h2 <;> omega
    have h5 : r % 5 ≠ 0 := by
      intro h0
      have hdvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hprime.eq_one_or_self_of_dvd 5 hdvd with h1 | h2 <;> omega
    have hdec : ∀ m ∈ Finset.range 30,
        m % 2 ≠ 0 → m % 3 ≠ 0 → m % 5 ≠ 0 → m ∈ wheel30Residues := by decide
    exact hdec r (Finset.mem_range.mpr hrlt) h2 h3 h5
  calc ((Finset.Ico (30 * (q + 1)) (30 * (q + 2))).filter Nat.Prime).card
      ≤ (wheel30Residues.image (fun r => 30 * (q + 1) + r)).card := Finset.card_le_card hsub
    _ ≤ wheel30Residues.card := Finset.card_image_le
    _ = 8 := by decide

lemma numPrimesLt_wheel30_mul (q : ℕ) : numPrimesLt (30 * (q + 1)) ≤ 10 + 8 * q := by
  induction q with
  | zero =>
    calc numPrimesLt (30 * (0 + 1))
        = numPrimesLt 30 := by rfl
      _ ≤ (primesLt62.filter (· < 30)).card := numPrimesLt_le_primesLt62 (by omega)
      _ = 10 + 8 * 0 := by decide
  | succ q ih =>
    have hqeq : q + 1 + 1 = q + 2 := rfl
    have hunion :
        Finset.range (30 * (q + 2)) =
        Finset.range (30 * (q + 1)) ∪ Finset.Ico (30 * (q + 1)) (30 * (q + 2)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hcard :
        numPrimesLt (30 * (q + 2)) ≤
        numPrimesLt (30 * (q + 1)) +
          ((Finset.Ico (30 * (q + 1)) (30 * (q + 2))).filter Nat.Prime).card := by
      unfold numPrimesLt
      rw [hunion, Finset.filter_union]
      exact Finset.card_union_le _ _
    have hblk := wheel30_block_card q
    rw [hqeq]
    omega

lemma numPrimesLt_wheel30 (i : ℕ) : numPrimesLt i ≤ 10 + 8 * (i / 30) := by
  have hle : i ≤ 30 * (i / 30 + 1) := by omega
  exact le_trans (numPrimesLt_mono hle) (numPrimesLt_wheel30_mul (i / 30))

private lemma seven_mul_primesLt62_small :
    ∀ i ∈ Finset.Ico 3 62, i ≠ 4 → i ≠ 6 → i ≠ 8 → i ≠ 9 →
      7 * (primesLt62.filter (· < i)).card ≤ 3 * i := by
  decide

lemma seven_mul_numPrimesLt_le {i : ℕ} (hi : 3 ≤ i) (h4 : i ≠ 4) (h6 : i ≠ 6)
    (h8 : i ≠ 8) (h9 : i ≠ 9) : 7 * numPrimesLt i ≤ 3 * i := by
  by_cases hsmall : i < 62
  · have hle := numPrimesLt_le_primesLt62 (le_of_lt hsmall)
    have hchk := seven_mul_primesLt62_small i (Finset.mem_Ico.mpr ⟨hi, hsmall⟩) h4 h6 h8 h9
    omega
  · have hwheel := numPrimesLt_wheel30 i
    omega

lemma nine_mul_numPrimesLt_le {i : ℕ} (hi : 3 ≤ i) (h4 : i ≠ 4) (h6 : i ≠ 6) (h8 : i ≠ 8) :
    9 * numPrimesLt i ≤ 4 * i := by
  by_cases h9 : i = 9
  · subst h9
    have hle : numPrimesLt 9 ≤ (primesLt62.filter (· < 9)).card := numPrimesLt_le_primesLt62 (by omega)
    have h4val : (primesLt62.filter (· < 9)).card = 4 := by decide
    omega
  · have h7 := seven_mul_numPrimesLt_le hi h4 h6 h8 h9
    omega

/-- **Lemma L1 (sharp form outside `{4, 6, 8, 9}`):**
Any counterexample with `i ∉ {4, 6, 8, 9}` satisfies `n ^ 4 < j ^ 7`. -/
public theorem L1_outside_4_6_8_9 {n i j : ℕ} (h : IsCounterexample n i j)
    (h4 : i ≠ 4) (h6 : i ≠ 6) (h8 : i ≠ 8) (h9 : i ≠ 9) : n ^ 4 < j ^ 7 := by
  have hi3 : 3 ≤ i := counterexample_three_le h
  have h1 : n ^ (i - numPrimesLt i) < j ^ i := pow_sub_numPrimesLt_lt h
  have h7 : 7 * numPrimesLt i ≤ 3 * i := seven_mul_numPrimesLt_le hi3 h4 h6 h8 h9
  have hn_pos : 1 ≤ n := by rcases h with ⟨_, hij, hjn, _⟩; omega
  have hpow : (n ^ 4) ^ i < (j ^ 7) ^ i := by
    calc (n ^ 4) ^ i
        = n ^ (4 * i) := by rw [← pow_mul]
      _ ≤ n ^ (7 * (i - numPrimesLt i)) := Nat.pow_le_pow_right hn_pos (by omega)
      _ = (n ^ (i - numPrimesLt i)) ^ 7 := by rw [mul_comm, pow_mul]
      _ < (j ^ i) ^ 7 := Nat.pow_lt_pow_left h1 (by omega)
      _ = (j ^ 7) ^ i := by rw [← pow_mul, mul_comm, pow_mul]
  exact (Nat.pow_lt_pow_iff_left (by omega : i ≠ 0)).mp hpow

/-- **Lemma L1 (outside `{4, 6, 8}`):**
Any counterexample with `i ∉ {4, 6, 8}` satisfies `n ^ 5 < j ^ 9`. -/
public theorem L1_outside_4_6_8 {n i j : ℕ} (h : IsCounterexample n i j)
    (h4 : i ≠ 4) (h6 : i ≠ 6) (h8 : i ≠ 8) : n ^ 5 < j ^ 9 := by
  have hi3 : 3 ≤ i := counterexample_three_le h
  have h1 : n ^ (i - numPrimesLt i) < j ^ i := pow_sub_numPrimesLt_lt h
  have h9 : 9 * numPrimesLt i ≤ 4 * i := nine_mul_numPrimesLt_le hi3 h4 h6 h8
  have hn_pos : 1 ≤ n := by rcases h with ⟨_, hij, hjn, _⟩; omega
  have hpow : (n ^ 5) ^ i < (j ^ 9) ^ i := by
    calc (n ^ 5) ^ i
        = n ^ (5 * i) := by rw [← pow_mul]
      _ ≤ n ^ (9 * (i - numPrimesLt i)) := Nat.pow_le_pow_right hn_pos (by omega)
      _ = (n ^ (i - numPrimesLt i)) ^ 9 := by rw [mul_comm, pow_mul]
      _ < (j ^ i) ^ 9 := Nat.pow_lt_pow_left h1 (by omega)
      _ = (j ^ 9) ^ i := by rw [← pow_mul, mul_comm, pow_mul]
  exact (Nat.pow_lt_pow_iff_left (by omega : i ≠ 0)).mp hpow

/-! ## Section: L2_SmoothShiftGap.lean -/

/-- The `(i - 1)`-smooth part of `m`: product of `p ^ v_p(m)` over primes `p < i`. -/
def smoothPart (i m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (· < i), p ^ m.factorization p

/-- The `i`-rough part of `m`: product of `p ^ v_p(m)` over primes `p ≥ i`. -/
def roughPart (i m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < i), p ^ m.factorization p

lemma smoothPart_mul_roughPart {i m : ℕ} (hm : m ≠ 0) :
    smoothPart i m * roughPart i m = m := by
  unfold smoothPart roughPart
  rw [Finset.prod_filter_mul_prod_filter_not]
  have := Nat.prod_factorization_pow_eq_self hm
  rw [Finsupp.prod, Nat.support_factorization] at this
  exact this

lemma smoothPart_pos {i m : ℕ} (hm : m ≠ 0) : 0 < smoothPart i m := by
  have h := smoothPart_mul_roughPart (i := i) hm
  have hne : smoothPart i m ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h; exact hm h.symm
  exact Nat.pos_of_ne_zero hne

lemma roughPart_pos {i m : ℕ} (hm : m ≠ 0) : 0 < roughPart i m := by
  have h := smoothPart_mul_roughPart (i := i) hm
  have hne : roughPart i m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; exact hm h.symm
  exact Nat.pos_of_ne_zero hne

lemma smoothPart_dvd {i m : ℕ} (hm : m ≠ 0) : smoothPart i m ∣ m :=
  ⟨roughPart i m, (smoothPart_mul_roughPart hm).symm⟩

lemma roughPart_dvd {i m : ℕ} (hm : m ≠ 0) : roughPart i m ∣ m :=
  ⟨smoothPart i m, by rw [mul_comm, smoothPart_mul_roughPart hm]⟩

lemma factorization_prod_prime_pow (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ q ∈ s, q.Prime) (p : ℕ) :
    (∏ q ∈ s, q ^ f q).factorization p = if p ∈ s then f p else 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q ^ f q) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      exact pow_ne_zero _ (hs' q hq).ne_zero
    rw [Finset.prod_insert ha, Nat.factorization_mul (pow_ne_zero _ ha_prime.ne_zero) hprod_ne]
    simp only [Finsupp.add_apply, ha_prime.factorization_pow, Finsupp.single_apply, ih hs',
      Finset.mem_insert]
    by_cases hpa : a = p
    · subst hpa
      simp [ha]
    · have hne : p ≠ a := Ne.symm hpa
      simp [hpa, hne]

lemma factorization_smoothPart {i m p : ℕ} :
    (smoothPart i m).factorization p = if p < i then m.factorization p else 0 := by
  unfold smoothPart
  rw [factorization_prod_prime_pow]
  · simp only [Finset.mem_filter, Nat.mem_primeFactors]
    by_cases hlt : p < i
    · simp only [hlt, and_true, ↓reduceIte]
      by_cases hmem : p.Prime ∧ p ∣ m ∧ m ≠ 0
      · simp [hmem]
      · simp only [hmem, ↓reduceIte]
        by_cases hm0 : m = 0
        · simp [hm0]
        · by_cases hp : p.Prime
          · have hndvd : ¬ p ∣ m := fun hd => hmem ⟨hp, hd, hm0⟩
            exact (Nat.factorization_eq_zero_of_not_dvd hndvd).symm
          · exact (Nat.factorization_eq_zero_of_not_prime m hp).symm
    · simp [hlt]
  · intro q hq
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1

lemma factorization_roughPart {i m p : ℕ} :
    (roughPart i m).factorization p = if ¬ p < i then m.factorization p else 0 := by
  unfold roughPart
  rw [factorization_prod_prime_pow]
  · simp only [Finset.mem_filter, Nat.mem_primeFactors]
    by_cases hge : ¬ p < i
    · by_cases hmem : p.Prime ∧ p ∣ m ∧ m ≠ 0
      · simp [hge, hmem]
      · simp [hge, hmem]
        by_cases hm0 : m = 0
        · simp [hm0]
        · by_cases hp : p.Prime
          · have hndvd : ¬ p ∣ m := fun hd => hmem ⟨hp, hd, hm0⟩
            exact (Nat.factorization_eq_zero_of_not_dvd hndvd).symm
          · exact (Nat.factorization_eq_zero_of_not_prime m hp).symm
    · simp [hge]
  · intro q hq
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1

lemma prime_ge_of_dvd_roughPart {i m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hdvd : p ∣ roughPart i m) : i ≤ p := by
  have hpos : 0 < (roughPart i m).factorization p :=
    (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt (roughPart_pos hm))).mp hdvd
  rw [factorization_roughPart] at hpos
  by_contra hlt
  push Not at hlt
  simp [hlt] at hpos

lemma prime_le_of_dvd_factorial {p k : ℕ} (hp : p.Prime) (hdvd : p ∣ k.factorial) : p ≤ k := by
  induction k with
  | zero =>
    simp only [Nat.factorial_zero] at hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  | succ k ih =>
    rw [Nat.factorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos k) h1
    · exact le_trans (ih h2) (Nat.le_succ k)

lemma coprime_roughPart_factorial {i m : ℕ} (hm : m ≠ 0) :
    Nat.Coprime (roughPart i m) (i - 1).factorial := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have hge := prime_ge_of_dvd_roughPart hm hp h1
  have hle := prime_le_of_dvd_factorial hp h2
  have hp2 := hp.two_le
  omega

lemma coprime_roughPart_factorial_of_not_prime {i m : ℕ} (hm : m ≠ 0) (hcomp : ¬ i.Prime) :
    Nat.Coprime (roughPart i m) i.factorial := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have hge := prime_ge_of_dvd_roughPart hm hp h1
  have hle := prime_le_of_dvd_factorial hp h2
  have hne : p ≠ i := fun hEq => hcomp (hEq ▸ hp)
  omega

lemma coprime_roughPart_sub {n i t₁ t₂ : ℕ} (h1 : t₁ < i) (h2 : t₂ < i)
    (hne : t₁ ≠ t₂) (hin : i ≤ n) :
    Nat.Coprime (roughPart i (n - t₁)) (roughPart i (n - t₂)) := by
  apply Nat.coprime_of_dvd
  intro p hp hd1 hd2
  have hge := prime_ge_of_dvd_roughPart (by omega) hp hd1
  have hd1' : p ∣ n - t₁ := dvd_trans hd1 (roughPart_dvd (by omega))
  have hd2' : p ∣ n - t₂ := dvd_trans hd2 (roughPart_dvd (by omega))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (n - t₁) - (n - t₂) = t₂ - t₁ := by omega
    have hdp : p ∣ t₂ - t₁ := hsub ▸ Nat.dvd_sub hd1' hd2'
    have hle : p ≤ t₂ - t₁ := Nat.le_of_dvd (by omega) hdp
    omega
  · have hsub : (n - t₂) - (n - t₁) = t₁ - t₂ := by omega
    have hdp : p ∣ t₁ - t₂ := hsub ▸ Nat.dvd_sub hd2' hd1'
    have hle : p ≤ t₁ - t₂ := Nat.le_of_dvd (by omega) hdp
    omega

lemma coprime_prod_right {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) (a : ℕ)
    (h : ∀ b ∈ s, Nat.Coprime a (f b)) : Nat.Coprime a (∏ b ∈ s, f b) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self x s)).mul_right
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

lemma prod_dvd_of_pairwise_coprime {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (m : ℕ)
    (hdvd : ∀ a ∈ s, f a ∣ m)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    (∏ a ∈ s, f a) ∣ m := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hcx : Nat.Coprime (f x) (∏ b ∈ s, f b) :=
      coprime_prod_right s f (f x) (fun b hb =>
        hcop x (Finset.mem_insert_self x s) b (Finset.mem_insert_of_mem hb) (fun hEq => hx (hEq ▸ hb)))
    exact hcx.mul_dvd_of_dvd_of_dvd
      (hdvd x (Finset.mem_insert_self x s))
      (ih (fun a ha => hdvd a (Finset.mem_insert_of_mem ha))
          (fun a ha b hb hab => hcop a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab))

lemma factorization_finset_prod {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : ∀ a ∈ s, f a ≠ 0) (p : ℕ) :
    (∏ a ∈ s, f a).factorization p = ∑ a ∈ s, (f a).factorization p := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hx0 : f x ≠ 0 := hf x (Finset.mem_insert_self x s)
    have hs0 : (∏ a ∈ s, f a) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro a ha
      exact hf a (Finset.mem_insert_of_mem ha)
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Nat.factorization_mul hx0 hs0,
        Finsupp.add_apply, ih (fun a ha => hf a (Finset.mem_insert_of_mem ha))]

private lemma prod_range_succ_eq_factorial (m : ℕ) :
    ∏ k ∈ Finset.range m, (k + 1) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

lemma prod_dist_erase_range_dvd_factorial {i t₀ : ℕ} (ht₀ : t₀ < i) :
    (∏ t ∈ (Finset.range i).erase t₀, Nat.dist t t₀) ∣ (i - 1).factorial := by
  have hunion : (Finset.range i).erase t₀ = Finset.range t₀ ∪ Finset.Ioo t₀ i := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]
    omega
  have hdisj : Disjoint (Finset.range t₀) (Finset.Ioo t₀ i) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_range] at ht1
    rw [Finset.mem_Ioo] at ht2
    omega
  rw [hunion, Finset.prod_union hdisj]
  have hleft : ∏ t ∈ Finset.range t₀, Nat.dist t t₀ = t₀.factorial := by
    have heq : ∏ t ∈ Finset.range t₀, Nat.dist t t₀ = ∏ t ∈ Finset.range t₀, (t₀ - t) := by
      apply Finset.prod_congr rfl
      intro t ht
      have hlt : t < t₀ := Finset.mem_range.mp ht
      rw [Nat.dist_eq_sub_of_le (le_of_lt hlt)]
    rw [heq, ← descFactorial_eq_prod_range, Nat.descFactorial_self]
  have hright : ∏ t ∈ Finset.Ioo t₀ i, Nat.dist t t₀ = (i - 1 - t₀).factorial := by
    have hbij : Finset.Ioo t₀ i = (Finset.range (i - 1 - t₀)).image (fun k => t₀ + 1 + k) := by
      ext t
      simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨t - (t₀ + 1), by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hbij, Finset.prod_image (fun a _ b _ h => by omega)]
    have heq : ∏ k ∈ Finset.range (i - 1 - t₀), Nat.dist (t₀ + 1 + k) t₀ =
        ∏ k ∈ Finset.range (i - 1 - t₀), (k + 1) := by
      apply Finset.prod_congr rfl
      intro k _
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]
      omega
    rw [heq, prod_range_succ_eq_factorial]
  rw [hleft, hright]
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : t₀ ≤ i - 1)
  exact ⟨Nat.choose (i - 1) t₀, by linarith⟩

/-- **Lemma L2(1) — Smooth-Part Allocation:**
For even `i ≥ 4` and `i ≤ n`, there exists `S ⊆ {0, ..., i - 1}` of size `i / 2`
such that `∏ t ∈ S, s_t ∣ (i - 1)!`. -/
theorem L2_smooth_allocation {n i : ℕ} (hi : 3 ≤ i) (heven : 2 * (i / 2) = i) (hin : i ≤ n) :
    ∃ S ⊆ Finset.range i, S.card = i / 2 ∧
      (∏ t ∈ S, smoothPart i (n - t)) ∣ (i - 1).factorial := by
  classical
  set P := (Finset.range i).filter Nat.Prime
  have hne : (Finset.range i).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hbest : ∀ p : ℕ, ∃ t₀ ∈ Finset.range i,
      ∀ t ∈ Finset.range i, (n - t).factorization p ≤ (n - t₀).factorization p :=
    fun p => Finset.exists_max_image (Finset.range i) (fun t => (n - t).factorization p) hne
  choose bestT hbest_mem hbest_max using hbest
  set T := P.image bestT
  have hT_sub : T ⊆ Finset.range i := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact hbest_mem p
  have hT_card : T.card ≤ i / 2 := by
    have h2pi : 2 * numPrimesLt i ≤ i := two_mul_numPrimesLt_le hi
    have hPcard : P.card = numPrimesLt i := rfl
    calc T.card ≤ P.card := Finset.card_image_le
      _ = numPrimesLt i := hPcard
      _ ≤ i / 2 := by omega
  have hsdiff_card : i / 2 ≤ (Finset.range i \ T).card := by
    rw [Finset.card_sdiff_of_subset hT_sub, Finset.card_range]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hsdiff_card
  have hS_range : S ⊆ Finset.range i := fun t ht => (Finset.mem_sdiff.mp (hS_sub ht)).1
  refine ⟨S, hS_range, hS_card, ?_⟩
  have hLHS_ne : (∏ t ∈ S, smoothPart i (n - t)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    have hti : t < i := Finset.mem_range.mp (hS_range ht)
    exact Nat.ne_of_gt (smoothPart_pos (by omega))
  rw [← Nat.factorization_le_iff_dvd hLHS_ne (Nat.factorial_ne_zero _)]
  intro p
  rw [factorization_finset_prod S (fun t => smoothPart i (n - t))
    (fun t ht => Nat.ne_of_gt (smoothPart_pos (by have := Finset.mem_range.mp (hS_range ht); omega)))]
  by_cases hp : p.Prime
  · by_cases hpi : p < i
    · have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpi, hp⟩
      set t₀ := bestT p
      have ht₀_range : t₀ < i := Finset.mem_range.mp (hbest_mem p)
      have ht₀_not_S : t₀ ∉ S := by
        intro hmem
        exact (Finset.mem_sdiff.mp (hS_sub hmem)).2 (Finset.mem_image_of_mem bestT hpP)
      have hS_erase : S ⊆ (Finset.range i).erase t₀ := by
        intro t ht
        exact Finset.mem_erase.mpr ⟨fun hEq => ht₀_not_S (hEq ▸ ht), hS_range ht⟩
      have hpt_le : ∀ t ∈ S, (smoothPart i (n - t)).factorization p ≤ (Nat.dist t t₀).factorization p := by
        intro t ht
        simp only [factorization_smoothPart, hpi, ↓reduceIte]
        have hti : t < i := Finset.mem_range.mp (hS_range ht)
        have htne : t ≠ t₀ := fun hEq => ht₀_not_S (hEq ▸ ht)
        set v := (n - t).factorization p
        have hv_le : v ≤ (n - t₀).factorization p := hbest_max p t (hS_range ht)
        have hd1 : p ^ v ∣ n - t := Nat.ordProj_dvd (n - t) p
        have hd2 : p ^ v ∣ n - t₀ := dvd_trans (Nat.pow_dvd_pow p hv_le) (Nat.ordProj_dvd (n - t₀) p)
        have hddist : p ^ v ∣ Nat.dist t t₀ := by
          rcases lt_or_gt_of_ne htne with hlt | hgt
          · rw [Nat.dist_eq_sub_of_le (le_of_lt hlt)]
            have hsub : (n - t) - (n - t₀) = t₀ - t := by omega
            exact hsub ▸ Nat.dvd_sub hd1 hd2
          · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt hgt)]
            have hsub : (n - t₀) - (n - t) = t - t₀ := by omega
            exact hsub ▸ Nat.dvd_sub hd2 hd1
        have hdist_ne : Nat.dist t t₀ ≠ 0 := by
          intro h0; exact htne (Nat.eq_of_dist_eq_zero h0)
        have hfle := (Nat.factorization_le_iff_dvd (pow_ne_zero v hp.ne_zero) hdist_ne).mpr hddist p
        rw [hp.factorization_pow, Finsupp.single_eq_same] at hfle
        exact hfle
      have herase_ne : ∀ t ∈ (Finset.range i).erase t₀, Nat.dist t t₀ ≠ 0 := by
        intro t ht h0
        exact (Finset.mem_erase.mp ht).1 (Nat.eq_of_dist_eq_zero h0)
      have hprod_ne : (∏ t ∈ (Finset.range i).erase t₀, Nat.dist t t₀) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; exact herase_ne
      calc ∑ t ∈ S, (smoothPart i (n - t)).factorization p
          ≤ ∑ t ∈ S, (Nat.dist t t₀).factorization p := Finset.sum_le_sum hpt_le
        _ ≤ ∑ t ∈ (Finset.range i).erase t₀, (Nat.dist t t₀).factorization p :=
            Finset.sum_le_sum_of_subset hS_erase
        _ = (∏ t ∈ (Finset.range i).erase t₀, Nat.dist t t₀).factorization p :=
            (factorization_finset_prod _ _ herase_ne p).symm
        _ ≤ ((i - 1).factorial).factorization p :=
            (Nat.factorization_le_iff_dvd hprod_ne (Nat.factorial_ne_zero _)).mpr
              (prod_dist_erase_range_dvd_factorial ht₀_range) p
    · have hzero : ∑ t ∈ S, (smoothPart i (n - t)).factorization p = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        simp only [factorization_smoothPart, hpi, ↓reduceIte]
      rw [hzero]
      exact Nat.zero_le _
  · have hzero : ∑ t ∈ S, (smoothPart i (n - t)).factorization p = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      exact Nat.factorization_eq_zero_of_not_prime _ hp
    rw [hzero]
    exact Nat.zero_le _

/-- **Kummer Shift-Gap Prime-Power Law:**
If `(n, i, j)` is a counterexample with composite `i` and `p ^ e ∣ roughPart i (n - t)` (`t < i`),
then `p ^ e ∣ gcd (roughPart i (n - t)) (j - r)` for some `r ≤ t`. -/
lemma shift_gap_prime_pow {n i j t p e : ℕ}
    (h : IsCounterexample n i j) (hcomp : ¬ i.Prime) (ht : t < i)
    (hp : p.Prime) (he : 1 ≤ e) (hdvd : p ^ e ∣ roughPart i (n - t)) :
    ∃ r ∈ Finset.range (t + 1), p ^ e ∣ Nat.gcd (roughPart i (n - t)) (j - r) := by
  rcases h with ⟨hi1, hij, hjn, hno⟩
  have hnt_pos : 0 < n - t := by omega
  have hp_dvd_M : p ∣ roughPart i (n - t) := dvd_trans (dvd_pow_self p (by omega)) hdvd
  have hge : i ≤ p := prime_ge_of_dvd_roughPart (by omega) hp hp_dvd_M
  have hgt : i < p := lt_of_le_of_ne hge (fun hEq => hcomp (hEq ▸ hp))
  have hp_dvd_nt : p ∣ n - t := dvd_trans hp_dvd_M (roughPart_dvd (by omega))
  have hnt_dvd_desc : n - t ∣ n.descFactorial i := by
    rw [descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem (fun x => n - x) (Finset.mem_range.mpr ht)
  have hp_dvd_mul : p ∣ i.factorial * Nat.choose n i := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_trans hp_dvd_nt hnt_dvd_desc
  have hp_ndvd_fact : ¬ p ∣ i.factorial := fun hf => by
    have := prime_le_of_dvd_factorial hp hf; omega
  have hp_dvd_ci : p ∣ Nat.choose n i := (hp.dvd_mul.mp hp_dvd_mul).resolve_left hp_ndvd_fact
  have hp_ndvd_cj : ¬ p ∣ Nat.choose n j := fun hcj =>
    hno p hp hge (Nat.dvd_gcd hp_dvd_ci hcj)
  have hfj_zero : (Nat.choose n j).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hp_ndvd_cj
  have hpe_dvd_nt : p ^ e ∣ n - t := dvd_trans hdvd (roughPart_dvd (by omega))
  have hpe_le_n : p ^ e ≤ n := le_trans (Nat.le_of_dvd hnt_pos hpe_dvd_nt) (Nat.sub_le n t)
  have he_le_log : e ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hpe_le_n
  have hcard := Nat.factorization_choose hp (by omega : j ≤ n) (Nat.lt_succ_self (Nat.log p n))
  rw [hfj_zero] at hcard
  have hempty := Finset.card_eq_zero.mp hcard.symm
  have hmem_Ico : e ∈ Finset.Ico 1 (Nat.log p n + 1) := Finset.mem_Ico.mpr ⟨he, by omega⟩
  have hlt_pe : j % p ^ e + (n - j) % p ^ e < p ^ e := by
    by_contra hge_pe
    push Not at hge_pe
    have hmem_flt : e ∈ Finset.filter (fun k => p ^ k ≤ j % p ^ k + (n - j) % p ^ k)
        (Finset.Ico 1 (Nat.log p n + 1)) :=
      Finset.mem_filter.mpr ⟨hmem_Ico, hge_pe⟩
    rw [hempty] at hmem_flt
    exact Finset.notMem_empty e hmem_flt
  have hn_eq : j + (n - j) = n := Nat.add_sub_of_le (by omega)
  have hsum_eq_mod : j % p ^ e + (n - j) % p ^ e = n % p ^ e := by
    calc j % p ^ e + (n - j) % p ^ e
        = (j % p ^ e + (n - j) % p ^ e) % p ^ e := (Nat.mod_eq_of_lt hlt_pe).symm
      _ = (j + (n - j)) % p ^ e := (Nat.add_mod j (n - j) (p ^ e)).symm
      _ = n % p ^ e := by rw [hn_eq]
  have ht_lt_pe : t < p ^ e := by
    calc t < i := ht
      _ < p := hgt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hn_mod : n % p ^ e = t := by
    rcases hpe_dvd_nt with ⟨q, hq⟩
    have hn_decomp : n = t + p ^ e * q := by
      have hnt_add : n - t + t = n := Nat.sub_add_cancel (by omega)
      linarith
    rw [hn_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht_lt_pe]
  set r := j % p ^ e
  have hr_le_t : r ≤ t := by
    rw [← hn_mod, ← hsum_eq_mod]
    exact Nat.le_add_right r _
  refine ⟨r, Finset.mem_range.mpr (by omega), Nat.dvd_gcd hdvd ?_⟩
  refine ⟨j / p ^ e, ?_⟩
  exact Nat.sub_eq_of_eq_add (Nat.div_add_mod j (p ^ e)).symm

/-- **Lemma L2(2a) — Shift-Gap Factorization of `M_t`:**
For composite `i` and `t < i`, `M_t = ∏ r ∈ range (t + 1), gcd(M_t, j - r)`. -/
theorem L2_roughPart_eq_prod_gcd {n i j t : ℕ}
    (h : IsCounterexample n i j) (hcomp : ¬ i.Prime) (ht : t < i) :
    roughPart i (n - t) = ∏ r ∈ Finset.range (t + 1), Nat.gcd (roughPart i (n - t)) (j - r) := by
  have hin : i ≤ n := by rcases h with ⟨_, hij, hjn, _⟩; omega
  have hij : i < j := h.2.1
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hpe
    by_cases he0 : e = 0
    · subst he0; simp
    · obtain ⟨r, hr, hdr⟩ := shift_gap_prime_pow h hcomp ht hp (by omega) hpe
      exact dvd_trans hdr (Finset.dvd_prod_of_mem _ hr)
  · apply prod_dvd_of_pairwise_coprime
    · intro r _
      exact Nat.gcd_dvd_left _ _
    · intro r₁ hr₁ r₂ hr₂ hne
      have h1 : r₁ < t + 1 := Finset.mem_range.mp hr₁
      have h2 : r₂ < t + 1 := Finset.mem_range.mp hr₂
      apply Nat.coprime_of_dvd
      intro p hp hd1 hd2
      have hdM : p ∣ roughPart i (n - t) := dvd_trans hd1 (Nat.gcd_dvd_left _ _)
      have hge : i ≤ p := prime_ge_of_dvd_roughPart (by omega) hp hdM
      have hdj1 : p ∣ j - r₁ := dvd_trans hd1 (Nat.gcd_dvd_right _ _)
      have hdj2 : p ∣ j - r₂ := dvd_trans hd2 (Nat.gcd_dvd_right _ _)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : (j - r₁) - (j - r₂) = r₂ - r₁ := by omega
        have hdp : p ∣ r₂ - r₁ := hsub ▸ Nat.dvd_sub hdj1 hdj2
        have hle : p ≤ r₂ - r₁ := Nat.le_of_dvd (by omega) hdp
        omega
      · have hsub : (j - r₂) - (j - r₁) = r₁ - r₂ := by omega
        have hdp : p ∣ r₁ - r₂ := hsub ▸ Nat.dvd_sub hdj2 hdj1
        have hle : p ≤ r₁ - r₂ := Nat.le_of_dvd (by omega) hdp
        omega

/-- For any subset `S ⊆ range i`, the shift-gap cofactor `u_r = (j - r) / ∏_{t ∈ S, t ≥ r} m_{t, r}`. -/
def shiftUnit (n i j : ℕ) (S : Finset ℕ) (r : ℕ) : ℕ :=
  (j - r) / ∏ t ∈ S.filter (r ≤ ·), Nat.gcd (roughPart i (n - t)) (j - r)

lemma prod_gcd_dvd_sub {n i j : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range i) (hin : i ≤ n) (r : ℕ) :
    (∏ t ∈ S.filter (r ≤ ·), Nat.gcd (roughPart i (n - t)) (j - r)) ∣ (j - r) := by
  apply prod_dvd_of_pairwise_coprime
  · intro t _
    exact Nat.gcd_dvd_right _ _
  · intro t₁ ht₁ t₂ ht₂ hne
    have h1 : t₁ < i := Finset.mem_range.mp (hS (Finset.mem_filter.mp ht₁).1)
    have h2 : t₂ < i := Finset.mem_range.mp (hS (Finset.mem_filter.mp ht₂).1)
    exact ((coprime_roughPart_sub h1 h2 hne hin).coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right
      (Nat.gcd_dvd_left _ _)

lemma shiftUnit_mul_prod {n i j : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range i)
    (hin : i ≤ n) (r : ℕ) :
    shiftUnit n i j S r * (∏ t ∈ S.filter (r ≤ ·), Nat.gcd (roughPart i (n - t)) (j - r)) = j - r := by
  unfold shiftUnit
  exact Nat.div_mul_cancel (prod_gcd_dvd_sub hS hin r)

lemma shiftUnit_pos {n i j : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range i)
    (hij : i < j) (hin : i ≤ n) {r : ℕ} (hr : r < i) :
    0 < shiftUnit n i j S r := by
  have hmul := shiftUnit_mul_prod (n := n) (i := i) (j := j) hS hin r
  have hne : shiftUnit n i j S r ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; omega
  exact Nat.pos_of_ne_zero hne

lemma double_prod_gcd_eq_prod_roughPart {n i j m : ℕ} {S : Finset ℕ}
    (h : IsCounterexample n i j) (hcomp : ¬ i.Prime)
    (hSm : S ⊆ Finset.range m) (hmi : m ≤ i) :
    ∏ r ∈ Finset.range m, (∏ t ∈ S.filter (r ≤ ·), Nat.gcd (roughPart i (n - t)) (j - r)) =
    ∏ t ∈ S, roughPart i (n - t) := by
  have hstep1 :
      ∏ r ∈ Finset.range m, (∏ t ∈ S.filter (r ≤ ·), Nat.gcd (roughPart i (n - t)) (j - r)) =
      ∏ r ∈ Finset.range m, (∏ t ∈ S, if r ≤ t then Nat.gcd (roughPart i (n - t)) (j - r) else 1) := by
    apply Finset.prod_congr rfl
    intro r _
    rw [Finset.prod_filter]
  rw [hstep1, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro t ht
  have htm : t < m := Finset.mem_range.mp (hSm ht)
  have hti : t < i := lt_of_lt_of_le htm hmi
  rw [← Finset.prod_filter]
  have hflt : (Finset.range m).filter (· ≤ t) = Finset.range (t + 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hflt, ← L2_roughPart_eq_prod_gcd h hcomp hti]

lemma prod_roughPart_dvd_prod_range {n i j m : ℕ} {S : Finset ℕ}
    (h : IsCounterexample n i j) (hcomp : ¬ i.Prime)
    (hSm : S ⊆ Finset.range m) (hmi : m ≤ i) :
    (∏ t ∈ S, roughPart i (n - t)) ∣ ∏ r ∈ Finset.range m, (j - r) := by
  have hin : i ≤ n := by rcases h with ⟨_, hij, hjn, _⟩; omega
  have hSi : S ⊆ Finset.range i := fun t ht =>
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hSm ht)) hmi)
  refine ⟨∏ r ∈ Finset.range m, shiftUnit n i j S r, ?_⟩
  rw [← double_prod_gcd_eq_prod_roughPart h hcomp hSm hmi, mul_comm, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  exact (shiftUnit_mul_prod hSi hin r).symm

/-- **Lemma L2(2b) — Total Cofactor `U` and Equation (E):** -/
theorem L2_U_mul_prod_roughPart {n i j : ℕ} {S : Finset ℕ}
    (h : IsCounterexample n i j) (hcomp : ¬ i.Prime) (hS : S ⊆ Finset.range i) :
    (∏ r ∈ Finset.range i, shiftUnit n i j S r) * (∏ t ∈ S, roughPart i (n - t)) =
    ∏ r ∈ Finset.range i, (j - r) := by
  have hin : i ≤ n := by rcases h with ⟨_, hij, hjn, _⟩; omega
  rw [← double_prod_gcd_eq_prod_roughPart h hcomp hS (le_refl i), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  exact shiftUnit_mul_prod hS hin r

theorem L2_equation_E {n i j : ℕ} {S : Finset ℕ}
    (h : IsCounterexample n i j) (hcomp : ¬ i.Prime) (hS : S ⊆ Finset.range i) :
    (∏ r ∈ Finset.range i, shiftUnit n i j S r) * (∏ t ∈ S, (n - t)) =
    (∏ t ∈ S, smoothPart i (n - t)) * (∏ r ∈ Finset.range i, (j - r)) := by
  have hin : i ≤ n := by rcases h with ⟨_, hij, hjn, _⟩; omega
  have hsplit : ∏ t ∈ S, (n - t) = (∏ t ∈ S, smoothPart i (n - t)) * (∏ t ∈ S, roughPart i (n - t)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro t ht
    have hti : t < i := Finset.mem_range.mp (hS ht)
    exact (smoothPart_mul_roughPart (by omega)).symm
  rw [hsplit]
  calc (∏ r ∈ Finset.range i, shiftUnit n i j S r) *
        ((∏ t ∈ S, smoothPart i (n - t)) * (∏ t ∈ S, roughPart i (n - t)))
      = (∏ t ∈ S, smoothPart i (n - t)) *
        ((∏ r ∈ Finset.range i, shiftUnit n i j S r) * (∏ t ∈ S, roughPart i (n - t))) := by ring
    _ = (∏ t ∈ S, smoothPart i (n - t)) * (∏ r ∈ Finset.range i, (j - r)) := by
        rw [L2_U_mul_prod_roughPart h hcomp hS]

/-- **Lemma L2(3a):** If `0 ∈ S`, then `n ≤ (i - 1)! * j`. -/
theorem L2_bound_zero_mem {n i j : ℕ} {S : Finset ℕ}
    (h : IsCounterexample n i j) (hcomp : ¬ i.Prime)
    (_hS : S ⊆ Finset.range i) (h0 : 0 ∈ S)
    (hs_dvd : (∏ t ∈ S, smoothPart i (n - t)) ∣ (i - 1).factorial) :
    n ≤ (i - 1).factorial * j := by
  rcases h with ⟨hi1, hij, hjn, hno⟩
  have hM0 : roughPart i (n - 0) = Nat.gcd (roughPart i (n - 0)) (j - 0) := by
    have := L2_roughPart_eq_prod_gcd ⟨hi1, hij, hjn, hno⟩ hcomp (by omega : 0 < i)
    simpa [Finset.prod_range_one] using this
  have hM0_le : roughPart i n ≤ j := by
    simp only [Nat.sub_zero] at hM0
    rw [hM0]
    exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  have hs0_dvd : smoothPart i n ∣ (i - 1).factorial := by
    have hmem : smoothPart i (n - 0) ∣ ∏ t ∈ S, smoothPart i (n - t) :=
      Finset.dvd_prod_of_mem (fun t => smoothPart i (n - t)) h0
    simpa only [Nat.sub_zero] using dvd_trans hmem hs_dvd
  have hs0_le : smoothPart i n ≤ (i - 1).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) hs0_dvd
  calc n = smoothPart i n * roughPart i n := (smoothPart_mul_roughPart (by omega)).symm
    _ ≤ (i - 1).factorial * j := Nat.mul_le_mul hs0_le hM0_le

/-- **Lemma L2(3b):** If `i - 1 ∉ S` and `S.card = d` (`2 * d = i`), then
`(n - (i - 1)) ^ d < (i - 1)! * j ^ (2 * d - 1)`. -/
theorem L2_bound_last_not_mem {n i j d : ℕ} {S : Finset ℕ}
    (h : IsCounterexample n i j) (hcomp : ¬ i.Prime)
    (hd : 2 * d = i) (hS : S ⊆ Finset.range i) (hcard : S.card = d)
    (hlast : i - 1 ∉ S)
    (hs_dvd : (∏ t ∈ S, smoothPart i (n - t)) ∣ (i - 1).factorial) :
    (n - (i - 1)) ^ d < (i - 1).factorial * j ^ (2 * d - 1) := by
  have hi3 : 3 ≤ i := counterexample_three_le h
  rcases h with ⟨hi1, hij, hjn, hno⟩
  have hS_pred : S ⊆ Finset.range (i - 1) := by
    intro t ht
    have hti : t < i := Finset.mem_range.mp (hS ht)
    have hne : t ≠ i - 1 := fun hEq => hlast (hEq ▸ ht)
    exact Finset.mem_range.mpr (by omega)
  have hM_dvd : (∏ t ∈ S, roughPart i (n - t)) ∣ ∏ r ∈ Finset.range (i - 1), (j - r) :=
    prod_roughPart_dvd_prod_range ⟨hi1, hij, hjn, hno⟩ hcomp hS_pred (by omega)
  have hprod_pos : 0 < ∏ r ∈ Finset.range (i - 1), (j - r) := by
    apply Nat.pos_of_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    have hri : r < i - 1 := Finset.mem_range.mp hr
    omega
  have hM_le : ∏ t ∈ S, roughPart i (n - t) ≤ ∏ r ∈ Finset.range (i - 1), (j - r) :=
    Nat.le_of_dvd hprod_pos hM_dvd
  have hprod_lt : ∏ r ∈ Finset.range (i - 1), (j - r) < j ^ (i - 1) := by
    have h1mem : (1 : ℕ) ∈ Finset.range (i - 1) := Finset.mem_range.mpr (by omega)
    have hlt1 : j - 1 < j := by omega
    have hrest_le : ∏ r ∈ (Finset.range (i - 1)).erase 1, (j - r) ≤
        ∏ _r ∈ (Finset.range (i - 1)).erase 1, j :=
      Finset.prod_le_prod (fun r _ => Nat.sub_le j r)
    have hrest_pos : 0 < ∏ _r ∈ (Finset.range (i - 1)).erase 1, j := by
      apply Nat.pos_of_ne_zero
      rw [Finset.prod_ne_zero_iff]
      intro _ _
      omega
    have hpow_eq : ∏ _r ∈ Finset.range (i - 1), j = j ^ (i - 1) := by simp
    rw [← hpow_eq, ← Finset.mul_prod_erase _ _ h1mem, ← Finset.mul_prod_erase _ _ h1mem]
    calc (j - 1) * ∏ r ∈ (Finset.range (i - 1)).erase 1, (j - r)
        ≤ (j - 1) * ∏ _r ∈ (Finset.range (i - 1)).erase 1, j := Nat.mul_le_mul_left _ hrest_le
      _ < j * ∏ _r ∈ (Finset.range (i - 1)).erase 1, j := Nat.mul_lt_mul_of_pos_right hlt1 hrest_pos
  have hs_le : ∏ t ∈ S, smoothPart i (n - t) ≤ (i - 1).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) hs_dvd
  have hsplit : ∏ t ∈ S, (n - t) =
      (∏ t ∈ S, smoothPart i (n - t)) * (∏ t ∈ S, roughPart i (n - t)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro t ht
    have hti : t < i := Finset.mem_range.mp (hS ht)
    exact (smoothPart_mul_roughPart (by omega)).symm
  have hlow : (n - (i - 1)) ^ d ≤ ∏ t ∈ S, (n - t) := by
    calc (n - (i - 1)) ^ d
        = ∏ _t ∈ S, (n - (i - 1)) := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ t ∈ S, (n - t) := by
          apply Finset.prod_le_prod
          intro t ht
          have hti : t < i := Finset.mem_range.mp (hS ht)
          omega
  have hM_lt : ∏ t ∈ S, roughPart i (n - t) < j ^ (2 * d - 1) := by
    rw [hd]; exact lt_of_le_of_lt hM_le hprod_lt
  have hs_pos : 0 < ∏ t ∈ S, smoothPart i (n - t) := by
    apply Nat.pos_of_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    have hti : t < i := Finset.mem_range.mp (hS ht)
    exact Nat.ne_of_gt (smoothPart_pos (by omega))
  calc (n - (i - 1)) ^ d
      ≤ ∏ t ∈ S, (n - t) := hlow
    _ = (∏ t ∈ S, smoothPart i (n - t)) * (∏ t ∈ S, roughPart i (n - t)) := hsplit
    _ < (∏ t ∈ S, smoothPart i (n - t)) * j ^ (2 * d - 1) := Nat.mul_lt_mul_of_pos_left hM_lt hs_pos
    _ ≤ (i - 1).factorial * j ^ (2 * d - 1) := Nat.mul_le_mul_right _ hs_le

/-! ## Section: L3_MasterCongruence.lean -/

lemma prod_sub_range_eq_prod_add_range {j i : ℕ} (hij : i ≤ j) :
    ∏ r ∈ Finset.range i, (j - r) = ∏ a ∈ Finset.range i, (j - (i - 1) + a) := by
  rw [← Finset.prod_range_reflect (fun r => j - r) i]
  apply Finset.prod_congr rfl
  intro a ha
  have hai : a < i := Finset.mem_range.mp ha
  omega

lemma prod_Icc_one_eq_factorial (m : ℕ) : ∏ y ∈ Finset.Icc 1 m, y = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hEq : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hEq, Finset.prod_insert (by simp), ih, Nat.factorial_succ]

lemma factorial_le_prod_of_pos (A : Finset ℕ) (hpos : ∀ a ∈ A, 1 ≤ a) :
    A.card.factorial ≤ ∏ a ∈ A, a := by
  classical
  induction hcard : A.card generalizing A with
  | zero =>
    simp [Finset.card_eq_zero.mp hcard]
  | succ k ih =>
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    set m := A.max' hne
    have hm_mem : m ∈ A := Finset.max'_mem A hne
    have hsub : A ⊆ Finset.Icc 1 m := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨hpos a ha, Finset.le_max' A a ha⟩
    have hk_le_m : k + 1 ≤ m := by
      calc k + 1 = A.card := hcard.symm
        _ ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
        _ = m := by simp
    have herase_card : (A.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]
      omega
    have hih := ih (A.erase m) (fun a ha => hpos a (Finset.mem_of_mem_erase ha)) herase_card
    rw [Nat.factorial_succ, ← Finset.mul_prod_erase A (fun a => a) hm_mem]
    exact Nat.mul_le_mul hk_le_m hih

lemma modEq_finset_prod {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℕ) (c : ℕ)
    (h : ∀ a ∈ s, f a ≡ g a [MOD c]) :
    (∏ a ∈ s, f a) ≡ (∏ a ∈ s, g a) [MOD c] := by
  induction s using Finset.induction with
  | empty => simp [Nat.ModEq.refl]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self x s)).mul
      (ih (fun a ha => h a (Finset.mem_insert_of_mem ha)))

lemma finset_prod_lt_const {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) (B : ℕ)
    (hne : s.Nonempty) (hlt : ∀ a ∈ s, f a < B) :
    ∏ a ∈ s, f a < B ^ s.card := by
  rcases hne with ⟨x, hx⟩
  have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hlt x hx)
  have hrest_le : ∏ a ∈ s.erase x, f a ≤ ∏ _a ∈ s.erase x, B :=
    Finset.prod_le_prod (fun a ha => le_of_lt (hlt a (Finset.mem_of_mem_erase ha)))
  have hrest_pos : 0 < ∏ _a ∈ s.erase x, B := by
    apply Nat.pos_of_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro _ _
    exact Nat.ne_of_gt hB_pos
  have hpow : ∏ _a ∈ s, B = B ^ s.card := by simp
  rw [← hpow, ← Finset.mul_prod_erase s f hx, ← Finset.mul_prod_erase s (fun _ => B) hx]
  calc f x * ∏ a ∈ s.erase x, f a
      ≤ f x * ∏ _a ∈ s.erase x, B := Nat.mul_le_mul_left _ hrest_le
    _ < B * ∏ _a ∈ s.erase x, B := Nat.mul_lt_mul_of_pos_right (hlt x hx) hrest_pos

lemma int_dvd_of_coprime_mul_left {a b : ℕ} {z : ℤ}
    (hcop : Nat.Coprime a b) (hdvd : (a : ℤ) ∣ (b : ℤ) * z) : (a : ℤ) ∣ z := by
  have habs : a ∣ b * z.natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_mul] using h1
  have ha : a ∣ z.natAbs := hcop.dvd_of_dvd_mul_left habs
  exact Int.ofNat_dvd_left.mpr ha

/-- Bundled exact arithmetic data for Lemma L3 (used cleanly by both L4 and L5). -/
structure L3Data (n i j d : ℕ) (S : Finset ℕ) where
  S' : Finset ℕ
  hS'_eq : S' = S.erase (i - 1)
  hS'_card : S'.card = d - 1
  s_S : ℕ
  s_Sp : ℕ
  s_last : ℕ
  hs_S_eq : s_S = ∏ t ∈ S, smoothPart i (n - t)
  hs_Sp_eq : s_Sp = ∏ t ∈ S', smoothPart i (n - t)
  hs_last_eq : s_last = smoothPart i (n - (i - 1))
  hs_S_mul : s_S = s_last * s_Sp
  hs_S_dvd : s_S ∣ (i - 1).factorial
  hs_S_pos : 0 < s_S
  hs_Sp_pos : 0 < s_Sp
  hs_last_pos : 0 < s_last
  M_last : ℕ
  M_Sp : ℕ
  hM_last_eq : M_last = roughPart i (n - (i - 1))
  hM_Sp_eq : M_Sp = ∏ t ∈ S', roughPart i (n - t)
  hM_last_pos : 0 < M_last
  hM_Sp_pos : 0 < M_Sp
  hsplit_last : s_last * M_last = n - (i - 1)
  P : ℕ
  Q : ℕ
  hP_eq : P = ∏ t ∈ S', (i - 1 - t)
  hP_dvd_pred : P ∣ (i - 2).factorial
  hQ_mul_P : Q * P = (i - 1).factorial
  hQ_pos : 0 < Q
  hQ_le : Q ≤ (i - 1).factorial / (d - 1).factorial
  hQ_dvd_fact : Q ∣ (i - 1).factorial
  hQ_im1_dvd : (i - 1) ∣ Q
  hQ_fact_prime : (i - 1).Prime → Q.factorization (i - 1) = 1
  x : ℕ
  hx_eq : x = j - (i - 1)
  hx_ge : 2 ≤ x
  c : ℕ
  hc_eq : c = Nat.gcd M_last x
  hc_pos : 0 < c
  u : ℕ
  hu_eq : u = shiftUnit n i j S (i - 1)
  hu_pos : 0 < u
  hu_mul_c : u * c = x
  U : ℕ
  V : ℕ
  hU_eq : U = ∏ r ∈ Finset.range i, shiftUnit n i j S r
  hV_eq : V = ∏ r ∈ Finset.range (i - 1), shiftUnit n i j S r
  hU_pos : 0 < U
  hV_pos : 0 < V
  hU_mul : U = V * u
  k : ℕ
  hk_mul : k * M_Sp = ∏ r ∈ Finset.range (i - 1), (j - r)
  hk_mul_c : k * c = V * M_last
  m : ℕ
  hm_pos : 1 ≤ m
  hk_eq : k = m * c + Q * s_Sp
  hquad : V * u ^ 2 * (n - (i - 1)) = m * s_last * x ^ 2 + Q * s_S * u * x
  heq_E : U * (∏ t ∈ S, (n - t)) = s_S * ∏ a ∈ Finset.range i, (x + a)
  hbound_U : U * (n - (i - 1)) ^ d < 2 * s_S * x ^ (2 * d)
  hbound_m : (m * s_last) ^ d < 2 * s_S * V ^ (d - 1) * u ^ (2 * d - 1)
  c' : ℕ
  hc'_eq : c' = Nat.gcd M_last (x + 1)
  hc'_pos : 0 < c'
  hc'_dvd : (c' : ℤ) ∣ (m : ℤ) - (Q * s_Sp * u : ℤ)
  u_im2 : ℕ
  hu_im2_eq : u_im2 = shiftUnit n i j S (i - 2)
  hu_im2_pos : 0 < u_im2
  hu_im2_dvd_V : u_im2 ∣ V
  hu_im2_le_V : u_im2 ≤ V
  hres_mem : i - 2 ∈ S →
    let b := Nat.gcd (roughPart i (n - (i - 2))) (x + 1)
    0 < b ∧
    (b : ℤ) ∣ (m * s_last : ℤ) - (Q * s_S * u : ℤ) + (V * u ^ 2 : ℤ) ∧
    x + 1 = u_im2 * b * c'
  hres_notMem : i - 2 ∉ S → x + 1 = u_im2 * c'

/-- **Lemma L3 — Master Congruence Elimination, Quadratic Parameterization & `x = -1` Residue Laws.** -/
theorem L3_build {n i j d : ℕ} {S : Finset ℕ}
    (h : IsCounterexample n i j) (hcomp : ¬ i.Prime)
    (hd : 2 * d = i) (hd2 : 2 ≤ d)
    (hS : S ⊆ Finset.range i) (hcard : S.card = d)
    (h0 : 0 ∉ S) (hlast : i - 1 ∈ S)
    (hs_dvd : (∏ t ∈ S, smoothPart i (n - t)) ∣ (i - 1).factorial)
    (hj_fall : (i - 1).factorial * j ^ (i - 2) < ∏ r ∈ Finset.range (i - 1), (j - r))
    (hx_prod : ∏ a ∈ Finset.range i, (j - (i - 1) + a) < 2 * (j - (i - 1)) ^ i) :
    Nonempty (L3Data n i j d S) := by
  have hi4 : 4 ≤ i := by omega
  have hij : i < j := h.2.1
  have hjn : j ≤ n / 2 := h.2.2.1
  have hin : i ≤ n := by omega
  have hn_lt_j2 : n < j ^ 2 := counterexample_lt_sq h
  set S' := S.erase (i - 1)
  have hS'_card : S'.card = d - 1 := by
    rw [Finset.card_erase_of_mem hlast, hcard]
  have hS'_sub_pred : S' ⊆ Finset.range (i - 1) := by
    intro t ht
    have hne : t ≠ i - 1 := (Finset.mem_erase.mp ht).1
    have hti : t < i := Finset.mem_range.mp (hS (Finset.mem_of_mem_erase ht))
    exact Finset.mem_range.mpr (by omega)
  have hS'_pos : ∀ t ∈ S', 1 ≤ t ∧ t ≤ i - 2 := by
    intro t ht
    have hmem : t ∈ S := Finset.mem_of_mem_erase ht
    have hne0 : t ≠ 0 := fun hEq => h0 (hEq ▸ hmem)
    have hlt : t < i - 1 := Finset.mem_range.mp (hS'_sub_pred ht)
    omega
  set s_S := ∏ t ∈ S, smoothPart i (n - t)
  set s_Sp := ∏ t ∈ S', smoothPart i (n - t)
  set s_last := smoothPart i (n - (i - 1))
  have hs_S_mul : s_S = s_last * s_Sp := by
    exact (Finset.mul_prod_erase S (fun t => smoothPart i (n - t)) hlast).symm
  have hs_S_pos : 0 < s_S := by
    apply Nat.pos_of_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    have hti : t < i := Finset.mem_range.mp (hS ht)
    exact Nat.ne_of_gt (smoothPart_pos (by omega))
  have hs_Sp_pos : 0 < s_Sp := by
    apply Nat.pos_of_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    have hti : t < i := Finset.mem_range.mp (hS (Finset.mem_of_mem_erase ht))
    exact Nat.ne_of_gt (smoothPart_pos (by omega))
  have hs_last_pos : 0 < s_last := smoothPart_pos (by omega)
  set M_last := roughPart i (n - (i - 1))
  set M_Sp := ∏ t ∈ S', roughPart i (n - t)
  have hM_last_pos : 0 < M_last := roughPart_pos (by omega)
  have hM_Sp_pos : 0 < M_Sp := by
    apply Nat.pos_of_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    have hti : t < i := Finset.mem_range.mp (hS (Finset.mem_of_mem_erase ht))
    exact Nat.ne_of_gt (roughPart_pos (by omega))
  have hsplit_last : s_last * M_last = n - (i - 1) := smoothPart_mul_roughPart (by omega)
  set P := ∏ t ∈ S', (i - 1 - t)
  have hP_img_sub : S'.image (fun t => i - 1 - t) ⊆ Finset.Icc 1 (i - 2) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    have := hS'_pos t ht
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hP_inj : Set.InjOn (fun t => i - 1 - t) S' := by
    intro a ha b hb hEq
    dsimp only at hEq
    have := hS'_pos a ha
    have := hS'_pos b hb
    omega
  have hP_eq_img : P = ∏ y ∈ S'.image (fun t => i - 1 - t), y := by
    rw [Finset.prod_image (fun a ha b hb hEq => hP_inj ha hb hEq)]
  have hP_dvd_pred : P ∣ (i - 2).factorial := by
    rw [hP_eq_img, ← prod_Icc_one_eq_factorial]
    exact Finset.prod_dvd_prod_of_subset _ _ id hP_img_sub
  have hP_ge : (d - 1).factorial ≤ P := by
    rw [hP_eq_img]
    have hcard_img : (S'.image (fun t => i - 1 - t)).card = d - 1 := by
      rw [Finset.card_image_of_injOn hP_inj, hS'_card]
    rw [← hcard_img]
    apply factorial_le_prod_of_pos
    intro y hy
    exact (Finset.mem_Icc.mp (hP_img_sub hy)).1
  have hP_pos : 0 < P := lt_of_lt_of_le (Nat.factorial_pos _) hP_ge
  have hfact_split : (i - 1).factorial = (i - 1) * (i - 2).factorial := by
    have hEq : i - 1 = (i - 2) + 1 := by omega
    conv_lhs => rw [hEq, Nat.factorial_succ]
    rw [← hEq]
  have hP_dvd_fact : P ∣ (i - 1).factorial := by
    rw [hfact_split]; exact dvd_mul_of_dvd_right hP_dvd_pred _
  set Q := (i - 1).factorial / P
  have hQ_mul_P : Q * P = (i - 1).factorial := Nat.div_mul_cancel hP_dvd_fact
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun h0Q => by
    rw [h0Q, zero_mul] at hQ_mul_P
    exact Nat.factorial_ne_zero _ hQ_mul_P.symm
  have hQ_le : Q ≤ (i - 1).factorial / (d - 1).factorial := by
    rw [Nat.le_div_iff_mul_le (Nat.factorial_pos _)]
    calc Q * (d - 1).factorial ≤ Q * P := Nat.mul_le_mul_left Q hP_ge
      _ = (i - 1).factorial := hQ_mul_P
  have hQ_dvd_fact : Q ∣ (i - 1).factorial := ⟨P, hQ_mul_P.symm⟩
  set q' := (i - 2).factorial / P
  have hq'_mul : q' * P = (i - 2).factorial := Nat.div_mul_cancel hP_dvd_pred
  have hQ_eq_mul : Q = (i - 1) * q' := by
    apply Nat.eq_of_mul_eq_mul_right hP_pos
    calc Q * P = (i - 1).factorial := hQ_mul_P
      _ = (i - 1) * (i - 2).factorial := hfact_split
      _ = (i - 1) * (q' * P) := by rw [hq'_mul]
      _ = ((i - 1) * q') * P := by ring
  have hQ_im1_dvd : (i - 1) ∣ Q := ⟨q', hQ_eq_mul⟩
  have hQ_fact_prime : (i - 1).Prime → Q.factorization (i - 1) = 1 := by
    intro hp
    have hq'_ne : q' ≠ 0 := by
      intro h0q; rw [h0q, zero_mul] at hq'_mul; exact Nat.factorial_ne_zero _ hq'_mul.symm
    have hndvd : ¬ (i - 1) ∣ q' := by
      intro hdq
      have hdf : (i - 1) ∣ (i - 2).factorial := dvd_trans hdq ⟨P, hq'_mul.symm⟩
      have hle := prime_le_of_dvd_factorial hp hdf
      omega
    rw [hQ_eq_mul, Nat.factorization_mul hp.ne_zero hq'_ne, Finsupp.add_apply,
        hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd]
  set x := j - (i - 1)
  have hx_ge : 2 ≤ x := by omega
  set c := Nat.gcd M_last x
  have hc_pos : 0 < c := Nat.gcd_pos_of_pos_left _ hM_last_pos
  have hflt_last : S.filter (i - 1 ≤ ·) = {i - 1} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨htS, hge⟩
      have hti : t < i := Finset.mem_range.mp (hS htS)
      omega
    · rintro rfl
      exact ⟨hlast, le_refl _⟩
  set u := shiftUnit n i j S (i - 1)
  have hu_pos : 0 < u := shiftUnit_pos hS hij hin (by omega)
  have hu_mul_c : u * c = x := by
    have hm := shiftUnit_mul_prod (n := n) (i := i) (j := j) hS hin (i - 1)
    rw [hflt_last, Finset.prod_singleton] at hm
    exact hm
  set U := ∏ r ∈ Finset.range i, shiftUnit n i j S r
  set V := ∏ r ∈ Finset.range (i - 1), shiftUnit n i j S r
  have hU_mul : U = V * u := by
    have hrange : Finset.range i = Finset.range ((i - 1) + 1) := by congr 1; omega
    change ∏ r ∈ Finset.range i, shiftUnit n i j S r =
      (∏ r ∈ Finset.range (i - 1), shiftUnit n i j S r) * shiftUnit n i j S (i - 1)
    rw [hrange, Finset.prod_range_succ]
  have hV_pos : 0 < V := by
    apply Nat.pos_of_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    have hri : r < i - 1 := Finset.mem_range.mp hr
    exact Nat.ne_of_gt (shiftUnit_pos hS hij hin (by omega))
  have hU_pos : 0 < U := by rw [hU_mul]; exact Nat.mul_pos hV_pos hu_pos
  have hM_Sp_dvd : M_Sp ∣ ∏ r ∈ Finset.range (i - 1), (j - r) :=
    prod_roughPart_dvd_prod_range h hcomp hS'_sub_pred (by omega)
  set k := (∏ r ∈ Finset.range (i - 1), (j - r)) / M_Sp
  have hk_mul : k * M_Sp = ∏ r ∈ Finset.range (i - 1), (j - r) :=
    Nat.div_mul_cancel hM_Sp_dvd
  have hM_S_split : ∏ t ∈ S, roughPart i (n - t) = M_last * M_Sp :=
    (Finset.mul_prod_erase S (fun t => roughPart i (n - t)) hlast).symm
  have hk_mul_c : k * c = V * M_last := by
    have hprod_i : ∏ r ∈ Finset.range i, (j - r) = (∏ r ∈ Finset.range (i - 1), (j - r)) * x := by
      have hrange : Finset.range i = Finset.range ((i - 1) + 1) := by congr 1; omega
      rw [hrange, Finset.prod_range_succ]
    have hbig : (k * c) * (u * M_Sp) = (V * M_last) * (u * M_Sp) := by
      calc (k * c) * (u * M_Sp)
          = (k * M_Sp) * (u * c) := by ring
        _ = (∏ r ∈ Finset.range (i - 1), (j - r)) * x := by rw [hk_mul, hu_mul_c]
        _ = ∏ r ∈ Finset.range i, (j - r) := hprod_i.symm
        _ = U * (∏ t ∈ S, roughPart i (n - t)) := (L2_U_mul_prod_roughPart h hcomp hS).symm
        _ = (V * u) * (M_last * M_Sp) := by rw [hU_mul, hM_S_split]
        _ = (V * M_last) * (u * M_Sp) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hu_pos hM_Sp_pos) hbig
  -- Master congruence: k ≡ Q * s_Sp [MOD c]
  have hmod_j : (∏ r ∈ Finset.range (i - 1), (j - r)) ≡ Q * P [MOD c] := by
    have h1 : (∏ r ∈ Finset.range (i - 1), (j - r)) ≡
        (∏ r ∈ Finset.range (i - 1), (i - 1 - r)) [MOD c] := by
      apply modEq_finset_prod
      intro r hr
      have hri : r < i - 1 := Finset.mem_range.mp hr
      have hsub : j - r = (i - 1 - r) + x := by omega
      rw [hsub]
      have hcx : c ∣ x := Nat.gcd_dvd_right _ _
      rcases hcx with ⟨q, hq⟩
      rw [hq, Nat.ModEq, Nat.add_mul_mod_self_left]
    have h2 : ∏ r ∈ Finset.range (i - 1), (i - 1 - r) = Q * P := by
      rw [← descFactorial_eq_prod_range, Nat.descFactorial_self, hQ_mul_P]
    exact h2 ▸ h1
  have hmod_n : s_Sp * M_Sp ≡ P [MOD c] := by
    have hprod_eq : s_Sp * M_Sp = ∏ t ∈ S', (n - t) := by
      unfold s_Sp M_Sp
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro t ht
      have hti : t < i := Finset.mem_range.mp (hS (Finset.mem_of_mem_erase ht))
      exact smoothPart_mul_roughPart (by omega)
    rw [hprod_eq]
    apply modEq_finset_prod
    intro t ht
    have hlt : t < i - 1 := Finset.mem_range.mp (hS'_sub_pred ht)
    have hsub : n - t = (i - 1 - t) + (n - (i - 1)) := by omega
    rw [hsub]
    have hcn : c ∣ n - (i - 1) := dvd_trans (Nat.gcd_dvd_left _ _) (roughPart_dvd (by omega))
    rcases hcn with ⟨q, hq⟩
    rw [hq, Nat.ModEq, Nat.add_mul_mod_self_left]
  have hmod_kP : k * P ≡ (Q * s_Sp) * P [MOD c] := by
    have h1 : k * P ≡ k * (s_Sp * M_Sp) [MOD c] := (Nat.ModEq.refl k).mul hmod_n.symm
    have h2 : s_Sp * (k * M_Sp) ≡ s_Sp * (Q * P) [MOD c] := by
      rw [hk_mul]; exact (Nat.ModEq.refl s_Sp).mul hmod_j
    have hEq1 : k * (s_Sp * M_Sp) = s_Sp * (k * M_Sp) := by ring
    have hEq2 : s_Sp * (Q * P) = (Q * s_Sp) * P := by ring
    rw [hEq1] at h1
    rw [hEq2] at h2
    exact h1.trans h2
  have hcop_P_c : Nat.Coprime P c := by
    have h1 : Nat.Coprime M_last (i - 1).factorial := coprime_roughPart_factorial (by omega)
    exact ((h1.coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right hP_dvd_fact).symm
  have hmod_k : k ≡ Q * s_Sp [MOD c] :=
    Nat.ModEq.cancel_right_of_coprime hcop_P_c.symm hmod_kP
  -- Positivity of m: Q * s_Sp < k
  have hsM_lt : s_Sp * M_Sp < j ^ (i - 2) := by
    have hprod_eq : s_Sp * M_Sp = ∏ t ∈ S', (n - t) := by
      unfold s_Sp M_Sp
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro t ht
      have hti : t < i := Finset.mem_range.mp (hS (Finset.mem_of_mem_erase ht))
      exact smoothPart_mul_roughPart (by omega)
    rw [hprod_eq]
    have hne' : S'.Nonempty := Finset.card_pos.mp (by omega)
    have hlt := finset_prod_lt_const S' (fun t => n - t) (j ^ 2) hne' (fun t _ => by omega)
    rw [hS'_card, ← pow_mul] at hlt
    have hexp : 2 * (d - 1) = i - 2 := by omega
    rwa [hexp] at hlt
  have hQs_lt_k : Q * s_Sp < k := by
    have hQ_le_fact : Q ≤ (i - 1).factorial := Nat.le_of_dvd (Nat.factorial_pos _) hQ_dvd_fact
    have h1 : (Q * s_Sp) * M_Sp < k * M_Sp := by
      calc (Q * s_Sp) * M_Sp
          = Q * (s_Sp * M_Sp) := by ring
        _ < Q * j ^ (i - 2) := Nat.mul_lt_mul_of_pos_left hsM_lt hQ_pos
        _ ≤ (i - 1).factorial * j ^ (i - 2) := Nat.mul_le_mul_right _ hQ_le_fact
        _ < ∏ r ∈ Finset.range (i - 1), (j - r) := hj_fall
        _ = k * M_Sp := hk_mul.symm
    exact Nat.lt_of_mul_lt_mul_right h1
  have hc_dvd_sub : c ∣ k - Q * s_Sp :=
    (Nat.modEq_iff_dvd' (le_of_lt hQs_lt_k)).mp hmod_k.symm
  set m := (k - Q * s_Sp) / c
  have hm_mul_c : m * c = k - Q * s_Sp := Nat.div_mul_cancel hc_dvd_sub
  have hk_eq : k = m * c + Q * s_Sp := by
    rw [hm_mul_c]
    exact (Nat.sub_add_cancel (le_of_lt hQs_lt_k)).symm
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by
    rw [hm0, zero_mul, zero_add] at hk_eq
    exact (ne_of_gt hQs_lt_k) hk_eq
  -- Quadratic parameterization identity
  have hquad : V * u ^ 2 * (n - (i - 1)) = m * s_last * x ^ 2 + Q * s_S * u * x := by
    calc V * u ^ 2 * (n - (i - 1))
        = V * u ^ 2 * (s_last * M_last) := by rw [hsplit_last]
      _ = u ^ 2 * s_last * (V * M_last) := by ring
      _ = u ^ 2 * s_last * (k * c) := by rw [hk_mul_c]
      _ = u ^ 2 * s_last * ((m * c + Q * s_Sp) * c) := by rw [hk_eq]
      _ = m * s_last * (u * c) ^ 2 + Q * (s_last * s_Sp) * u * (u * c) := by ring
      _ = m * s_last * x ^ 2 + Q * s_S * u * x := by rw [hu_mul_c, ← hs_S_mul]
  -- Equation (E)
  have heq_E : U * (∏ t ∈ S, (n - t)) = s_S * ∏ a ∈ Finset.range i, (x + a) := by
    have hE := L2_equation_E h hcomp hS
    rw [prod_sub_range_eq_prod_add_range (le_of_lt hij)] at hE
    exact hE
  -- Bounds on U * (n - (i - 1))^d and (m * s_last)^d
  have hlow_S : (n - (i - 1)) ^ d ≤ ∏ t ∈ S, (n - t) := by
    calc (n - (i - 1)) ^ d
        = ∏ _t ∈ S, (n - (i - 1)) := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ t ∈ S, (n - t) := by
          apply Finset.prod_le_prod
          intro t ht
          have hti : t < i := Finset.mem_range.mp (hS ht)
          omega
  have hbound_U : U * (n - (i - 1)) ^ d < 2 * s_S * x ^ (2 * d) := by
    calc U * (n - (i - 1)) ^ d
        ≤ U * ∏ t ∈ S, (n - t) := Nat.mul_le_mul_left U hlow_S
      _ = s_S * ∏ a ∈ Finset.range i, (x + a) := heq_E
      _ < s_S * (2 * x ^ i) := Nat.mul_lt_mul_of_pos_left hx_prod hs_S_pos
      _ = 2 * s_S * x ^ (2 * d) := by rw [← hd]; ring
  have hbound_m : (m * s_last) ^ d < 2 * s_S * V ^ (d - 1) * u ^ (2 * d - 1) := by
    have hms_lt : m * s_last * x ^ 2 < V * u ^ 2 * (n - (i - 1)) := by
      rw [hquad]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hQ_pos hs_S_pos) hu_pos) (by omega))
    have hpow_lt : (m * s_last * x ^ 2) ^ d < (V * u ^ 2 * (n - (i - 1))) ^ d :=
      Nat.pow_lt_pow_left hms_lt (by omega)
    have hLHS_eq : (m * s_last * x ^ 2) ^ d = (m * s_last) ^ d * x ^ (2 * d) := by
      rw [mul_pow, ← pow_mul]
    have hRHS_eq : (V * u ^ 2 * (n - (i - 1))) ^ d =
        V ^ (d - 1) * u ^ (2 * d - 1) * (U * (n - (i - 1)) ^ d) := by
      rw [hU_mul, mul_pow, mul_pow, ← pow_mul]
      have hVd : V ^ d = V ^ (d - 1) * V := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      have hud : u ^ (2 * d) = u ^ (2 * d - 1) * u := by
        conv_lhs => rw [show 2 * d = (2 * d - 1) + 1 by omega, pow_succ]
      rw [hVd, hud]; ring
    have hVu_pos : 0 < V ^ (d - 1) * u ^ (2 * d - 1) :=
      Nat.mul_pos (Nat.pow_pos hV_pos) (Nat.pow_pos hu_pos)
    have hchain : (m * s_last) ^ d * x ^ (2 * d) <
        (2 * s_S * V ^ (d - 1) * u ^ (2 * d - 1)) * x ^ (2 * d) := by
      calc (m * s_last) ^ d * x ^ (2 * d)
          = (m * s_last * x ^ 2) ^ d := hLHS_eq.symm
        _ < (V * u ^ 2 * (n - (i - 1))) ^ d := hpow_lt
        _ = V ^ (d - 1) * u ^ (2 * d - 1) * (U * (n - (i - 1)) ^ d) := hRHS_eq
        _ < V ^ (d - 1) * u ^ (2 * d - 1) * (2 * s_S * x ^ (2 * d)) :=
            Nat.mul_lt_mul_of_pos_left hbound_U hVu_pos
        _ = (2 * s_S * V ^ (d - 1) * u ^ (2 * d - 1)) * x ^ (2 * d) := by ring
    exact Nat.lt_of_mul_lt_mul_right hchain
  -- x = -1 residue laws
  set c' := Nat.gcd M_last (x + 1)
  have hc'_pos : 0 < c' := Nat.gcd_pos_of_pos_left _ hM_last_pos
  have hc'_dvd : (c' : ℤ) ∣ (m : ℤ) - (Q * s_Sp * u : ℤ) := by
    have hcop_cc' : Nat.Coprime (c ^ 2) c' := by
      have hcop_xx1 : Nat.Coprime x (x + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)
      have hcc' : Nat.Coprime c c' :=
        (hcop_xx1.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
      exact hcc'.pow_left 2
    have hid : ((c ^ 2 : ℕ) : ℤ) * ((m : ℤ) - (Q * s_Sp * u : ℤ)) =
        (V : ℤ) * (M_last : ℤ) - (Q * s_Sp * c : ℤ) * ((x + 1 : ℕ) : ℤ) := by
      have h1 : (k : ℤ) * (c : ℤ) = (V : ℤ) * (M_last : ℤ) := by exact_mod_cast hk_mul_c
      have h2 : (m : ℤ) * (c : ℤ) = (k : ℤ) - (Q : ℤ) * (s_Sp : ℤ) := by
        have hkZ : (k : ℤ) = (m : ℤ) * (c : ℤ) + (Q : ℤ) * (s_Sp : ℤ) := by exact_mod_cast hk_eq
        omega
      have h3 : (u : ℤ) * (c : ℤ) = (x : ℤ) := by exact_mod_cast hu_mul_c
      calc ((c ^ 2 : ℕ) : ℤ) * ((m : ℤ) - (Q * s_Sp * u : ℤ))
          = (c : ℤ) * ((m : ℤ) * (c : ℤ) - (Q : ℤ) * (s_Sp : ℤ) * ((u : ℤ) * (c : ℤ))) := by
            push_cast; ring
        _ = (c : ℤ) * (((k : ℤ) - (Q : ℤ) * (s_Sp : ℤ)) - (Q : ℤ) * (s_Sp : ℤ) * (x : ℤ)) := by
            rw [h2, h3]
        _ = (k : ℤ) * (c : ℤ) - (Q : ℤ) * (s_Sp : ℤ) * (c : ℤ) * ((x : ℤ) + 1) := by ring
        _ = (V : ℤ) * (M_last : ℤ) - (Q * s_Sp * c : ℤ) * ((x + 1 : ℕ) : ℤ) := by
            rw [h1]; push_cast; ring
    have hd1 : (c' : ℤ) ∣ (V : ℤ) * (M_last : ℤ) :=
      dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) _
    have hd2 : (c' : ℤ) ∣ (Q * s_Sp * c : ℤ) * ((x + 1 : ℕ) : ℤ) :=
      dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) _
    have hprod_dvd : (c' : ℤ) ∣ ((c ^ 2 : ℕ) : ℤ) * ((m : ℤ) - (Q * s_Sp * u : ℤ)) := by
      rw [hid]; exact dvd_sub hd1 hd2
    exact int_dvd_of_coprime_mul_left hcop_cc'.symm hprod_dvd
  set u_im2 := shiftUnit n i j S (i - 2)
  have hu_im2_pos : 0 < u_im2 := shiftUnit_pos hS hij hin (by omega)
  have hu_im2_dvd_V : u_im2 ∣ V :=
    Finset.dvd_prod_of_mem (fun r => shiftUnit n i j S r) (Finset.mem_range.mpr (by omega))
  have hu_im2_le_V : u_im2 ≤ V := Nat.le_of_dvd hV_pos hu_im2_dvd_V
  have hsub_im2 : j - (i - 2) = x + 1 := by omega
  have hres_mem : i - 2 ∈ S →
      let b := Nat.gcd (roughPart i (n - (i - 2))) (x + 1)
      0 < b ∧
      (b : ℤ) ∣ (m * s_last : ℤ) - (Q * s_S * u : ℤ) + (V * u ^ 2 : ℤ) ∧
      x + 1 = u_im2 * b * c' := by
    intro him2
    set b := Nat.gcd (roughPart i (n - (i - 2))) (x + 1)
    have hb_pos : 0 < b := Nat.gcd_pos_of_pos_left _ (roughPart_pos (by omega))
    have hb_dvd : (b : ℤ) ∣ (m * s_last : ℤ) - (Q * s_S * u : ℤ) + (V * u ^ 2 : ℤ) := by
      have hquad_add : (V : ℤ) * (u : ℤ) ^ 2 * ((n - (i - 2) : ℕ) : ℤ) =
          ((x + 1 : ℕ) : ℤ) * ((m * s_last : ℤ) * ((x : ℤ) - 1) + (Q * s_S * u : ℤ)) +
          ((m * s_last : ℤ) - (Q * s_S * u : ℤ) + (V * u ^ 2 : ℤ)) := by
        have hqZ : (V : ℤ) * (u : ℤ) ^ 2 * ((n - (i - 1) : ℕ) : ℤ) =
            (m : ℤ) * (s_last : ℤ) * (x : ℤ) ^ 2 + (Q : ℤ) * (s_S : ℤ) * (u : ℤ) * (x : ℤ) := by
          exact_mod_cast hquad
        have hstep : ((n - (i - 2) : ℕ) : ℤ) = ((n - (i - 1) : ℕ) : ℤ) + 1 := by
          have : n - (i - 2) = n - (i - 1) + 1 := by omega
          exact_mod_cast this
        calc (V : ℤ) * (u : ℤ) ^ 2 * ((n - (i - 2) : ℕ) : ℤ)
            = (V : ℤ) * (u : ℤ) ^ 2 * ((n - (i - 1) : ℕ) : ℤ) + (V : ℤ) * (u : ℤ) ^ 2 := by
              rw [hstep]; ring
          _ = (m : ℤ) * (s_last : ℤ) * (x : ℤ) ^ 2 + (Q : ℤ) * (s_S : ℤ) * (u : ℤ) * (x : ℤ) +
              (V : ℤ) * (u : ℤ) ^ 2 := by rw [hqZ]
          _ = ((x + 1 : ℕ) : ℤ) * ((m * s_last : ℤ) * ((x : ℤ) - 1) + (Q * s_S * u : ℤ)) +
              ((m * s_last : ℤ) - (Q * s_S * u : ℤ) + (V * u ^ 2 : ℤ)) := by push_cast; ring
      have hdb1 : (b : ℤ) ∣ (V : ℤ) * (u : ℤ) ^ 2 * ((n - (i - 2) : ℕ) : ℤ) :=
        dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (roughPart_dvd (by omega)))) _
      have hdb2 : (b : ℤ) ∣ ((x + 1 : ℕ) : ℤ) * ((m * s_last : ℤ) * ((x : ℤ) - 1) + (Q * s_S * u : ℤ)) :=
        dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) _
      have hdiff : (m * s_last : ℤ) - (Q * s_S * u : ℤ) + (V * u ^ 2 : ℤ) =
          (V : ℤ) * (u : ℤ) ^ 2 * ((n - (i - 2) : ℕ) : ℤ) -
          ((x + 1 : ℕ) : ℤ) * ((m * s_last : ℤ) * ((x : ℤ) - 1) + (Q * s_S * u : ℤ)) := by
        rw [hquad_add]; ring
      rw [hdiff]
      exact dvd_sub hdb1 hdb2
    have hflt_im2 : S.filter (i - 2 ≤ ·) = {i - 2, i - 1} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨htS, hge⟩
        have hti : t < i := Finset.mem_range.mp (hS htS)
        omega
      · rintro (rfl | rfl)
        · exact ⟨him2, le_refl _⟩
        · exact ⟨hlast, by omega⟩
    have hmul_im2 := shiftUnit_mul_prod (n := n) (i := i) (j := j) hS hin (i - 2)
    rw [hflt_im2, Finset.prod_pair (by omega : i - 2 ≠ i - 1), hsub_im2] at hmul_im2
    refine ⟨hb_pos, hb_dvd, ?_⟩
    rw [← hmul_im2]; ring
  have hres_notMem : i - 2 ∉ S → x + 1 = u_im2 * c' := by
    intro hnot
    have hflt_im2 : S.filter (i - 2 ≤ ·) = {i - 1} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨htS, hge⟩
        have hti : t < i := Finset.mem_range.mp (hS htS)
        have hne : t ≠ i - 2 := fun hEq => hnot (hEq ▸ htS)
        omega
      · rintro rfl
        exact ⟨hlast, by omega⟩
    have hmul_im2 := shiftUnit_mul_prod (n := n) (i := i) (j := j) hS hin (i - 2)
    rw [hflt_im2, Finset.prod_singleton, hsub_im2] at hmul_im2
    exact hmul_im2.symm
  exact ⟨{
    S' := S'
    hS'_eq := rfl
    hS'_card := hS'_card
    s_S := s_S
    s_Sp := s_Sp
    s_last := s_last
    hs_S_eq := rfl
    hs_Sp_eq := rfl
    hs_last_eq := rfl
    hs_S_mul := hs_S_mul
    hs_S_dvd := hs_dvd
    hs_S_pos := hs_S_pos
    hs_Sp_pos := hs_Sp_pos
    hs_last_pos := hs_last_pos
    M_last := M_last
    M_Sp := M_Sp
    hM_last_eq := rfl
    hM_Sp_eq := rfl
    hM_last_pos := hM_last_pos
    hM_Sp_pos := hM_Sp_pos
    hsplit_last := hsplit_last
    P := P
    Q := Q
    hP_eq := rfl
    hP_dvd_pred := hP_dvd_pred
    hQ_mul_P := hQ_mul_P
    hQ_pos := hQ_pos
    hQ_le := hQ_le
    hQ_dvd_fact := hQ_dvd_fact
    hQ_im1_dvd := hQ_im1_dvd
    hQ_fact_prime := hQ_fact_prime
    x := x
    hx_eq := rfl
    hx_ge := hx_ge
    c := c
    hc_eq := rfl
    hc_pos := hc_pos
    u := u
    hu_eq := rfl
    hu_pos := hu_pos
    hu_mul_c := hu_mul_c
    U := U
    V := V
    hU_eq := rfl
    hV_eq := rfl
    hU_pos := hU_pos
    hV_pos := hV_pos
    hU_mul := hU_mul
    k := k
    hk_mul := hk_mul
    hk_mul_c := hk_mul_c
    m := m
    hm_pos := hm_pos
    hk_eq := hk_eq
    hquad := hquad
    heq_E := heq_E
    hbound_U := hbound_U
    hbound_m := hbound_m
    c' := c'
    hc'_eq := rfl
    hc'_pos := hc'_pos
    hc'_dvd := hc'_dvd
    u_im2 := u_im2
    hu_im2_eq := rfl
    hu_im2_pos := hu_im2_pos
    hu_im2_dvd_V := hu_im2_dvd_V
    hu_im2_le_V := hu_im2_le_V
    hres_mem := hres_mem
    hres_notMem := hres_notMem
  }⟩

/-! ## Section: L4_CaseI4.lean -/

/-! ### Levi ben Gerson's Theorem (`|2^a - 3^b| = 1 ⇒ max(2^a, 3^b) < 40`) -/

private lemma pow_mul_mod_eq_one {base step mod : ℕ} (hmod : 1 < mod) (h : base ^ step % mod = 1) (q : ℕ) :
    base ^ (step * q) % mod = 1 := by
  induction q with
  | zero =>
    simpa using Nat.mod_eq_of_lt hmod
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih, h]
    simpa using Nat.mod_eq_of_lt hmod

private lemma levi_2pow_sub_3pow {a b : ℕ} (h40 : 40 ≤ 2 ^ a) (heq : 2 ^ a = 3 ^ b + 1) :
    False := by
  have hb2 : 2 ≤ b := by
    by_contra hlt
    push Not at hlt
    interval_cases b <;> omega
  have h9_dvd : 9 ∣ 3 ^ b := by
    have : 3 ^ 2 ∣ 3 ^ b := Nat.pow_dvd_pow 3 hb2
    simpa using this
  have hmod9 : 2 ^ a % 9 = 1 := by
    rcases h9_dvd with ⟨q, hq⟩
    have : 2 ^ a = 1 + 9 * q := by omega
    rw [this, Nat.add_mul_mod_self_left]
  have h6q9 : 2 ^ (6 * (a / 6)) % 9 = 1 :=
    pow_mul_mod_eq_one (by decide : 1 < 9) (by decide : 2 ^ 6 % 9 = 1) (a / 6)
  have hr9 : 2 ^ (a % 6) % 9 = 1 := by
    have ha : a = 6 * (a / 6) + a % 6 := (Nat.div_add_mod a 6).symm
    have h1 : 2 ^ a % 9 = (2 ^ (6 * (a / 6)) % 9 * (2 ^ (a % 6) % 9)) % 9 := by
      conv_lhs => rw [ha, pow_add, Nat.mul_mod]
    rw [hmod9, h6q9, one_mul, Nat.mod_mod] at h1
    exact h1.symm
  have ha_mod6 : a % 6 = 0 := by
    have hlt6 : a % 6 < 6 := Nat.mod_lt a (by decide)
    set r := a % 6
    interval_cases r <;> simp at hr9
    rfl
  have ha_eq : a = 6 * (a / 6) := by omega
  have hmod7 : 2 ^ a % 7 = 1 := by
    rw [ha_eq]
    exact pow_mul_mod_eq_one (by decide : 1 < 7) (by decide : 2 ^ 6 % 7 = 1) (a / 6)
  have h7_dvd : 7 ∣ 3 ^ b := by
    have h1 : 7 ∣ 2 ^ a - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h2 : 2 ^ a - 1 = 3 ^ b := by omega
    rwa [h2] at h1
  have h7_dvd_3 : 7 ∣ 3 := (by decide : Nat.Prime 7).dvd_of_dvd_pow h7_dvd
  omega

private lemma levi_3pow_sub_2pow {a b : ℕ} (h40 : 40 ≤ 3 ^ b) (heq : 3 ^ b = 2 ^ a + 1) :
    False := by
  have ha3 : 3 ≤ a := by
    by_contra hlt
    push Not at hlt
    interval_cases a <;> omega
  have h8_dvd : 8 ∣ 2 ^ a := by
    have : 2 ^ 3 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha3
    simpa using this
  have hmod8 : 3 ^ b % 8 = 1 := by
    rcases h8_dvd with ⟨q, hq⟩
    have : 3 ^ b = 1 + 8 * q := by omega
    rw [this, Nat.add_mul_mod_self_left]
  have h2q8 : 3 ^ (2 * (b / 2)) % 8 = 1 :=
    pow_mul_mod_eq_one (by decide : 1 < 8) (by decide : 3 ^ 2 % 8 = 1) (b / 2)
  have hr8 : 3 ^ (b % 2) % 8 = 1 := by
    have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
    have h1 : 3 ^ b % 8 = (3 ^ (2 * (b / 2)) % 8 * (3 ^ (b % 2) % 8)) % 8 := by
      conv_lhs => rw [hb, pow_add, Nat.mul_mod]
    rw [hmod8, h2q8, one_mul, Nat.mod_mod] at h1
    exact h1.symm
  have hb_mod2 : b % 2 = 0 := by
    have hlt2 : b % 2 < 2 := Nat.mod_lt b (by decide)
    set r := b % 2
    interval_cases r <;> simp at hr8
    rfl
  set c := b / 2
  have hb_eq : b = 2 * c := by omega
  have hc2 : 2 ≤ c := by
    by_contra hlt
    push Not at hlt
    rw [hb_eq] at h40
    interval_cases c <;> omega
  have h3c9 : 9 ≤ 3 ^ c := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ c := Nat.pow_le_pow_right (by decide) hc2
  have hfac : (3 ^ c - 1) * (3 ^ c + 1) = 2 ^ a := by
    have h1 : (3 ^ c) ^ 2 = 3 ^ b := by rw [hb_eq, mul_comm, pow_mul]
    have h2 : (3 ^ c - 1) * (3 ^ c + 1) = (3 ^ c) ^ 2 - 1 := by
      zify [show 1 ≤ 3 ^ c by omega, show 1 ≤ (3 ^ c) ^ 2 by nlinarith]
      ring
    omega
  obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨3 ^ c + 1, hfac.symm⟩
  obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨3 ^ c - 1, by rw [mul_comm]; exact hfac.symm⟩
  have hu2 : 2 ≤ u := by
    by_contra hlt; push Not at hlt; interval_cases u <;> omega
  have hv2 : 2 ≤ v := by
    by_contra hlt; push Not at hlt; interval_cases v <;> omega
  have h4u : 4 ∣ 2 ^ u := by simpa using Nat.pow_dvd_pow 2 hu2
  have h4v : 4 ∣ 2 ^ v := by simpa using Nat.pow_dvd_pow 2 hv2
  have hdiff : 2 ^ v - 2 ^ u = 2 := by omega
  have h4_dvd_2 : 4 ∣ 2 := hdiff ▸ Nat.dvd_sub h4v h4u
  omega

private lemma eq_pow2_mul_pow3_of_prime_lt_five {m : ℕ} (hm : 0 < m)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ m → p < 5) :
    m = 2 ^ m.factorization 2 * 3 ^ m.factorization 3 := by
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
  have hsub : m.primeFactors ⊆ {2, 3} := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    have hlt5 := hsm p hp.1 hp.2.1
    have hp2 := hp.1.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h4 : p = 4
    · subst h4; exact absurd hp.1 (by decide)
    · omega
  have hprod_eq : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    have := Nat.prod_factorization_pow_eq_self hm_ne
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this
  have hfull : ∏ p ∈ m.primeFactors, p ^ m.factorization p =
      ∏ p ∈ ({2, 3} : Finset ℕ), p ^ m.factorization p := by
    apply Finset.prod_subset hsub
    intro p _ hp_not
    have hf0 : m.factorization p = 0 := by
      rw [← Nat.support_factorization] at hp_not
      exact Finsupp.notMem_support_iff.mp hp_not
    rw [hf0, pow_zero]
  rw [hprod_eq, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)] at hfull
  exact hfull

private lemma smooth_3_consec_lt_40 {n : ℕ} (h40 : 40 ≤ n)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ n * (n - 1) → p < 5) : False := by
  have hn : n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 :=
    eq_pow2_mul_pow3_of_prime_lt_five (by omega)
      (fun p hp hd => hsm p hp (dvd_mul_of_dvd_left hd _))
  have hn1 : n - 1 = 2 ^ (n - 1).factorization 2 * 3 ^ (n - 1).factorization 3 :=
    eq_pow2_mul_pow3_of_prime_lt_five (by omega)
      (fun p hp hd => hsm p hp (dvd_mul_of_dvd_right hd _))
  set a1 := n.factorization 2
  set b1 := n.factorization 3
  set a2 := (n - 1).factorization 2
  set b2 := (n - 1).factorization 3
  have hcop : Nat.Coprime n (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    rw [this]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (n - 1))).symm
  have hnot2 : ¬ (1 ≤ a1 ∧ 1 ≤ a2) := by
    rintro ⟨ha1, ha2⟩
    have d1 : 2 ∣ n := by rw [hn]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have d2 : 2 ∣ n - 1 := by rw [hn1]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have := Nat.dvd_gcd d1 d2
    rw [hcop.gcd_eq_one] at this
    omega
  have hnot3 : ¬ (1 ≤ b1 ∧ 1 ≤ b2) := by
    rintro ⟨hb1, hb2⟩
    have d1 : 3 ∣ n := by rw [hn]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
    have d2 : 3 ∣ n - 1 := by rw [hn1]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
    have := Nat.dvd_gcd d1 d2
    rw [hcop.gcd_eq_one] at this
    omega
  by_cases ha1 : a1 = 0
  · by_cases hb1 : b1 = 0
    · rw [ha1, hb1] at hn; simp at hn; omega
    · have hb2 : b2 = 0 := by omega
      rw [ha1, pow_zero, one_mul] at hn
      rw [hb2, pow_zero, mul_one] at hn1
      exact levi_3pow_sub_2pow (a := a2) (b := b1) (by omega) (by omega)
  · have ha2 : a2 = 0 := by omega
    by_cases hb1 : b1 = 0
    · rw [hb1, pow_zero, mul_one] at hn
      rw [ha2, pow_zero, one_mul] at hn1
      exact levi_2pow_sub_3pow (a := a1) (b := b2) (by omega) (by omega)
    · have hb2 : b2 = 0 := by omega
      rw [ha2, hb2] at hn1; simp at hn1; omega

/-! ### Subcase `i = 4, S = {1, 3}` -/

private lemma L4_case_S13 {n j : ℕ} (h : IsCounterexample n 4 j) (hj20 : 20 ≤ j)
    (hs_dvd : smoothPart 4 (n - 1) * smoothPart 4 (n - 3) ∣ 6) :
    n ^ 6 < 10 ^ 6 * j ^ 11 := by
  have hjn : j ≤ n / 2 := h.2.2.1
  have hn40 : 40 ≤ n := by omega
  have hcomp4 : ¬ Nat.Prime 4 := by decide
  set s1 := smoothPart 4 (n - 1)
  set M1 := roughPart 4 (n - 1)
  set s3 := smoothPart 4 (n - 3)
  set M3 := roughPart 4 (n - 3)
  have hs1_pos : 0 < s1 := smoothPart_pos (by omega)
  have hM1_pos : 0 < M1 := roughPart_pos (by omega)
  have hs3_pos : 0 < s3 := smoothPart_pos (by omega)
  have hM3_pos : 0 < M3 := roughPart_pos (by omega)
  have hsplit1 : s1 * M1 = n - 1 := smoothPart_mul_roughPart (by omega)
  have hsplit3 : s3 * M3 = n - 3 := smoothPart_mul_roughPart (by omega)
  have hs13_le : s1 * s3 ≤ 6 := Nat.le_of_dvd (by decide) hs_dvd
  have hs1_le : s1 ≤ 6 := le_trans (Nat.le_mul_of_pos_right s1 hs3_pos) hs13_le
  have hs3_le : s3 ≤ 6 := le_trans (Nat.le_mul_of_pos_left s3 hs1_pos) hs13_le
  -- M1 ∣ j * (j - 1)
  have hM1_dvd : M1 ∣ j * (j - 1) := by
    have hd := prod_roughPart_dvd_prod_range (S := {1}) (m := 2) h hcomp4
      (by intro t ht; simp at ht; subst ht; exact Finset.mem_range.mpr (by decide)) (by decide)
    simpa [Finset.prod_range_succ] using hd
  set k := j * (j - 1) / M1
  have hk_mul : k * M1 = j * (j - 1) := Nat.div_mul_cancel hM1_dvd
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hk_mul
    have : 0 < j * (j - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  -- Shift-gap factorization of M3
  set m0 := Nat.gcd M3 j
  set m1 := Nat.gcd M3 (j - 1)
  set d2 := Nat.gcd M3 (j - 2)
  set d3 := Nat.gcd M3 (j - 3)
  have hM3_fac : M3 = m0 * m1 * d2 * d3 := by
    have hf := L2_roughPart_eq_prod_gcd h hcomp4 (by decide : 3 < 4)
    simpa [Finset.prod_range_succ, m0, m1, d2, d3] using hf
  set M3' := m0 * m1
  have hM3'_dvd_M3 : M3' ∣ M3 := ⟨d2 * d3, by rw [hM3_fac]; ring⟩
  have hd2_dvd_M3 : d2 ∣ M3 := Nat.gcd_dvd_left _ _
  have hd3_dvd_M3 : d3 ∣ M3 := Nat.gcd_dvd_left _ _
  -- M3' ∣ k
  have hM3'_dvd_k : M3' ∣ k := by
    have hcop01 : Nat.Coprime m0 m1 := by
      have hjcop : Nat.Coprime j (j - 1) := by
        have : j = (j - 1) + 1 := by omega
        rw [this]
        exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (j - 1))).symm
      exact (hjcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hM3'_dvd_jj1 : M3' ∣ j * (j - 1) := by
      have hm0 : m0 ∣ j * (j - 1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
      have hm1 : m1 ∣ j * (j - 1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
      exact hcop01.mul_dvd_of_dvd_of_dvd hm0 hm1
    rw [← hk_mul] at hM3'_dvd_jj1
    have hcop_M3_M1 : Nat.Coprime M3 M1 :=
      (coprime_roughPart_sub (by decide : 1 < 4) (by decide : 3 < 4) (by decide) (by omega)).symm
    exact (hcop_M3_M1.coprime_dvd_left hM3'_dvd_M3).dvd_of_dvd_mul_right hM3'_dvd_jj1
  -- Divisibilities for d2 and d3
  have h2_id2 : 2 * ((k : ℤ) - (s1 : ℤ)) =
      (s1 : ℤ) * ((j - 2 : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ) - (k : ℤ) * ((n - 3 : ℕ) : ℤ) := by
    have h1 : (s1 : ℤ) * (M1 : ℤ) = ((n - 3 : ℕ) : ℤ) + 2 := by
      have : s1 * M1 = (n - 3) + 2 := by omega
      exact_mod_cast this
    have h2 : (k : ℤ) * (M1 : ℤ) = (j : ℤ) * ((j : ℤ) - 1) := by
      have : (k : ℤ) * (M1 : ℤ) = (j : ℤ) * ((j - 1 : ℕ) : ℤ) := by exact_mod_cast hk_mul
      have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
      rw [hj1] at this; exact this
    have hj2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
    have hjp1 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by omega
    rw [hj2, hjp1]
    calc 2 * ((k : ℤ) - (s1 : ℤ))
        = (s1 : ℤ) * ((j : ℤ) * ((j : ℤ) - 1) - 2) - (k : ℤ) * ((s1 : ℤ) * (M1 : ℤ) - 2) +
          (s1 : ℤ) * ((k : ℤ) * (M1 : ℤ) - (j : ℤ) * ((j : ℤ) - 1)) := by ring
      _ = (s1 : ℤ) * (((j : ℤ) - 2) * ((j : ℤ) + 1)) - (k : ℤ) * ((n - 3 : ℕ) : ℤ) + 0 := by
          rw [h1, h2]; ring
      _ = (s1 : ℤ) * ((j : ℤ) - 2) * ((j : ℤ) + 1) - (k : ℤ) * ((n - 3 : ℕ) : ℤ) := by ring
  have h2_id3 : 2 * ((k : ℤ) - 3 * (s1 : ℤ)) =
      (s1 : ℤ) * ((j - 3 : ℕ) : ℤ) * ((j + 2 : ℕ) : ℤ) - (k : ℤ) * ((n - 3 : ℕ) : ℤ) := by
    have h1 : (s1 : ℤ) * (M1 : ℤ) = ((n - 3 : ℕ) : ℤ) + 2 := by
      have : s1 * M1 = (n - 3) + 2 := by omega
      exact_mod_cast this
    have h2 : (k : ℤ) * (M1 : ℤ) = (j : ℤ) * ((j : ℤ) - 1) := by
      have : (k : ℤ) * (M1 : ℤ) = (j : ℤ) * ((j - 1 : ℕ) : ℤ) := by exact_mod_cast hk_mul
      have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
      rw [hj1] at this; exact this
    have hj3 : ((j - 3 : ℕ) : ℤ) = (j : ℤ) - 3 := by omega
    have hjp2 : ((j + 2 : ℕ) : ℤ) = (j : ℤ) + 2 := by omega
    rw [hj3, hjp2]
    calc 2 * ((k : ℤ) - 3 * (s1 : ℤ))
        = (s1 : ℤ) * ((j : ℤ) * ((j : ℤ) - 1) - 6) - (k : ℤ) * ((s1 : ℤ) * (M1 : ℤ) - 2) +
          (s1 : ℤ) * ((k : ℤ) * (M1 : ℤ) - (j : ℤ) * ((j : ℤ) - 1)) := by ring
      _ = (s1 : ℤ) * (((j : ℤ) - 3) * ((j : ℤ) + 2)) - (k : ℤ) * ((n - 3 : ℕ) : ℤ) + 0 := by
          rw [h1, h2]; ring
      _ = (s1 : ℤ) * ((j : ℤ) - 3) * ((j : ℤ) + 2) - (k : ℤ) * ((n - 3 : ℕ) : ℤ) := by ring
  have hcop_M3_6 : Nat.Coprime M3 6 := coprime_roughPart_factorial (i := 4) (by omega)
  have hd2_dvd : (d2 : ℤ) ∣ (k : ℤ) - (s1 : ℤ) := by
    have hcop2 : Nat.Coprime d2 2 :=
      (hcop_M3_6.coprime_dvd_left hd2_dvd_M3).coprime_dvd_right (by decide : 2 ∣ 6)
    apply int_dvd_of_coprime_mul_left hcop2
    simp only [Nat.cast_ofNat]
    rw [h2_id2]
    refine dvd_sub ?_ ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) _) _
    · exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (dvd_trans hd2_dvd_M3 (roughPart_dvd (by omega)))) _
  have hd3_dvd : (d3 : ℤ) ∣ (k : ℤ) - 3 * (s1 : ℤ) := by
    have hcop3 : Nat.Coprime d3 2 :=
      (hcop_M3_6.coprime_dvd_left hd3_dvd_M3).coprime_dvd_right (by decide : 2 ∣ 6)
    apply int_dvd_of_coprime_mul_left hcop3
    simp only [Nat.cast_ofNat]
    rw [h2_id3]
    refine dvd_sub ?_ ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) _) _
    · exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (dvd_trans hd3_dvd_M3 (roughPart_dvd (by omega)))) _
  -- Helper: any prime dividing M3 is ≥ 5 and divides j - r for some r ≤ 3
  have hprime_M3 : ∀ p : ℕ, p.Prime → p ∣ M3 → 5 ≤ p ∧ (p ∣ j ∨ p ∣ j - 1 ∨ p ∣ j - 2 ∨ p ∣ j - 3) := by
    intro p hp hpM
    have hge4 : 4 ≤ p := prime_ge_of_dvd_roughPart (by omega) hp hpM
    have hge5 : 5 ≤ p := by
      have hne4 : p ≠ 4 := fun hEq => hcomp4 (hEq ▸ hp)
      omega
    refine ⟨hge5, ?_⟩
    rw [hM3_fac] at hpM
    rcases hp.dvd_mul.mp hpM with h123 | h4
    · rcases hp.dvd_mul.mp h123 with h12 | h3
      · rcases hp.dvd_mul.mp h12 with h1 | h2
        · exact Or.inl (dvd_trans h1 (Nat.gcd_dvd_right _ _))
        · exact Or.inr (Or.inl (dvd_trans h2 (Nat.gcd_dvd_right _ _)))
      · exact Or.inr (Or.inr (Or.inl (dvd_trans h3 (Nat.gcd_dvd_right _ _))))
    · exact Or.inr (Or.inr (Or.inr (dvd_trans h4 (Nat.gcd_dvd_right _ _))))
  -- Case split on degenerate k = s1, k = 3 * s1, and generic
  by_cases hk1 : k = s1
  · exfalso
    rw [hk1] at h2_id2
    have hEq_nat : n - 3 = (j - 2) * (j + 1) := by
      have h0 : (s1 : ℤ) * ((j - 2 : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ) = (s1 : ℤ) * ((n - 3 : ℕ) : ℤ) := by
        linarith
      have hcancel : ((j - 2 : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ) = ((n - 3 : ℕ) : ℤ) := by
        have hs1Z : (s1 : ℤ) ≠ 0 := by omega
        exact mul_left_cancel₀ hs1Z (by linarith)
      exact_mod_cast hcancel.symm
    have hcop_jp1 : Nat.Coprime M3 (j + 1) := by
      apply Nat.coprime_of_dvd
      intro p hp hpM hpj1
      rcases hprime_M3 p hp hpM with ⟨hge5, h0 | h1 | h2 | h3⟩
      · have : p ∣ (j + 1) - j := Nat.dvd_sub hpj1 h0
        have : p ≤ 1 := Nat.le_of_dvd (by omega) (by simpa using this)
        omega
      · have : p ∣ (j + 1) - (j - 1) := Nat.dvd_sub hpj1 h1
        have hsub : (j + 1) - (j - 1) = 2 := by omega
        have : p ≤ 2 := Nat.le_of_dvd (by omega) (hsub ▸ this)
        omega
      · have : p ∣ (j + 1) - (j - 2) := Nat.dvd_sub hpj1 h2
        have hsub : (j + 1) - (j - 2) = 3 := by omega
        have : p ≤ 3 := Nat.le_of_dvd (by omega) (hsub ▸ this)
        omega
      · have : p ∣ (j + 1) - (j - 3) := Nat.dvd_sub hpj1 h3
        have hsub : (j + 1) - (j - 3) = 4 := by omega
        have : p ≤ 4 := Nat.le_of_dvd (by omega) (hsub ▸ this)
        omega
    have hM3_dvd_j2 : M3 ∣ j - 2 := by
      have : M3 ∣ (j - 2) * (j + 1) := hEq_nat ▸ roughPart_dvd (by omega)
      exact hcop_jp1.dvd_of_dvd_mul_right this
    have hM3_le : M3 ≤ j - 2 := Nat.le_of_dvd (by omega) hM3_dvd_j2
    have hle : (j - 2) * (j + 1) ≤ 6 * (j - 2) := by
      calc (j - 2) * (j + 1) = n - 3 := hEq_nat.symm
        _ = s3 * M3 := hsplit3.symm
        _ ≤ 6 * (j - 2) := Nat.mul_le_mul hs3_le hM3_le
    nlinarith
  · by_cases hk3 : k = 3 * s1
    · exfalso
      rw [hk3] at h2_id3
      have hEq_nat : 3 * (n - 3) = (j - 3) * (j + 2) := by
        have h0 : (s1 : ℤ) * (((j - 3 : ℕ) : ℤ) * ((j + 2 : ℕ) : ℤ)) =
            (s1 : ℤ) * (3 * ((n - 3 : ℕ) : ℤ)) := by
          have hk3Z : ((3 * s1 : ℕ) : ℤ) = 3 * (s1 : ℤ) := by push_cast; rfl
          rw [hk3Z] at h2_id3
          linarith
        have hs1Z : (s1 : ℤ) ≠ 0 := by omega
        have hcancel : ((j - 3 : ℕ) : ℤ) * ((j + 2 : ℕ) : ℤ) = 3 * ((n - 3 : ℕ) : ℤ) :=
          mul_left_cancel₀ hs1Z h0
        exact_mod_cast hcancel.symm
      have hM3_dvd_j3 : M3 ∣ j - 3 := by
        rw [Nat.dvd_iff_prime_pow_dvd_dvd]
        intro p e hp hpe
        by_cases he0 : e = 0
        · subst he0; simp
        · have hpM : p ∣ M3 := dvd_trans (dvd_pow_self p he0) hpe
          rcases hprime_M3 p hp hpM with ⟨hge5, hdisj⟩
          by_cases hp5 : p = 5
          · subst hp5
            have h5_prod : 5 ∣ (j - 3) * (j + 2) := by
              rw [← hEq_nat]
              exact dvd_mul_of_dvd_right (dvd_trans hpM (roughPart_dvd (by omega))) 3
            have h5_j3 : 5 ∣ j - 3 := by
              rcases hp.dvd_mul.mp h5_prod with h1 | h2
              · exact h1
              · have : j - 3 + 5 = j + 2 := by omega
                rcases h2 with ⟨q, hq⟩
                exact ⟨q - 1, by omega⟩
            have hndvd_012 : ¬ 5 ∣ m0 * m1 * d2 := by
              intro h5m
              have h5_cases : 5 ∣ j ∨ 5 ∣ j - 1 ∨ 5 ∣ j - 2 := by
                rcases hp.dvd_mul.mp h5m with h12 | h2
                · rcases hp.dvd_mul.mp h12 with h0 | h1
                  · exact Or.inl (dvd_trans h0 (Nat.gcd_dvd_right _ _))
                  · exact Or.inr (Or.inl (dvd_trans h1 (Nat.gcd_dvd_right _ _)))
                · exact Or.inr (Or.inr (dvd_trans h2 (Nat.gcd_dvd_right _ _)))
              rcases h5_j3 with ⟨q, hq⟩
              rcases h5_cases with ⟨q0, hq0⟩ | ⟨q1, hq1⟩ | ⟨q2, hq2⟩ <;> omega
            have hcop5 : Nat.Coprime (5 ^ e) (m0 * m1 * d2) :=
              (hp.coprime_iff_not_dvd.mpr hndvd_012).pow_left e
            rw [hM3_fac] at hpe
            exact dvd_trans (hcop5.dvd_of_dvd_mul_left hpe) (Nat.gcd_dvd_right _ _)
          · have hge7 : 7 ≤ p := by
              have hne6 : p ≠ 6 := fun hEq => (by decide : ¬ Nat.Prime 6) (hEq ▸ hp)
              omega
            have hndvd_jp2 : ¬ p ∣ j + 2 := by
              intro hpj2
              rcases hdisj with h0 | h1 | h2 | h3
              · have : p ∣ (j + 2) - j := Nat.dvd_sub hpj2 h0
                have hsub : (j + 2) - j = 2 := by omega
                have : p ≤ 2 := Nat.le_of_dvd (by omega) (hsub ▸ this)
                omega
              · have : p ∣ (j + 2) - (j - 1) := Nat.dvd_sub hpj2 h1
                have hsub : (j + 2) - (j - 1) = 3 := by omega
                have : p ≤ 3 := Nat.le_of_dvd (by omega) (hsub ▸ this)
                omega
              · have : p ∣ (j + 2) - (j - 2) := Nat.dvd_sub hpj2 h2
                have hsub : (j + 2) - (j - 2) = 4 := by omega
                have : p ≤ 4 := Nat.le_of_dvd (by omega) (hsub ▸ this)
                omega
              · have : p ∣ (j + 2) - (j - 3) := Nat.dvd_sub hpj2 h3
                have hsub : (j + 2) - (j - 3) = 5 := by omega
                have : p ≤ 5 := Nat.le_of_dvd (by omega) (hsub ▸ this)
                omega
            have hcopp : Nat.Coprime (p ^ e) (j + 2) :=
              (hp.coprime_iff_not_dvd.mpr hndvd_jp2).pow_left e
            have hpe_prod : p ^ e ∣ (j - 3) * (j + 2) := by
              rw [← hEq_nat]
              exact dvd_mul_of_dvd_right (dvd_trans hpe (roughPart_dvd (by omega))) 3
            exact hcopp.dvd_of_dvd_mul_right hpe_prod
      have hM3_le : M3 ≤ j - 3 := Nat.le_of_dvd (by omega) hM3_dvd_j3
      have hle : (j - 3) * (j + 2) ≤ 18 * (j - 3) := by
        calc (j - 3) * (j + 2) = 3 * (n - 3) := hEq_nat.symm
          _ = 3 * (s3 * M3) := by rw [hsplit3]
          _ = (3 * s3) * M3 := by ring
          _ ≤ (3 * 6) * (j - 3) := Nat.mul_le_mul (by omega) hM3_le
          _ = 18 * (j - 3) := by ring
      nlinarith
    · -- Generic case: k ≠ s1 and k ≠ 3 * s1
      have hM3'_le : M3' ≤ k := Nat.le_of_dvd (by omega) hM3'_dvd_k
      have hd2_le : d2 ≤ 5 * k := by
        have hne : ((k : ℤ) - (s1 : ℤ)).natAbs ≠ 0 := by omega
        have hdvd_nat : d2 ∣ ((k : ℤ) - (s1 : ℤ)).natAbs := Int.ofNat_dvd_left.mp hd2_dvd
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_nat
        omega
      have hd3_le : d3 ≤ 17 * k := by
        have hne : ((k : ℤ) - 3 * (s1 : ℤ)).natAbs ≠ 0 := by omega
        have hdvd_nat : d3 ∣ ((k : ℤ) - 3 * (s1 : ℤ)).natAbs := Int.ofNat_dvd_left.mp hd3_dvd
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_nat
        omega
      have hM3_le : M3 ≤ 85 * k ^ 3 := by
        calc M3 = M3' * d2 * d3 := hM3_fac
          _ ≤ k * (5 * k) * (17 * k) := Nat.mul_le_mul (Nat.mul_le_mul hM3'_le hd2_le) hd3_le
          _ = 85 * k ^ 3 := by ring
      have hs13_cube : s1 ^ 3 * s3 ≤ 216 := by
        calc s1 ^ 3 * s3 = s1 ^ 2 * (s1 * s3) := by ring
          _ ≤ 6 ^ 2 * 6 := Nat.mul_le_mul (Nat.pow_le_pow_left hs1_le 2) hs13_le
          _ = 216 := by norm_num
      have hprod_le : (n - 3) * (n - 1) ^ 3 ≤ 18360 * j ^ 6 := by
        have hjj1 : j * (j - 1) ≤ j ^ 2 := by
          calc j * (j - 1) ≤ j * j := Nat.mul_le_mul_left j (Nat.sub_le j 1)
            _ = j ^ 2 := (sq j).symm
        calc (n - 3) * (n - 1) ^ 3
            = (s3 * M3) * (s1 * M1) ^ 3 := by rw [hsplit3, hsplit1]
          _ = (s1 ^ 3 * s3) * M3 * M1 ^ 3 := by ring
          _ ≤ 216 * (85 * k ^ 3) * M1 ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hs13_cube hM3_le)
          _ = 18360 * (k * M1) ^ 3 := by ring
          _ = 18360 * (j * (j - 1)) ^ 3 := by rw [hk_mul]
          _ ≤ 18360 * (j ^ 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hjj1 3)
          _ = 18360 * j ^ 6 := by ring
      have hn3 : 37 * n ≤ 40 * (n - 3) := by omega
      have hn1 : 39 * n ≤ 40 * (n - 1) := by omega
      have h4_le : 37 * 39 ^ 3 * n ^ 4 ≤ 40 ^ 4 * 18360 * j ^ 6 := by
        calc 37 * 39 ^ 3 * n ^ 4
            = (37 * n) * (39 * n) ^ 3 := by ring
          _ ≤ (40 * (n - 3)) * (40 * (n - 1)) ^ 3 :=
              Nat.mul_le_mul hn3 (Nat.pow_le_pow_left hn1 3)
          _ = 40 ^ 4 * ((n - 3) * (n - 1) ^ 3) := by ring
          _ ≤ 40 ^ 4 * (18360 * j ^ 6) := Nat.mul_le_mul_left _ hprod_le
          _ = 40 ^ 4 * 18360 * j ^ 6 := by ring
      have h12_lt : (37 * 39 ^ 3) ^ 3 * n ^ 12 < (37 * 39 ^ 3) ^ 3 * (10 ^ 6 * j ^ 11) ^ 2 := by
        have hconst : (40 ^ 4 * 18360 : ℕ) ^ 3 < (37 * 39 ^ 3) ^ 3 * 10 ^ 12 * 20 ^ 4 := by norm_num
        have hj4 : 20 ^ 4 ≤ j ^ 4 := Nat.pow_le_pow_left hj20 4
        have hj18_pos : 0 < j ^ 18 := by positivity
        calc (37 * 39 ^ 3) ^ 3 * n ^ 12
            = (37 * 39 ^ 3 * n ^ 4) ^ 3 := by ring
          _ ≤ (40 ^ 4 * 18360 * j ^ 6) ^ 3 := Nat.pow_le_pow_left h4_le 3
          _ = (40 ^ 4 * 18360) ^ 3 * j ^ 18 := by ring
          _ < ((37 * 39 ^ 3) ^ 3 * 10 ^ 12 * 20 ^ 4) * j ^ 18 :=
              Nat.mul_lt_mul_of_pos_right hconst hj18_pos
          _ ≤ ((37 * 39 ^ 3) ^ 3 * 10 ^ 12 * j ^ 4) * j ^ 18 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj4)
          _ = (37 * 39 ^ 3) ^ 3 * (10 ^ 6 * j ^ 11) ^ 2 := by ring
      have hn12 : (n ^ 6) ^ 2 < (10 ^ 6 * j ^ 11) ^ 2 := by
        have := Nat.lt_of_mul_lt_mul_left h12_lt
        simpa only [← pow_mul] using this
      exact (Nat.pow_lt_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hn12

/-! ### Subcase `i = 4, S = {2, 3}` -/

private lemma L4_i4_fall_thresh {j : ℕ} (hj : 20 ≤ j) :
    (4 - 1).factorial * j ^ (4 - 2) < ∏ r ∈ Finset.range (4 - 1), (j - r) := by
  have hexp : ∏ r ∈ Finset.range 3, (j - r) = j * (j - 1) * (j - 2) := by
    simp [Finset.prod_range_succ]
  have hfact3 : (4 - 1).factorial = 6 := by decide
  rw [hfact3, show 4 - 2 = 2 by decide, show 4 - 1 = 3 by decide, hexp]
  set t := j - 20
  have hj_eq : j = t + 20 := by omega
  have hj1 : j - 1 = t + 19 := by omega
  have hj2 : j - 2 = t + 18 := by omega
  rw [hj1, hj2, hj_eq]
  have hid : (t + 20) * (t + 19) * (t + 18) =
      6 * (t + 20) ^ 2 + (t ^ 3 + 51 * t ^ 2 + 842 * t + 4440) := by ring
  rw [hid]
  omega

private lemma L4_i4_prod_thresh {j : ℕ} (hj : 20 ≤ j) :
    ∏ a ∈ Finset.range 4, (j - (4 - 1) + a) < 2 * (j - (4 - 1)) ^ 4 := by
  set x := j - 3
  have hx : 17 ≤ x := by omega
  have hexp : ∏ a ∈ Finset.range 4, (x + a) = x * (x + 1) * (x + 2) * (x + 3) := by
    simp [Finset.prod_range_succ]
  change ∏ a ∈ Finset.range 4, (x + a) < 2 * x ^ 4
  rw [hexp]
  set t := x - 17
  have hx_eq : x = t + 17 := by omega
  rw [hx_eq]
  have hid : 2 * (t + 17) ^ 4 =
      (t + 17) * (t + 17 + 1) * (t + 17 + 2) * (t + 17 + 3) +
      (t ^ 4 + 62 * t ^ 3 + 1417 * t ^ 2 + 14070 * t + 50762) := by ring
  rw [hid]
  omega

private lemma L4_parabola_impossible {n j : ℕ} (h : IsCounterexample n 4 j) (hj20 : 20 ≤ j)
    (hpar : 2 * (n - 3) = j * (j - 3)) : False := by
  have hjn : j ≤ n / 2 := h.2.2.1
  have hn40 : 40 ≤ n := by omega
  have h2n2 : 2 * (n - 2) = (j - 1) * (j - 2) := by
    zify [show 3 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ j by omega, show 2 ≤ j by omega,
          show 1 ≤ j by omega] at hpar ⊢
    nlinarith
  have hdesc_eq : 4 * n.descFactorial 4 = n * (n - 1) * j.descFactorial 4 := by
    rw [descFactorial_eq_prod_range, descFactorial_eq_prod_range]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero]
    calc 4 * (n * (n - 1) * (n - 2) * (n - 3))
        = n * (n - 1) * ((2 * (n - 2)) * (2 * (n - 3))) := by ring
      _ = n * (n - 1) * (((j - 1) * (j - 2)) * (j * (j - 3))) := by rw [h2n2, hpar]
      _ = n * (n - 1) * (j * (j - 1) * (j - 2) * (j - 3)) := by ring
  have hchoose_eq : 4 * Nat.choose n 4 = n * (n - 1) * Nat.choose j 4 := by
    have hfact4 : Nat.factorial 4 = 24 := by decide
    have h24 : 24 * (4 * Nat.choose n 4) = 24 * (n * (n - 1) * Nat.choose j 4) := by
      calc 24 * (4 * Nat.choose n 4)
          = 4 * (Nat.factorial 4 * Nat.choose n 4) := by rw [hfact4]; ring
        _ = 4 * n.descFactorial 4 := by rw [← Nat.descFactorial_eq_factorial_mul_choose]
        _ = n * (n - 1) * j.descFactorial 4 := hdesc_eq
        _ = n * (n - 1) * (Nat.factorial 4 * Nat.choose j 4) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ = 24 * (n * (n - 1) * Nat.choose j 4) := by rw [hfact4]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24) h24
  apply smooth_3_consec_lt_40 hn40
  intro p hp hp_dvd
  by_contra hge5
  push Not at hge5
  have hci_ne : Nat.choose n 4 ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hcj_ne : Nat.choose n j ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hji_ne : Nat.choose j 4 ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hnn1_ne : n * (n - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hp4_ndvd : ¬ p ∣ 4 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hval_gt : (Nat.choose j 4).factorization p < (Nat.choose n 4).factorization p := by
    have hEq := congrArg (fun m => m.factorization p) hchoose_eq
    rw [Nat.factorization_mul (by decide) hci_ne, Nat.factorization_mul hnn1_ne hji_ne,
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hp4_ndvd, zero_add] at hEq
    have hpos : 0 < (n * (n - 1)).factorization p := (hp.dvd_iff_one_le_factorization hnn1_ne).mp hp_dvd
    omega
  have hcmul : Nat.choose n j * Nat.choose j 4 = Nat.choose n 4 * Nat.choose (n - 4) (j - 4) :=
    Nat.choose_mul (by omega)
  have hrem_ne : Nat.choose (n - 4) (j - 4) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hval_mul := congrArg (fun m => m.factorization p) hcmul
  rw [Nat.factorization_mul hcj_ne hji_ne, Nat.factorization_mul hci_ne hrem_ne,
      Finsupp.add_apply, Finsupp.add_apply] at hval_mul
  have hpos_cj : 0 < (Nat.choose n j).factorization p := by omega
  have hpos_ci : 0 < (Nat.choose n 4).factorization p := by omega
  have hdvd_cj : p ∣ Nat.choose n j := (hp.dvd_iff_one_le_factorization hcj_ne).mpr hpos_cj
  have hdvd_ci : p ∣ Nat.choose n 4 := (hp.dvd_iff_one_le_factorization hci_ne).mpr hpos_ci
  exact h.2.2.2 p hp (by omega) (Nat.dvd_gcd hdvd_ci hdvd_cj)

private lemma L4_S23_quad_identity {m s2 s3 U u x n : ℤ}
    (hx : x ≠ 0) (hs3 : s3 ≠ 0)
    (hquad : U * u * (n - 3) = m * s3 * x ^ 2 + 6 * s2 * s3 * u * x)
    (heqE : U * ((n - 3) * (n - 2)) = s2 * s3 * (x * (x + 1) * (x + 2) * (x + 3))) :
    (m ^ 2 * s3 - s2 * U * u ^ 2) * x ^ 2 +
      6 * s2 * u * (2 * m * s3 - U * u) * x +
      (36 * s2 ^ 2 * s3 * u ^ 2 + m * U * u - 11 * s2 * U * u ^ 2) = 0 := by
  have hprod : (U * u * (n - 3)) * (U * u * (n - 3) + U * u) =
      U * u ^ 2 * (U * ((n - 3) * (n - 2))) := by ring
  rw [hquad, heqE] at hprod
  have hzero : s3 * x ^ 2 *
      ((m ^ 2 * s3 - s2 * U * u ^ 2) * x ^ 2 +
       6 * s2 * u * (2 * m * s3 - U * u) * x +
       (36 * s2 ^ 2 * s3 * u ^ 2 + m * U * u - 11 * s2 * U * u ^ 2)) = 0 := by
    calc s3 * x ^ 2 *
          ((m ^ 2 * s3 - s2 * U * u ^ 2) * x ^ 2 +
           6 * s2 * u * (2 * m * s3 - U * u) * x +
           (36 * s2 ^ 2 * s3 * u ^ 2 + m * U * u - 11 * s2 * U * u ^ 2))
        = (m * s3 * x ^ 2 + 6 * s2 * s3 * u * x) * (m * s3 * x ^ 2 + 6 * s2 * s3 * u * x + U * u) -
          U * u ^ 2 * (s2 * s3 * (x * (x + 1) * (x + 2) * (x + 3))) := by ring
      _ = 0 := sub_eq_zero.mpr hprod
  have hne : s3 * x ^ 2 ≠ 0 := mul_ne_zero hs3 (pow_ne_zero 2 hx)
  exact (mul_eq_zero.mp hzero).resolve_left hne

private lemma L4_S23_delta_zero_factor {m s2 s3 U u x : ℤ}
    (hDelta : m ^ 2 * s3 = s2 * U * u ^ 2)
    (hQ : (m ^ 2 * s3 - s2 * U * u ^ 2) * x ^ 2 +
      6 * s2 * u * (2 * m * s3 - U * u) * x +
      (36 * s2 ^ 2 * s3 * u ^ 2 + m * U * u - 11 * s2 * U * u ^ 2) = 0) :
    m * (2 * (m * s3) - U * u) *
      (6 * (m * s3) * (U * u) * x + 18 * (m * s3) ^ 2 + 9 * (m * s3) * (U * u) - (U * u) ^ 2) = 0 := by
  have hQ0 : 6 * s2 * u * (2 * m * s3 - U * u) * x +
      (36 * s2 ^ 2 * s3 * u ^ 2 + m * U * u - 11 * s2 * U * u ^ 2) = 0 := by
    rw [hDelta, sub_self, zero_mul, zero_add] at hQ
    exact hQ
  calc m * (2 * (m * s3) - U * u) *
        (6 * (m * s3) * (U * u) * x + 18 * (m * s3) ^ 2 + 9 * (m * s3) * (U * u) - (U * u) ^ 2)
      = 6 * (m ^ 2 * s3) * (U * u) * (2 * m * s3 - U * u) * x +
        36 * (m ^ 2 * s3) ^ 2 * s3 + m * (U * u) ^ 3 - 11 * (m ^ 2 * s3) * (U * u) ^ 2 := by ring
    _ = 6 * (s2 * U * u ^ 2) * (U * u) * (2 * m * s3 - U * u) * x +
        36 * (s2 * U * u ^ 2) ^ 2 * s3 + m * (U * u) ^ 3 - 11 * (s2 * U * u ^ 2) * (U * u) ^ 2 := by
        rw [hDelta]
    _ = U ^ 2 * u ^ 2 *
        (6 * s2 * u * (2 * m * s3 - U * u) * x +
         (36 * s2 ^ 2 * s3 * u ^ 2 + m * U * u - 11 * s2 * U * u ^ 2)) := by ring
    _ = 0 := by rw [hQ0, mul_zero]

private lemma L4_S23_delta_ne_bound {m s2 s3 U u x : ℕ}
    (hs2_pos : 1 ≤ s2) (hs3_pos : 1 ≤ s3) (hs23 : s2 * s3 ≤ 6)
    (hU_pos : 1 ≤ U) (hu_pos : 1 ≤ u) (hu_le_U : u ≤ U) (hx17 : 17 ≤ x)
    (hU_lt : U < x ^ 2)
    (hbound_m : (m * s3) ^ 2 < 2 * (s3 * s2) * U * u ^ 2)
    (hDelta : (m : ℤ) ^ 2 * (s3 : ℤ) - (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2 ≠ 0)
    (hQ : ((m : ℤ) ^ 2 * (s3 : ℤ) - (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2) * (x : ℤ) ^ 2 +
      6 * (s2 : ℤ) * (u : ℤ) * (2 * (m : ℤ) * (s3 : ℤ) - (U : ℤ) * (u : ℤ)) * (x : ℤ) +
      (36 * (s2 : ℤ) ^ 2 * (s3 : ℤ) * (u : ℤ) ^ 2 + (m : ℤ) * (U : ℤ) * (u : ℤ) -
        11 * (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2) = 0) :
    x < 306 * U ^ 3 := by
  have hs2_le : s2 ≤ 6 := le_trans (Nat.le_mul_of_pos_right s2 hs3_pos) hs23
  -- 2 * m * s3 < 7 * U * u
  have h2ms3 : 2 * m * s3 < 7 * U * u := by
    have hsq : (2 * m * s3) ^ 2 < (7 * U * u) ^ 2 := by
      have hU1 : U ≤ U ^ 2 := by calc U = U * 1 := (mul_one U).symm
                                    _ ≤ U * U := Nat.mul_le_mul_left U hU_pos
                                    _ = U ^ 2 := (sq U).symm
      have hs32 : s3 * s2 ≤ 6 := by rw [mul_comm]; exact hs23
      have hu2_pos : 0 < u ^ 2 := Nat.pow_pos hu_pos
      calc (2 * m * s3) ^ 2 = 4 * (m * s3) ^ 2 := by ring
        _ < 4 * (2 * (s3 * s2) * U * u ^ 2) := Nat.mul_lt_mul_of_pos_left hbound_m (by decide)
        _ = (8 * (s3 * s2)) * (U * u ^ 2) := by ring
        _ ≤ (8 * 6) * (U * u ^ 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hs32)
        _ = 48 * (U * u ^ 2) := by ring
        _ < 49 * (U * u ^ 2) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos hU_pos hu2_pos)
        _ ≤ 49 * (U ^ 2 * u ^ 2) := Nat.mul_le_mul_left 49 (Nat.mul_le_mul_right _ hU1)
        _ = (7 * U * u) ^ 2 := by ring
    exact (Nat.pow_lt_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hsq
  -- m * U * u < 2 * s2 * U * u ^ 2 * x
  have hmUu : m * U * u < 2 * s2 * U * u ^ 2 * x := by
    have hm2s3 : m ^ 2 * s3 < 2 * s2 * U * u ^ 2 := by
      have h1 : s3 * (m ^ 2 * s3) < s3 * (2 * s2 * U * u ^ 2) := by
        calc s3 * (m ^ 2 * s3) = (m * s3) ^ 2 := by ring
          _ < 2 * (s3 * s2) * U * u ^ 2 := hbound_m
          _ = s3 * (2 * s2 * U * u ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have hm2 : m ^ 2 < 2 * s2 * U * u ^ 2 :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right (m ^ 2) hs3_pos) hm2s3
    have hsq : (m * U * u) ^ 2 < (2 * s2 * U * u ^ 2 * x) ^ 2 := by
      have hU2u2 : 0 < U ^ 2 * u ^ 2 := Nat.mul_pos (Nat.pow_pos hU_pos) (Nat.pow_pos hu_pos)
      have hU3_lt : U ^ 3 < U ^ 2 * x ^ 2 := by
        calc U ^ 3 = U ^ 2 * U := by ring
          _ < U ^ 2 * x ^ 2 := Nat.mul_lt_mul_of_pos_left hU_lt (Nat.pow_pos hU_pos)
      have h2s2_le : 2 * s2 ≤ (2 * s2) ^ 2 := by
        calc 2 * s2 = (2 * s2) * 1 := (mul_one _).symm
          _ ≤ (2 * s2) * (2 * s2) := Nat.mul_le_mul_left _ (by omega)
          _ = (2 * s2) ^ 2 := (sq _).symm
      calc (m * U * u) ^ 2 = m ^ 2 * (U ^ 2 * u ^ 2) := by ring
        _ < (2 * s2 * U * u ^ 2) * (U ^ 2 * u ^ 2) := Nat.mul_lt_mul_of_pos_right hm2 hU2u2
        _ = (2 * s2 * u ^ 4) * U ^ 3 := by ring
        _ < (2 * s2 * u ^ 4) * (U ^ 2 * x ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hU3_lt (Nat.mul_pos (by omega) (Nat.pow_pos hu_pos))
        _ = (2 * s2) * (U ^ 2 * u ^ 4 * x ^ 2) := by ring
        _ ≤ (2 * s2) ^ 2 * (U ^ 2 * u ^ 4 * x ^ 2) := Nat.mul_le_mul_right _ h2s2_le
        _ = (2 * s2 * U * u ^ 2 * x) ^ 2 := by ring
    exact (Nat.pow_lt_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hsq
  -- Combine all three terms in ℤ
  set Δ : ℤ := (m : ℤ) ^ 2 * (s3 : ℤ) - (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2
  set B : ℤ := (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2 * (x : ℤ)
  have hT1 : |6 * (s2 : ℤ) * (u : ℤ) * (2 * (m : ℤ) * (s3 : ℤ) - (U : ℤ) * (u : ℤ)) * (x : ℤ)| ≤ 36 * B := by
    rw [abs_le]
    have h2mZ : 2 * (m : ℤ) * (s3 : ℤ) < 7 * (U : ℤ) * (u : ℤ) := by exact_mod_cast h2ms3
    have hc_nn : 0 ≤ 6 * (s2 : ℤ) * (u : ℤ) * (x : ℤ) := by positivity
    have hlo : -(6 * ((U : ℤ) * (u : ℤ))) ≤ 2 * (m : ℤ) * (s3 : ℤ) - (U : ℤ) * (u : ℤ) := by
      have hUu_nn : 0 ≤ (U : ℤ) * (u : ℤ) := by positivity
      have hm_nn : 0 ≤ 2 * (m : ℤ) * (s3 : ℤ) := by positivity
      linarith
    have hhi : 2 * (m : ℤ) * (s3 : ℤ) - (U : ℤ) * (u : ℤ) ≤ 6 * ((U : ℤ) * (u : ℤ)) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hlo hc_nn
    have h2 := mul_le_mul_of_nonneg_left hhi hc_nn
    constructor <;> (unfold B; linarith)
  have hT2 : |36 * (s2 : ℤ) ^ 2 * (s3 : ℤ) * (u : ℤ) ^ 2 - 11 * (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2| ≤ 13 * B := by
    rw [abs_le]
    have hs23Z : (s2 : ℤ) * (s3 : ℤ) ≤ 6 := by exact_mod_cast hs23
    have hUZ : (1 : ℤ) ≤ (U : ℤ) := by exact_mod_cast hU_pos
    have hxZ : (17 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx17
    have hsu_nn : 0 ≤ (s2 : ℤ) * (u : ℤ) ^ 2 := by positivity
    have h1 : 36 * (s2 : ℤ) ^ 2 * (s3 : ℤ) * (u : ℤ) ^ 2 ≤ 216 * (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2 := by
      have hA : 36 * ((s2 : ℤ) * (s3 : ℤ)) ≤ 216 * (U : ℤ) := by nlinarith
      calc 36 * (s2 : ℤ) ^ 2 * (s3 : ℤ) * (u : ℤ) ^ 2
          = (36 * ((s2 : ℤ) * (s3 : ℤ))) * ((s2 : ℤ) * (u : ℤ) ^ 2) := by ring
        _ ≤ (216 * (U : ℤ)) * ((s2 : ℤ) * (u : ℤ) ^ 2) := mul_le_mul_of_nonneg_right hA hsu_nn
        _ = 216 * (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2 := by ring
    have h2 : 216 * (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2 ≤ 13 * B := by
      unfold B
      have hU_nn : 0 ≤ (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2 := by positivity
      have h216 : (216 : ℤ) ≤ 13 * (x : ℤ) := by linarith
      calc 216 * (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2
          = (216 : ℤ) * ((s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2) := by ring
        _ ≤ (13 * (x : ℤ)) * ((s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2) :=
            mul_le_mul_of_nonneg_right h216 hU_nn
        _ = 13 * ((s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2 * (x : ℤ)) := by ring
    have h3 : 11 * (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2 ≤ 13 * B := by
      have hU_nn : 0 ≤ (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2 := by positivity
      linarith
    have h0_1 : 0 ≤ 36 * (s2 : ℤ) ^ 2 * (s3 : ℤ) * (u : ℤ) ^ 2 := by positivity
    have h0_2 : 0 ≤ 11 * (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2 := by positivity
    constructor <;> linarith
  have hT3 : |(m : ℤ) * (U : ℤ) * (u : ℤ)| < 2 * B := by
    rw [abs_of_nonneg (by positivity)]
    have hmUu' : m * U * u < 2 * (s2 * U * u ^ 2 * x) := by linarith [hmUu]
    unfold B
    exact_mod_cast hmUu'
  have hΔx2 : |Δ * (x : ℤ) ^ 2| < 51 * B := by
    set t1 : ℤ := 6 * (s2 : ℤ) * (u : ℤ) * (2 * (m : ℤ) * (s3 : ℤ) - (U : ℤ) * (u : ℤ)) * (x : ℤ)
    set t2 : ℤ := 36 * (s2 : ℤ) ^ 2 * (s3 : ℤ) * (u : ℤ) ^ 2 - 11 * (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2
    set t3 : ℤ := (m : ℤ) * (U : ℤ) * (u : ℤ)
    have hEq : Δ * (x : ℤ) ^ 2 = -(t1 + t2 + t3) := by
      unfold Δ t1 t2 t3; linarith
    rw [hEq, abs_neg]
    have htri1 : |t1 + t2 + t3| ≤ |t1 + t2| + |t3| := abs_add_le (t1 + t2) t3
    have htri2 : |t1 + t2| ≤ |t1| + |t2| := abs_add_le t1 t2
    linarith
  have h1_le_abs : (1 : ℤ) ≤ |Δ| := Int.one_le_abs hDelta
  have hx2_lt : (x : ℤ) ^ 2 < 51 * B := by
    have hlow : (x : ℤ) ^ 2 ≤ |Δ * (x : ℤ) ^ 2| := by
      have hx2_nn : (0 : ℤ) ≤ (x : ℤ) ^ 2 := sq_nonneg (x : ℤ)
      rcases le_or_gt 0 Δ with hpos | hneg
      · have h1 : (1 : ℤ) ≤ Δ := by rw [abs_of_nonneg hpos] at h1_le_abs; exact h1_le_abs
        rw [abs_of_nonneg (mul_nonneg hpos hx2_nn)]
        nlinarith
      · have h1 : (1 : ℤ) ≤ -Δ := by rw [abs_of_neg hneg] at h1_le_abs; exact h1_le_abs
        rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) hx2_nn)]
        nlinarith
    linarith
  have hx_lt_nat : x < 51 * s2 * U * u ^ 2 := by
    have hxZ_pos : (0 : ℤ) < (x : ℤ) := by omega
    have hltZ : (x : ℤ) * (x : ℤ) < (51 * (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2) * (x : ℤ) := by
      unfold B at hx2_lt; linarith
    have hcancel : (x : ℤ) < 51 * (s2 : ℤ) * (U : ℤ) * (u : ℤ) ^ 2 :=
      lt_of_mul_lt_mul_right hltZ (le_of_lt hxZ_pos)
    exact_mod_cast hcancel
  calc x < 51 * s2 * U * u ^ 2 := hx_lt_nat
    _ ≤ 51 * 6 * U * U ^ 2 := by
        have hu2 : u ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left hu_le_U 2
        have : 51 * s2 ≤ 51 * 6 := by omega
        exact Nat.mul_le_mul (Nat.mul_le_mul_right U this) hu2
    _ = 306 * U ^ 3 := by ring

private lemma L4_S23_alpha_ne_half {A W x n : ℤ}
    (hA : 0 < A) (hW : 0 < W) (hx : 1 ≤ x)
    (heq : 6 * A * W * x + 18 * A ^ 2 + 9 * A * W - W ^ 2 = 0)
    (hW2n : W ^ 2 * (n - 3) = A * W * x ^ 2 + 6 * A ^ 2 * x) :
    n - 3 < x := by
  have h6Ax : 6 * A * x < W := by
    have h1 : 6 * A * W * x < W ^ 2 := by nlinarith
    nlinarith
  have h9A : 9 * A < W := by
    have h1 : 9 * A * W < W ^ 2 := by nlinarith
    nlinarith
  have h1 : 6 * A * W * x ^ 2 < W ^ 2 * x := by
    have : 0 < W * x := mul_pos hW (by linarith)
    nlinarith
  have h2 : 36 * A ^ 2 * x < W ^ 2 := by
    have h6A : 6 * A < W := by linarith
    have : 36 * A ^ 2 * x = (6 * A) * (6 * A * x) := by ring
    nlinarith
  have hlt : 6 * W ^ 2 * (n - 3) < 6 * W ^ 2 * x := by
    have hW2 : 0 < W ^ 2 := sq_pos_of_pos hW
    nlinarith
  have hW2 : 0 < W ^ 2 := sq_pos_of_pos hW
  nlinarith

private lemma L4_case_S23 {n j : ℕ} (h : IsCounterexample n 4 j) (hj20 : 20 ≤ j)
    (hs_dvd : (∏ t ∈ ({2, 3} : Finset ℕ), smoothPart 4 (n - t)) ∣ 6) :
    n ^ 6 < 10 ^ 6 * j ^ 11 := by
  have hjn : j ≤ n / 2 := h.2.2.1
  have hn40 : 40 ≤ n := by omega
  have hcomp4 : ¬ Nat.Prime 4 := by decide
  have hfact3 : (4 - 1).factorial = 6 := by decide
  have hS_sub : ({2, 3} : Finset ℕ) ⊆ Finset.range 4 := by decide
  have hS_card : ({2, 3} : Finset ℕ).card = 2 := by decide
  have h0 : (0 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have h3 : (4 - 1 : ℕ) ∈ ({2, 3} : Finset ℕ) := by decide
  obtain ⟨D⟩ := L3_build h hcomp4 (d := 2) (by decide) (by decide) hS_sub hS_card h0 h3
    (by rw [hfact3]; exact hs_dvd) (L4_i4_fall_thresh hj20) (L4_i4_prod_thresh hj20)
  have hS'_eq : D.S' = {2} := by rw [D.hS'_eq]; decide
  have hP_eq : D.P = 1 := by rw [D.hP_eq, hS'_eq]; simp
  have hQ_eq : D.Q = 6 := by
    have := D.hQ_mul_P; rw [hP_eq, mul_one, hfact3] at this; exact this
  set s2 := D.s_Sp
  set s3 := D.s_last
  have hs_S_eq : D.s_S = s3 * s2 := D.hs_S_mul
  have hs23_le : s2 * s3 ≤ 6 := by
    have hs_dvd6 : D.s_S ∣ 6 := by rw [← hfact3]; exact D.hs_S_dvd
    have : D.s_S ≤ 6 := Nat.le_of_dvd (by decide) hs_dvd6
    linarith
  have hx17 : 17 ≤ D.x := by rw [D.hx_eq]; omega
  have hx_lt_j : D.x < j := by rw [D.hx_eq]; omega
  have hquad_Uu : D.U * D.u * (n - 3) = D.m * s3 * D.x ^ 2 + 6 * s2 * s3 * D.u * D.x := by
    have hq := D.hquad
    rw [hQ_eq, hs_S_eq] at hq
    calc D.U * D.u * (n - 3) = D.V * D.u ^ 2 * (n - (4 - 1)) := by rw [D.hU_mul]; ring
      _ = D.m * s3 * D.x ^ 2 + 6 * (s3 * s2) * D.u * D.x := hq
      _ = D.m * s3 * D.x ^ 2 + 6 * s2 * s3 * D.u * D.x := by ring
  have heqE_23 : D.U * ((n - 3) * (n - 2)) =
      s2 * s3 * (D.x * (D.x + 1) * (D.x + 2) * (D.x + 3)) := by
    have hE := D.heq_E
    rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), hs_S_eq] at hE
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero] at hE
    linarith
  have hquadZ : (D.U : ℤ) * (D.u : ℤ) * ((n : ℤ) - 3) =
      (D.m : ℤ) * (s3 : ℤ) * (D.x : ℤ) ^ 2 + 6 * (s2 : ℤ) * (s3 : ℤ) * (D.u : ℤ) * (D.x : ℤ) := by
    have hn3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    rw [← hn3]; exact_mod_cast hquad_Uu
  have heqEZ : (D.U : ℤ) * (((n : ℤ) - 3) * ((n : ℤ) - 2)) =
      (s2 : ℤ) * (s3 : ℤ) * ((D.x : ℤ) * ((D.x : ℤ) + 1) * ((D.x : ℤ) + 2) * ((D.x : ℤ) + 3)) := by
    have hn3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [← hn3, ← hn2]; exact_mod_cast heqE_23
  have hQ := L4_S23_quad_identity (by omega : (D.x : ℤ) ≠ 0)
    (by have := D.hs_last_pos; omega : (s3 : ℤ) ≠ 0) hquadZ heqEZ
  set Δ : ℤ := (D.m : ℤ) ^ 2 * (s3 : ℤ) - (s2 : ℤ) * (D.U : ℤ) * (D.u : ℤ) ^ 2
  by_cases hΔ : Δ = 0
  · exfalso
    have hΔeq : (D.m : ℤ) ^ 2 * (s3 : ℤ) = (s2 : ℤ) * (D.U : ℤ) * (D.u : ℤ) ^ 2 := sub_eq_zero.mp hΔ
    have hfac := L4_S23_delta_zero_factor hΔeq hQ
    have hm_ne : (D.m : ℤ) ≠ 0 := by have := D.hm_pos; omega
    have hfac2 : (2 * ((D.m : ℤ) * (s3 : ℤ)) - (D.U : ℤ) * (D.u : ℤ)) *
        (6 * ((D.m : ℤ) * (s3 : ℤ)) * ((D.U : ℤ) * (D.u : ℤ)) * (D.x : ℤ) +
         18 * ((D.m : ℤ) * (s3 : ℤ)) ^ 2 + 9 * ((D.m : ℤ) * (s3 : ℤ)) * ((D.U : ℤ) * (D.u : ℤ)) -
         ((D.U : ℤ) * (D.u : ℤ)) ^ 2) = 0 := by
      have h1 : (D.m : ℤ) * ((2 * ((D.m : ℤ) * (s3 : ℤ)) - (D.U : ℤ) * (D.u : ℤ)) *
          (6 * ((D.m : ℤ) * (s3 : ℤ)) * ((D.U : ℤ) * (D.u : ℤ)) * (D.x : ℤ) +
           18 * ((D.m : ℤ) * (s3 : ℤ)) ^ 2 + 9 * ((D.m : ℤ) * (s3 : ℤ)) * ((D.U : ℤ) * (D.u : ℤ)) -
           ((D.U : ℤ) * (D.u : ℤ)) ^ 2)) = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left hm_ne
    rcases mul_eq_zero.mp hfac2 with hhalf | hother
    · -- α = 1/2 parabola -> Levi ben Gerson contradiction
      have h2ms3 : 2 * (D.m * s3) = D.U * D.u := by exact_mod_cast (sub_eq_zero.mp hhalf)
      have hΔnat : D.m ^ 2 * s3 = s2 * D.U * D.u ^ 2 := by exact_mod_cast hΔeq
      have hW_eq : D.U * D.u = 4 * s2 * s3 * D.u := by
        have hsq : (D.U * D.u) * (D.U * D.u) = (D.U * D.u) * (4 * s2 * s3 * D.u) := by
          calc (D.U * D.u) * (D.U * D.u)
              = (2 * (D.m * s3)) ^ 2 := by rw [← h2ms3]; ring
            _ = 4 * s3 * (D.m ^ 2 * s3) := by ring
            _ = 4 * s3 * (s2 * D.U * D.u ^ 2) := by rw [hΔnat]
            _ = (D.U * D.u) * (4 * s2 * s3 * D.u) := by ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos D.hU_pos D.hu_pos) hsq
      have hpar_x : 2 * (n - 3) = D.x * (D.x + 3) := by
        have h4W : (2 * (D.U * D.u)) * (2 * (n - 3)) = (2 * (D.U * D.u)) * (D.x * (D.x + 3)) := by
          calc (2 * (D.U * D.u)) * (2 * (n - 3))
              = 4 * (D.U * D.u * (n - 3)) := by ring
            _ = 4 * (D.m * s3 * D.x ^ 2 + 6 * s2 * s3 * D.u * D.x) := by rw [hquad_Uu]
            _ = 2 * (2 * (D.m * s3)) * D.x ^ 2 + 6 * (4 * s2 * s3 * D.u) * D.x := by ring
            _ = 2 * (D.U * D.u) * D.x ^ 2 + 6 * (D.U * D.u) * D.x := by rw [h2ms3, ← hW_eq]
            _ = (2 * (D.U * D.u)) * (D.x * (D.x + 3)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) (Nat.mul_pos D.hU_pos D.hu_pos)) h4W
      have hpar : 2 * (n - 3) = j * (j - 3) := by
        rw [hpar_x, D.hx_eq]
        have : j - 3 + 3 = j := by omega
        rw [this, mul_comm]
      exact L4_parabola_impossible h hj20 hpar
    · -- α ≠ 1/2 -> n - 3 < x, contradicting n ≥ 2j
      set A : ℤ := (D.m : ℤ) * (s3 : ℤ)
      set W : ℤ := (D.U : ℤ) * (D.u : ℤ)
      have hA_pos : 0 < A := mul_pos (by exact_mod_cast D.hm_pos) (by exact_mod_cast D.hs_last_pos)
      have hW_pos : 0 < W := mul_pos (by exact_mod_cast D.hU_pos) (by exact_mod_cast D.hu_pos)
      have hW2n : W ^ 2 * ((n : ℤ) - 3) = A * W * (D.x : ℤ) ^ 2 + 6 * A ^ 2 * (D.x : ℤ) := by
        calc W ^ 2 * ((n : ℤ) - 3)
            = W * (W * ((n : ℤ) - 3)) := by ring
          _ = W * (A * (D.x : ℤ) ^ 2 + 6 * (s2 : ℤ) * (s3 : ℤ) * (D.u : ℤ) * (D.x : ℤ)) := by
              rw [hquadZ]
          _ = A * W * (D.x : ℤ) ^ 2 + 6 * (s3 : ℤ) * ((s2 : ℤ) * (D.U : ℤ) * (D.u : ℤ) ^ 2) * (D.x : ℤ) := by
              unfold W; ring
          _ = A * W * (D.x : ℤ) ^ 2 + 6 * (s3 : ℤ) * ((D.m : ℤ) ^ 2 * (s3 : ℤ)) * (D.x : ℤ) := by
              rw [← hΔeq]
          _ = A * W * (D.x : ℤ) ^ 2 + 6 * A ^ 2 * (D.x : ℤ) := by unfold A; ring
      have hn3_lt : (n : ℤ) - 3 < (D.x : ℤ) :=
        L4_S23_alpha_ne_half hA_pos hW_pos (by omega) hother hW2n
      have hx_def : (D.x : ℤ) = (j : ℤ) - 3 := by rw [D.hx_eq]; omega
      omega
  · -- Δ ≠ 0
    have hU_bound : D.U * (n - 3) ^ 2 < 12 * D.x ^ 4 := by
      have hU := D.hbound_U
      have hs_dvd6 : D.s_S ∣ 6 := by rw [← hfact3]; exact D.hs_S_dvd
      have hs_le : D.s_S ≤ 6 := Nat.le_of_dvd (by decide) hs_dvd6
      calc D.U * (n - 3) ^ 2 < 2 * D.s_S * D.x ^ 4 := hU
        _ ≤ 2 * 6 * D.x ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hs_le)
        _ = 12 * D.x ^ 4 := by ring
    by_cases hU_big : D.x ^ 2 ≤ D.U
    · -- U ≥ x^2 -> n < 4j
      have hsq : (n - 3) ^ 2 < (4 * D.x) ^ 2 := by
        have h1 : D.x ^ 2 * (n - 3) ^ 2 < D.x ^ 2 * (4 * D.x) ^ 2 := by
          calc D.x ^ 2 * (n - 3) ^ 2
              ≤ D.U * (n - 3) ^ 2 := Nat.mul_le_mul_right _ hU_big
            _ < 12 * D.x ^ 4 := hU_bound
            _ < 16 * D.x ^ 4 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by omega))
            _ = D.x ^ 2 * (4 * D.x) ^ 2 := by ring
        exact Nat.lt_of_mul_lt_mul_left h1
      have hn3_lt : n - 3 < 4 * D.x := (Nat.pow_lt_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hsq
      have hn_lt : n < 4 * j := by omega
      calc n ^ 6 < (4 * j) ^ 6 := Nat.pow_lt_pow_left hn_lt (by decide)
        _ = 4 ^ 6 * j ^ 6 := by ring
        _ < 10 ^ 6 * (j ^ 5 * j ^ 6) := by
            have hj5 : 1 ≤ j ^ 5 := Nat.one_le_pow 5 j (by omega)
            have hj6 : 0 < j ^ 6 := Nat.pow_pos (by omega)
            calc 4 ^ 6 * j ^ 6 < 10 ^ 6 * j ^ 6 := Nat.mul_lt_mul_of_pos_right (by norm_num) hj6
              _ = 10 ^ 6 * (1 * j ^ 6) := by ring
              _ ≤ 10 ^ 6 * (j ^ 5 * j ^ 6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj5)
        _ = 10 ^ 6 * j ^ 11 := by ring
    · -- U < x^2 -> x < 306 * U^3 -> (n-3)^12 < 9^12 * x^22 -> n^6 < 10^6 * j^11
      push Not at hU_big
      have hu_le_U : D.u ≤ D.U := by rw [D.hU_mul]; exact Nat.le_mul_of_pos_left D.u D.hV_pos
      have hbm : (D.m * s3) ^ 2 < 2 * (s3 * s2) * D.U * D.u ^ 2 := by
        have hb := D.hbound_m
        rw [hs_S_eq] at hb
        simpa only [D.hU_mul, show (2 : ℕ) - 1 = 1 by decide, show 2 * 2 - 1 = 3 by decide,
          pow_one, mul_assoc] using (show (D.m * s3) ^ 2 < 2 * (s3 * s2) * (D.V * D.u) * D.u ^ 2 by
            calc (D.m * s3) ^ 2 < 2 * (s3 * s2) * D.V ^ 1 * D.u ^ 3 := hb
              _ = 2 * (s3 * s2) * (D.V * D.u) * D.u ^ 2 := by ring)
      have hx_lt_U3 : D.x < 306 * D.U ^ 3 :=
        L4_S23_delta_ne_bound D.hs_Sp_pos D.hs_last_pos hs23_le D.hU_pos D.hu_pos hu_le_U hx17
          hU_big hbm hΔ hQ
      have hn3_6 : (n - 3) ^ 6 < 306 * 12 ^ 3 * D.x ^ 11 := by
        have hcube : D.U ^ 3 * (n - 3) ^ 6 < 12 ^ 3 * D.x ^ 12 := by
          have := Nat.pow_lt_pow_left hU_bound (by decide : (3 : ℕ) ≠ 0)
          simpa only [mul_pow, ← pow_mul] using this
        have hmul : D.x * (n - 3) ^ 6 < D.x * (306 * 12 ^ 3 * D.x ^ 11) := by
          have hn3_6_pos : 0 < (n - 3) ^ 6 := Nat.pow_pos (by omega)
          calc D.x * (n - 3) ^ 6
              < (306 * D.U ^ 3) * (n - 3) ^ 6 := Nat.mul_lt_mul_of_pos_right hx_lt_U3 hn3_6_pos
            _ = 306 * (D.U ^ 3 * (n - 3) ^ 6) := by ring
            _ < 306 * (12 ^ 3 * D.x ^ 12) := Nat.mul_lt_mul_of_pos_left hcube (by decide)
            _ = D.x * (306 * 12 ^ 3 * D.x ^ 11) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hn3_12 : (n - 3) ^ 12 < 9 ^ 12 * D.x ^ 22 := by
        have hsq : (n - 3) ^ 12 < (306 * 12 ^ 3) ^ 2 * D.x ^ 22 := by
          have := Nat.pow_lt_pow_left hn3_6 (by decide : (2 : ℕ) ≠ 0)
          calc (n - 3) ^ 12 = ((n - 3) ^ 6) ^ 2 := by ring
            _ < (306 * 12 ^ 3 * D.x ^ 11) ^ 2 := this
            _ = (306 * 12 ^ 3) ^ 2 * D.x ^ 22 := by ring
        have hconst : (306 * 12 ^ 3 : ℕ) ^ 2 < 9 ^ 12 := by norm_num
        have hx22_pos : 0 < D.x ^ 22 := by positivity
        exact lt_trans hsq (Nat.mul_lt_mul_of_pos_right hconst hx22_pos)
      have hn3_ratio : 37 * n ≤ 40 * (n - 3) := by omega
      have hn12 : 37 ^ 12 * n ^ 12 < 37 ^ 12 * (10 ^ 6 * j ^ 11) ^ 2 := by
        have hx22_le : D.x ^ 22 ≤ j ^ 22 := Nat.pow_le_pow_left (le_of_lt hx_lt_j) 22
        have hj22_pos : 0 < j ^ 22 := by positivity
        calc 37 ^ 12 * n ^ 12
            = (37 * n) ^ 12 := by ring
          _ ≤ (40 * (n - 3)) ^ 12 := Nat.pow_le_pow_left hn3_ratio 12
          _ = 40 ^ 12 * (n - 3) ^ 12 := by ring
          _ < 40 ^ 12 * (9 ^ 12 * D.x ^ 22) := Nat.mul_lt_mul_of_pos_left hn3_12 (by positivity)
          _ ≤ 360 ^ 12 * j ^ 22 := by
              have hEq : 40 ^ 12 * (9 ^ 12 * D.x ^ 22) = 360 ^ 12 * D.x ^ 22 := by ring
              rw [hEq]
              exact Nat.mul_le_mul_left _ hx22_le
          _ < 370 ^ 12 * j ^ 22 :=
              Nat.mul_lt_mul_of_pos_right (by norm_num) hj22_pos
          _ = 37 ^ 12 * (10 ^ 6 * j ^ 11) ^ 2 := by ring
      have hn12' : (n ^ 6) ^ 2 < (10 ^ 6 * j ^ 11) ^ 2 := by
        have := Nat.lt_of_mul_lt_mul_left hn12
        simpa only [← pow_mul] using this
      exact (Nat.pow_lt_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hn12'

/-! ### Main Lemma L4 (`i = 4`: `n ^ 6 < 10 ^ 6 * j ^ 11`) -/

/-- **Lemma L4:** Any counterexample at `i = 4` satisfies `n ^ 6 < 10 ^ 6 * j ^ 11`. -/
public theorem L4_case_i4 {n j : ℕ} (h : IsCounterexample n 4 j) : n ^ 6 < 10 ^ 6 * j ^ 11 := by
  have hij : 4 < j := h.2.1
  have hjn : j ≤ n / 2 := h.2.2.1
  have hn_lt_j2 : n < j ^ 2 := counterexample_lt_sq h
  by_cases hj20 : j < 20
  · calc n ^ 6 < (j ^ 2) ^ 6 := Nat.pow_lt_pow_left hn_lt_j2 (by decide)
      _ = j * j ^ 11 := by ring
      _ < 10 ^ 6 * j ^ 11 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  · push Not at hj20
    have hn40 : 40 ≤ n := by omega
    have hcomp4 : ¬ Nat.Prime 4 := by decide
    have hfact3 : (4 - 1).factorial = 6 := by decide
    obtain ⟨S, hS_sub, hS_card, hs_dvd⟩ := L2_smooth_allocation (n := n) (i := 4)
      (by decide) (by decide) (by omega)
    by_cases h0 : 0 ∈ S
    · have hlin : n ≤ 6 * j := by
        have := L2_bound_zero_mem h hcomp4 hS_sub h0 hs_dvd
        rwa [hfact3] at this
      have hj5 : 20 ^ 5 ≤ j ^ 5 := Nat.pow_le_pow_left hj20 5
      have hj6_pos : 0 < j ^ 6 := by positivity
      calc n ^ 6 ≤ (6 * j) ^ 6 := Nat.pow_le_pow_left hlin 6
        _ = 6 ^ 6 * j ^ 6 := by ring
        _ < (10 ^ 6 * 20 ^ 5) * j ^ 6 := Nat.mul_lt_mul_of_pos_right (by norm_num) hj6_pos
        _ ≤ (10 ^ 6 * j ^ 5) * j ^ 6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj5)
        _ = 10 ^ 6 * j ^ 11 := by ring
    · by_cases h3 : 3 ∈ S
      · -- S ⊆ {1, 2, 3}, S.card = 2, 3 ∈ S => S = {1, 3} or S = {2, 3}
        have hS'_card : (S.erase 3).card = 1 := by
          rw [Finset.card_erase_of_mem h3, hS_card]
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hS'_card
        have ha_mem : a ∈ S := Finset.mem_of_mem_erase (ha_eq.symm ▸ Finset.mem_singleton_self a)
        have ha_ne3 : a ≠ 3 := (Finset.mem_erase.mp (ha_eq.symm ▸ Finset.mem_singleton_self a)).1
        have ha_ne0 : a ≠ 0 := fun hEq => h0 (hEq ▸ ha_mem)
        have ha_lt4 : a < 4 := Finset.mem_range.mp (hS_sub ha_mem)
        have hS_pair : S = {a, 3} := by
          rw [← Finset.insert_erase h3, ha_eq]
          ext t; simp [or_comm]
        have ha_cases : a = 1 ∨ a = 2 := by omega
        rw [hfact3] at hs_dvd
        rcases ha_cases with rfl | rfl
        · rw [hS_pair, Finset.prod_pair (by decide : (1 : ℕ) ≠ 3)] at hs_dvd
          exact L4_case_S13 h hj20 hs_dvd
        · rw [hS_pair] at hs_dvd
          exact L4_case_S23 h hj20 hs_dvd
      · -- 3 ∉ S: (n - 3)^2 < 6 * j^3
        have hsq : (n - 3) ^ 2 < 6 * j ^ 3 := by
          have := L2_bound_last_not_mem h hcomp4 (d := 2) (by decide) hS_sub hS_card h3 hs_dvd
          rwa [hfact3] at this
        have hn3 : 37 * n ≤ 40 * (n - 3) := by omega
        have h6_lt : 37 ^ 6 * n ^ 6 < 37 ^ 6 * (10 ^ 6 * j ^ 11) := by
          have hj2 : 20 ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left hj20 2
          have hj9_pos : 0 < j ^ 9 := by positivity
          calc 37 ^ 6 * n ^ 6
              = ((37 * n) ^ 2) ^ 3 := by ring
            _ ≤ ((40 * (n - 3)) ^ 2) ^ 3 :=
                Nat.pow_le_pow_left (Nat.pow_le_pow_left hn3 2) 3
            _ = 40 ^ 6 * ((n - 3) ^ 2) ^ 3 := by ring
            _ < 40 ^ 6 * (6 * j ^ 3) ^ 3 :=
                Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hsq (by decide)) (by positivity)
            _ = (40 ^ 6 * 6 ^ 3) * j ^ 9 := by ring
            _ < (37 ^ 6 * 10 ^ 6 * 20 ^ 2) * j ^ 9 :=
                Nat.mul_lt_mul_of_pos_right (by norm_num) hj9_pos
            _ ≤ (37 ^ 6 * 10 ^ 6 * j ^ 2) * j ^ 9 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj2)
            _ = 37 ^ 6 * (10 ^ 6 * j ^ 11) := by ring
        exact Nat.lt_of_mul_lt_mul_left h6_lt

/-! ## Section: L5_CaseI68.lean -/

private lemma pow_pred_mul_self {a k : ℕ} (hk : 1 ≤ k) : a ^ (k - 1) * a = a ^ k := by
  rw [← pow_succ, Nat.sub_add_cancel hk]

private lemma self_mul_pow_pred {a k : ℕ} (hk : 1 ≤ k) : a * a ^ (k - 1) = a ^ k := by
  rw [mul_comm, pow_pred_mul_self hk]

private lemma natAbs_sub_le_add (a b : ℕ) : ((a : ℤ) - (b : ℤ)).natAbs ≤ a + b := by omega

private lemma natAbs_sub_add_le (a b c : ℕ) :
    ((a : ℤ) - (b : ℤ) + (c : ℤ)).natAbs ≤ a + b + c := by omega

private lemma le_of_succ_mul_le_mul_add {A x C : ℕ}
    (h : (A + 1) * x ≤ A * (x + C)) : x ≤ C * A := by
  nlinarith

/-! ### Pure-`ℕ` Power-Sum and Bernoulli Upper-Bound Lemmas -/

/-- Pure-`ℕ` Minkowski/Hölder power-sum inequality:
if `a^d ≤ M^d * W` and `b^d ≤ B^d * W` (`d ≠ 0`), then `(a + b)^d ≤ (M + B)^d * W`. -/
lemma add_pow_le_of_pow_le {a b M B W d : ℕ} (hd : d ≠ 0)
    (ha : a ^ d ≤ M ^ d * W) (hb : b ^ d ≤ B ^ d * W) :
    (a + b) ^ d ≤ (M + B) ^ d * W := by
  rw [add_pow, add_pow, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hterm : a ^ k * b ^ (d - k) ≤ M ^ k * B ^ (d - k) * W := by
    have hpow : (a ^ k * b ^ (d - k)) ^ d ≤ (M ^ k * B ^ (d - k) * W) ^ d := by
      calc (a ^ k * b ^ (d - k)) ^ d
          = (a ^ d) ^ k * (b ^ d) ^ (d - k) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k d, mul_comm (d - k) d, pow_mul, pow_mul]
        _ ≤ (M ^ d * W) ^ k * (B ^ d * W) ^ (d - k) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left ha k) (Nat.pow_le_pow_left hb (d - k))
        _ = (M ^ k) ^ d * (B ^ (d - k)) ^ d * (W ^ k * W ^ (d - k)) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d k, mul_comm d (d - k),
                  pow_mul, pow_mul]
              ring
        _ = (M ^ k * B ^ (d - k)) ^ d * W ^ (k + (d - k)) := by
              rw [← mul_pow, ← pow_add]
        _ = (M ^ k * B ^ (d - k) * W) ^ d := by
              rw [Nat.add_sub_of_le hkd, ← mul_pow]
    exact (Nat.pow_le_pow_iff_left hd).mp hpow
  calc a ^ k * b ^ (d - k) * d.choose k
      ≤ (M ^ k * B ^ (d - k) * W) * d.choose k := Nat.mul_le_mul_right _ hterm
    _ = M ^ k * B ^ (d - k) * d.choose k * W := by ring

/-- Pure-`ℕ` Bernoulli upper bound:
for `1 ≤ k` and `2 * k * y ≤ x`, `(x + y)^k ≤ x^(k - 1) * (x + 2 * k * y)`. -/
lemma bernoulli_pow_le : ∀ {k x y : ℕ}, 1 ≤ k → 2 * k * y ≤ x →
    (x + y) ^ k ≤ x ^ (k - 1) * (x + 2 * k * y) := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro x y _ hxy
    cases k with
    | zero => simp; omega
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hxy' : 2 * (k' + 1) * y ≤ x := by
        have hle : 2 * (k' + 1) * y ≤ 2 * (k' + 1 + 1) * y := by nlinarith
        exact le_trans hle hxy
      have hprev := ih hk1 hxy'
      have hpow_step : x ^ (k' + 1) = x ^ k' * x := pow_succ x k'
      calc (x + y) ^ (k' + 2)
          = (x + y) ^ (k' + 1) * (x + y) := pow_succ (x + y) (k' + 1)
        _ ≤ x ^ k' * (x + 2 * (k' + 1) * y) * (x + y) :=
            Nat.mul_le_mul_right _ (by simpa using hprev)
        _ = x ^ k' * (x ^ 2 + (2 * k' + 3) * x * y + (2 * (k' + 1) * y) * y) := by ring
        _ ≤ x ^ k' * (x ^ 2 + (2 * k' + 3) * x * y + x * y) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right y hxy') _)
        _ = (x ^ k' * x) * (x + 2 * (k' + 2) * y) := by ring
        _ = x ^ (k' + 1) * (x + 2 * (k' + 2) * y) := by rw [← hpow_step]

/-! ### Uniform Rising/Falling Product Bounds -/

private lemma prod_add_range_ge_pow (x i : ℕ) : x ^ i ≤ ∏ a ∈ Finset.range i, (x + a) := by
  calc x ^ i = ∏ _a ∈ Finset.range i, x := by simp
    _ ≤ ∏ a ∈ Finset.range i, (x + a) := Finset.prod_le_prod (fun a _ => Nat.le_add_right x a)

private lemma prod_add_range_le_mul_pow {x i : ℕ} (hi : 1 ≤ i) :
    ∏ a ∈ Finset.range i, (x + a) ≤ x * (x + (i - 1)) ^ (i - 1) := by
  have h0 : (0 : ℕ) ∈ Finset.range i := Finset.mem_range.mpr (by omega)
  rw [← Finset.mul_prod_erase (Finset.range i) (fun a => x + a) h0, add_zero]
  apply Nat.mul_le_mul_left x
  have hcard : ((Finset.range i).erase 0).card = i - 1 := by
    rw [Finset.card_erase_of_mem h0, Finset.card_range]
  calc ∏ a ∈ (Finset.range i).erase 0, (x + a)
      ≤ ∏ _a ∈ (Finset.range i).erase 0, (x + (i - 1)) := by
        apply Finset.prod_le_prod
        intro a ha
        have hai : a < i := Finset.mem_range.mp (Finset.mem_of_mem_erase ha)
        omega
    _ = (x + (i - 1)) ^ (i - 1) := by rw [Finset.prod_const, hcard]

private lemma prod_sub_range_ge_mul_pow {j i : ℕ} (hi : 2 ≤ i) :
    j * (j - (i - 2)) ^ (i - 2) ≤ ∏ r ∈ Finset.range (i - 1), (j - r) := by
  have h0 : (0 : ℕ) ∈ Finset.range (i - 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.mul_prod_erase (Finset.range (i - 1)) (fun r => j - r) h0, Nat.sub_zero]
  apply Nat.mul_le_mul_left j
  have hcard : ((Finset.range (i - 1)).erase 0).card = i - 2 := by
    rw [Finset.card_erase_of_mem h0, Finset.card_range]
    omega
  calc (j - (i - 2)) ^ (i - 2)
      = ∏ _r ∈ (Finset.range (i - 1)).erase 0, (j - (i - 2)) := by rw [Finset.prod_const, hcard]
    _ ≤ ∏ r ∈ (Finset.range (i - 1)).erase 0, (j - r) := by
        apply Finset.prod_le_prod
        intro r hr
        have hri : r < i - 1 := Finset.mem_range.mp (Finset.mem_of_mem_erase hr)
        omega

/-! ### Uniform L5 Core: Generic, Zero Case `A_0 = 0`, Zero Case `A_1 = 0` -/

/-- **L5 Generic Branch (`A_0 ≠ 0` and, if `i - 2 ∈ S`, `A_1 ≠ 0`):**
Proves `(n - (i - 1)) ^ (d * (4d - 1)) < (2 * s_max) ^ (4d - 1) * K_gen ^ d * x ^ (d * (8d - 3))`. -/
private lemma L5_generic {n i j d M_int Q_max s_max : ℕ} {S : Finset ℕ}
    (D : L3Data n i j d S) (hd2 : 2 ≤ d)
    (hQ_le : D.Q ≤ Q_max) (hs_le : D.s_S ≤ s_max) (hM : 2 * s_max ≤ M_int ^ d)
    (hA0 : (D.m : ℤ) - (D.Q * D.s_Sp * D.u : ℤ) ≠ 0)
    (hA1 : i - 2 ∈ S → (D.m * D.s_last : ℤ) - (D.Q * D.s_S * D.u : ℤ) + (D.V * D.u ^ 2 : ℤ) ≠ 0) :
    let C_c := M_int + Q_max * s_max
    let C_b := 1 + C_c
    let K_gen := C_b * C_c
    (n - (i - 1)) ^ (d * (4 * d - 1)) <
      (2 * s_max) ^ (4 * d - 1) * K_gen ^ d * D.x ^ (d * (8 * d - 3)) := by
  intro C_c C_b K_gen
  have hs_Sp_le : D.s_Sp ≤ s_max := by
    have : D.s_Sp ≤ D.s_S := by rw [D.hs_S_mul]; exact Nat.le_mul_of_pos_left _ D.hs_last_pos
    exact le_trans this hs_le
  -- Bound on (m * s_last)^d
  set W := D.V ^ (d - 1) * D.u ^ (2 * d - 1)
  have hms_pow : (D.m * D.s_last) ^ d ≤ M_int ^ d * W := by
    have h1 := le_of_lt D.hbound_m
    have h2 : 2 * D.s_S ≤ M_int ^ d := le_trans (Nat.mul_le_mul_left 2 hs_le) hM
    calc (D.m * D.s_last) ^ d ≤ 2 * D.s_S * D.V ^ (d - 1) * D.u ^ (2 * d - 1) := h1
      _ = (2 * D.s_S) * W := by unfold W; ring
      _ ≤ M_int ^ d * W := Nat.mul_le_mul_right W h2
  -- Bound on c'^d
  have hc'_le_sum : D.c' ≤ D.m * D.s_last + Q_max * s_max * D.u := by
    have hne : ((D.m : ℤ) - (D.Q * D.s_Sp * D.u : ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA0
    have hdvd_nat : D.c' ∣ ((D.m : ℤ) - (D.Q * D.s_Sp * D.u : ℤ)).natAbs :=
      Int.ofNat_dvd_left.mp D.hc'_dvd
    have h1 : D.c' ≤ ((D.m : ℤ) - (D.Q * D.s_Sp * D.u : ℤ)).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_nat
    have h2 : ((D.m : ℤ) - (D.Q * D.s_Sp * D.u : ℤ)).natAbs ≤ D.m + D.Q * D.s_Sp * D.u := by
      have hcast : ((D.m : ℤ) - (D.Q * D.s_Sp * D.u : ℤ)) = (D.m : ℤ) - ((D.Q * D.s_Sp * D.u : ℕ) : ℤ) := by
        push_cast; ring
      rw [hcast]
      exact natAbs_sub_le_add D.m (D.Q * D.s_Sp * D.u)
    have hm_le : D.m ≤ D.m * D.s_last := Nat.le_mul_of_pos_right D.m D.hs_last_pos
    have hQsu : D.Q * D.s_Sp * D.u ≤ Q_max * s_max * D.u :=
      Nat.mul_le_mul_right D.u (Nat.mul_le_mul hQ_le hs_Sp_le)
    exact le_trans (le_trans h1 h2) (Nat.add_le_add hm_le hQsu)
  have hc'_pow : D.c' ^ d ≤ C_c ^ d * W := by
    have hu_pow : (Q_max * s_max * D.u) ^ d ≤ (Q_max * s_max) ^ d * W := by
      have hud : D.u ^ d ≤ W := by
        have hV1 : 1 ≤ D.V ^ (d - 1) := Nat.one_le_pow _ _ D.hV_pos
        have hu1 : D.u ^ d ≤ D.u ^ (2 * d - 1) := Nat.pow_le_pow_right D.hu_pos (by omega)
        calc D.u ^ d = 1 * D.u ^ d := (one_mul _).symm
          _ ≤ D.V ^ (d - 1) * D.u ^ (2 * d - 1) := Nat.mul_le_mul hV1 hu1
      calc (Q_max * s_max * D.u) ^ d = (Q_max * s_max) ^ d * D.u ^ d := mul_pow _ _ _
        _ ≤ (Q_max * s_max) ^ d * W := Nat.mul_le_mul_left _ hud
    have hsum := add_pow_le_of_pow_le (by omega : d ≠ 0) hms_pow hu_pow
    exact le_trans (Nat.pow_le_pow_left hc'_le_sum d) hsum
  -- Bound on m * s_last ≤ M_int * V * u^2
  have hms_lin : D.m * D.s_last ≤ M_int * D.V * D.u ^ 2 := by
    have hW_le : W ≤ (D.V * D.u ^ 2) ^ d := by
      rw [mul_pow, ← pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right D.hV_pos (by omega))
        (Nat.pow_le_pow_right D.hu_pos (by omega))
    have hpow : (D.m * D.s_last) ^ d ≤ (M_int * D.V * D.u ^ 2) ^ d := by
      calc (D.m * D.s_last) ^ d ≤ M_int ^ d * W := hms_pow
        _ ≤ M_int ^ d * (D.V * D.u ^ 2) ^ d := Nat.mul_le_mul_left _ hW_le
        _ = (M_int * D.V * D.u ^ 2) ^ d := by rw [← mul_pow, mul_assoc]
    exact (Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp hpow
  -- Bound on (x + 1)^d ≤ K_gen^d * U^(4d - 1)
  have hx1_pow : (D.x + 1) ^ d ≤ K_gen ^ d * D.U ^ (4 * d - 1) := by
    have hVu2_pos : 1 ≤ D.V * D.u ^ 2 := Nat.mul_pos D.hV_pos (Nat.pow_pos D.hu_pos)
    have hCb_ge1 : 1 ≤ C_b := by omega
    have h_step : D.x + 1 ≤ D.V * (C_b * D.V * D.u ^ 2) * D.c' := by
      by_cases him2 : i - 2 ∈ S
      · obtain ⟨_, hb_dvd, hx_eq⟩ := D.hres_mem him2
        set b := Nat.gcd (roughPart i (n - (i - 2))) (D.x + 1)
        have hA1_ne := hA1 him2
        have hne : ((D.m * D.s_last : ℤ) - (D.Q * D.s_S * D.u : ℤ) + (D.V * D.u ^ 2 : ℤ)).natAbs ≠ 0 :=
          Int.natAbs_ne_zero.mpr hA1_ne
        have hdvd_nat : b ∣ ((D.m * D.s_last : ℤ) - (D.Q * D.s_S * D.u : ℤ) + (D.V * D.u ^ 2 : ℤ)).natAbs :=
          Int.ofNat_dvd_left.mp hb_dvd
        have hb1 : b ≤ ((D.m * D.s_last : ℤ) - (D.Q * D.s_S * D.u : ℤ) + (D.V * D.u ^ 2 : ℤ)).natAbs :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_nat
        have hb2 : b ≤ D.m * D.s_last + D.Q * D.s_S * D.u + D.V * D.u ^ 2 := by
          have hcast : ((D.m * D.s_last : ℤ) - (D.Q * D.s_S * D.u : ℤ) + (D.V * D.u ^ 2 : ℤ)) =
              ((D.m * D.s_last : ℕ) : ℤ) - ((D.Q * D.s_S * D.u : ℕ) : ℤ) + ((D.V * D.u ^ 2 : ℕ) : ℤ) := by
            push_cast; ring
          rw [hcast] at hb1
          exact le_trans hb1 (natAbs_sub_add_le (D.m * D.s_last) (D.Q * D.s_S * D.u) (D.V * D.u ^ 2))
        have hQsu : D.Q * D.s_S * D.u ≤ Q_max * s_max * (D.V * D.u ^ 2) := by
          have hu_le : D.u ≤ D.V * D.u ^ 2 := by
            have h1 : 1 ≤ D.V * D.u := Nat.mul_pos D.hV_pos D.hu_pos
            calc D.u = 1 * D.u := (one_mul _).symm
              _ ≤ (D.V * D.u) * D.u := Nat.mul_le_mul_right D.u h1
              _ = D.V * D.u ^ 2 := by ring
          exact Nat.mul_le_mul (Nat.mul_le_mul hQ_le hs_le) hu_le
        have hb_le : b ≤ C_b * D.V * D.u ^ 2 := by
          have hsum : D.m * D.s_last + D.Q * D.s_S * D.u + D.V * D.u ^ 2 ≤
              (1 + M_int + Q_max * s_max) * (D.V * D.u ^ 2) := by
            calc D.m * D.s_last + D.Q * D.s_S * D.u + D.V * D.u ^ 2
                ≤ M_int * D.V * D.u ^ 2 + Q_max * s_max * (D.V * D.u ^ 2) + D.V * D.u ^ 2 := by omega
              _ = (1 + M_int + Q_max * s_max) * (D.V * D.u ^ 2) := by ring
          have hCb_eq : C_b * D.V * D.u ^ 2 = (1 + M_int + Q_max * s_max) * (D.V * D.u ^ 2) := by
            dsimp only [C_b, C_c]; ring
          omega
        calc D.x + 1 = D.u_im2 * b * D.c' := hx_eq
          _ ≤ D.V * (C_b * D.V * D.u ^ 2) * D.c' :=
              Nat.mul_le_mul_right D.c' (Nat.mul_le_mul D.hu_im2_le_V hb_le)
      · have hx_eq := D.hres_notMem him2
        have h1_le : 1 ≤ C_b * D.V * D.u ^ 2 := by
          calc 1 = 1 * 1 := (one_mul 1).symm
            _ ≤ C_b * (D.V * D.u ^ 2) := Nat.mul_le_mul hCb_ge1 hVu2_pos
            _ = C_b * D.V * D.u ^ 2 := by ring
        calc D.x + 1 = D.u_im2 * 1 * D.c' := by rw [mul_one]; exact hx_eq
          _ ≤ D.V * (C_b * D.V * D.u ^ 2) * D.c' :=
              Nat.mul_le_mul_right D.c' (Nat.mul_le_mul D.hu_im2_le_V h1_le)
    have hV_exp : D.V ^ (3 * d - 1) ≤ D.V ^ (4 * d - 1) := Nat.pow_le_pow_right D.hV_pos (by omega)
    have hexpV : d + d + (d - 1) = 3 * d - 1 := by omega
    have hexpu : 2 * d + (2 * d - 1) = 4 * d - 1 := by omega
    calc (D.x + 1) ^ d
        ≤ (D.V * (C_b * D.V * D.u ^ 2) * D.c') ^ d := Nat.pow_le_pow_left h_step d
      _ = D.V ^ d * (C_b ^ d * D.V ^ d * D.u ^ (2 * d)) * D.c' ^ d := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]
      _ ≤ D.V ^ d * (C_b ^ d * D.V ^ d * D.u ^ (2 * d)) * (C_c ^ d * W) :=
          Nat.mul_le_mul_left _ hc'_pow
      _ = (C_b * C_c) ^ d * (D.V ^ d * D.V ^ d * D.V ^ (d - 1)) * (D.u ^ (2 * d) * D.u ^ (2 * d - 1)) := by
          unfold W; rw [mul_pow]; ring
      _ = K_gen ^ d * D.V ^ (3 * d - 1) * D.u ^ (4 * d - 1) := by
          rw [← pow_add, ← pow_add, hexpV, ← pow_add, hexpu]
      _ ≤ K_gen ^ d * D.V ^ (4 * d - 1) * D.u ^ (4 * d - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hV_exp)
      _ = K_gen ^ d * D.U ^ (4 * d - 1) := by rw [D.hU_mul, mul_pow]; ring
  -- Combine x^d < K_gen^d * U^(4d-1) with U * (n-(i-1))^d < 2 * s_max * x^(2d)
  have hx_pow_lt : D.x ^ d < K_gen ^ d * D.U ^ (4 * d - 1) :=
    lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.lt_succ_self D.x) (by omega)) hx1_pow
  have hU_lt : D.U * (n - (i - 1)) ^ d < 2 * s_max * D.x ^ (2 * d) := by
    calc D.U * (n - (i - 1)) ^ d < 2 * D.s_S * D.x ^ (2 * d) := D.hbound_U
      _ ≤ 2 * s_max * D.x ^ (2 * d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hs_le)
  have hU_pow : D.U ^ (4 * d - 1) * (n - (i - 1)) ^ (d * (4 * d - 1)) <
      (2 * s_max) ^ (4 * d - 1) * D.x ^ (2 * d * (4 * d - 1)) := by
    have := Nat.pow_lt_pow_left hU_lt (by omega : 4 * d - 1 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using this
  have hK_pos : 0 < K_gen ^ d := by
    have hCc : 0 < C_c := by
      have hM_pos : 0 < M_int := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, zero_pow (by omega)] at hM
        have : 0 < s_max := lt_of_lt_of_le D.hs_S_pos hs_le
        omega
      dsimp only [C_c]; omega
    exact Nat.pow_pos (Nat.mul_pos (by dsimp only [C_b]; omega) hCc)
  have hmul : D.x ^ d * (n - (i - 1)) ^ (d * (4 * d - 1)) <
      D.x ^ d * ((2 * s_max) ^ (4 * d - 1) * K_gen ^ d * D.x ^ (d * (8 * d - 3))) := by
    have hexp : d + d * (8 * d - 3) = 2 * d * (4 * d - 1) := by
      zify [show 1 ≤ 4 * d by omega, show 3 ≤ 8 * d by omega]; ring
    calc D.x ^ d * (n - (i - 1)) ^ (d * (4 * d - 1))
        ≤ (K_gen ^ d * D.U ^ (4 * d - 1)) * (n - (i - 1)) ^ (d * (4 * d - 1)) :=
          Nat.mul_le_mul_right _ (le_of_lt hx_pow_lt)
      _ = K_gen ^ d * (D.U ^ (4 * d - 1) * (n - (i - 1)) ^ (d * (4 * d - 1))) := by ring
      _ < K_gen ^ d * ((2 * s_max) ^ (4 * d - 1) * D.x ^ (2 * d * (4 * d - 1))) :=
          Nat.mul_lt_mul_of_pos_left hU_pow hK_pos
      _ = K_gen ^ d * ((2 * s_max) ^ (4 * d - 1) * (D.x ^ d * D.x ^ (d * (8 * d - 3)))) := by
          rw [← pow_add, hexp]
      _ = D.x ^ d * ((2 * s_max) ^ (4 * d - 1) * K_gen ^ d * D.x ^ (d * (8 * d - 3))) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **L5 Zero Case `A_0 = 0` (`m = Q * s_Sp * u`):**
Proves `10 ^ d * x < 2 * i ^ 2 * 11 ^ d * Q ^ d * s_S ^ (d - 1)` using `p_0 = i - 1` valuation. -/
private lemma L5_zero_A0 {n i j d : ℕ} {S : Finset ℕ}
    (D : L3Data n i j d S)
    (hd2 : 2 ≤ d) (h2d : 2 * d = i) (hS_sub : S ⊆ Finset.range i) (hS_card : S.card = d)
    (h0 : 0 ∉ S) (h2j_le_n : 2 * j ≤ n)
    (hp0 : (i - 1).Prime) (hndvd_d : ¬ (d - 1) ∣ d)
    (h11_10 : (D.x + (i - 1)) * (D.x + 1) * 10 < 11 * D.x ^ 2)
    (hx_bern1 : 2 * d * i ≤ D.x) (hx_bern2 : 2 * (i - 1) ^ 2 ≤ D.x)
    (hA0 : (D.m : ℤ) - (D.Q * D.s_Sp * D.u : ℤ) = 0) :
    10 ^ d * D.x < 2 * i ^ 2 * 11 ^ d * D.Q ^ d * D.s_S ^ (d - 1) := by
  have hx_pos : 0 < D.x := lt_of_lt_of_le (by decide) D.hx_ge
  have hm_eq : D.m = D.Q * D.s_Sp * D.u := by exact_mod_cast (sub_eq_zero.mp hA0)
  have hU_nm : D.U * (n - (i - 1)) = D.Q * D.s_S * D.x * (D.x + 1) := by
    have hq := D.hquad
    rw [hm_eq] at hq
    have h1 : D.u * (D.U * (n - (i - 1))) = D.u * (D.Q * D.s_S * D.x * (D.x + 1)) := by
      calc D.u * (D.U * (n - (i - 1)))
          = D.V * D.u ^ 2 * (n - (i - 1)) := by rw [D.hU_mul]; ring
        _ = D.Q * D.s_Sp * D.u * D.s_last * D.x ^ 2 + D.Q * D.s_S * D.u * D.x := hq
        _ = D.Q * (D.s_last * D.s_Sp) * D.u * D.x ^ 2 + D.Q * D.s_S * D.u * D.x := by ring
        _ = D.u * (D.Q * D.s_S * D.x * (D.x + 1)) := by rw [← D.hs_S_mul]; ring
    exact Nat.eq_of_mul_eq_mul_left D.hu_pos h1
  -- Master identity for A_0 = 0
  have hMaster : ∏ t ∈ S, (D.Q * D.s_S * D.x * (D.x + 1) + D.U * (i - 1 - t)) =
      D.s_S * D.U ^ (d - 1) * ∏ a ∈ Finset.range i, (D.x + a) := by
    have hLHS : ∏ t ∈ S, (D.Q * D.s_S * D.x * (D.x + 1) + D.U * (i - 1 - t)) =
        D.U ^ d * ∏ t ∈ S, (n - t) := by
      have hpow : D.U ^ d = ∏ _t ∈ S, D.U := by rw [Finset.prod_const, hS_card]
      rw [hpow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro t ht
      have hti : t < i := Finset.mem_range.mp (hS_sub ht)
      have hnt : n - t = (n - (i - 1)) + (i - 1 - t) := by
        have hx_def := D.hx_eq
        have := D.hx_ge
        omega
      rw [hnt, mul_add D.U, hU_nm]
    rw [hLHS]
    have hUd : D.U ^ d = D.U ^ (d - 1) * D.U := (pow_pred_mul_self (by omega)).symm
    calc D.U ^ d * ∏ t ∈ S, (n - t)
        = D.U ^ (d - 1) * (D.U * ∏ t ∈ S, (n - t)) := by rw [hUd]; ring
      _ = D.U ^ (d - 1) * (D.s_S * ∏ a ∈ Finset.range i, (D.x + a)) := by rw [D.heq_E]
      _ = D.s_S * D.U ^ (d - 1) * ∏ a ∈ Finset.range i, (D.x + a) := by ring
  -- Upper bound U < Q * s_S * (x + 1)
  have hU_lt_Q : D.U < D.Q * D.s_S * (D.x + 1) := by
    have hx_lt_nm : D.x < n - (i - 1) := by
      have := D.hx_eq; have := D.hx_ge; omega
    have h1 : D.U * D.x < (D.Q * D.s_S * (D.x + 1)) * D.x := by
      calc D.U * D.x < D.U * (n - (i - 1)) := Nat.mul_lt_mul_of_pos_left hx_lt_nm D.hU_pos
        _ = (D.Q * D.s_S * (D.x + 1)) * D.x := by rw [hU_nm]; ring
    exact Nat.lt_of_mul_lt_mul_right h1
  -- Step 1: 10^d * U^(d-1) < 11^d * Q^d * s_S^(d-1)
  have hStep1 : 10 ^ d * D.U ^ (d - 1) < 11 ^ d * D.Q ^ d * D.s_S ^ (d - 1) := by
    have hLHS_le : ∏ t ∈ S, (D.Q * D.s_S * D.x * (D.x + 1) + D.U * (i - 1 - t)) ≤
        (D.Q * D.s_S * (D.x + 1) * (D.x + (i - 1))) ^ d := by
      calc ∏ t ∈ S, (D.Q * D.s_S * D.x * (D.x + 1) + D.U * (i - 1 - t))
          ≤ ∏ _t ∈ S, (D.Q * D.s_S * (D.x + 1) * (D.x + (i - 1))) := by
            apply Finset.prod_le_prod
            intro t _
            have hd_le : i - 1 - t ≤ i - 1 := Nat.sub_le _ _
            have hU_le := le_of_lt hU_lt_Q
            calc D.Q * D.s_S * D.x * (D.x + 1) + D.U * (i - 1 - t)
                ≤ D.Q * D.s_S * D.x * (D.x + 1) + (D.Q * D.s_S * (D.x + 1)) * (i - 1) :=
                  Nat.add_le_add_left (Nat.mul_le_mul hU_le hd_le) _
              _ = D.Q * D.s_S * (D.x + 1) * (D.x + (i - 1)) := by ring
        _ = (D.Q * D.s_S * (D.x + 1) * (D.x + (i - 1))) ^ d := by rw [Finset.prod_const, hS_card]
    have hRHS_ge : D.s_S * D.U ^ (d - 1) * D.x ^ (2 * d) ≤
        D.s_S * D.U ^ (d - 1) * ∏ a ∈ Finset.range i, (D.x + a) := by
      rw [h2d]
      exact Nat.mul_le_mul_left _ (prod_add_range_ge_pow D.x i)
    have hmain : D.s_S * D.U ^ (d - 1) * D.x ^ (2 * d) ≤
        D.s_S * (D.Q ^ d * D.s_S ^ (d - 1) * ((D.x + (i - 1)) * (D.x + 1)) ^ d) := by
      have hs_pow : D.s_S ^ d = D.s_S * D.s_S ^ (d - 1) := (self_mul_pow_pred (by omega)).symm
      calc D.s_S * D.U ^ (d - 1) * D.x ^ (2 * d)
          ≤ D.s_S * D.U ^ (d - 1) * ∏ a ∈ Finset.range i, (D.x + a) := hRHS_ge
        _ = ∏ t ∈ S, (D.Q * D.s_S * D.x * (D.x + 1) + D.U * (i - 1 - t)) := hMaster.symm
        _ ≤ (D.Q * D.s_S * (D.x + 1) * (D.x + (i - 1))) ^ d := hLHS_le
        _ = ((D.Q * D.s_S) * ((D.x + (i - 1)) * (D.x + 1))) ^ d := by ring
        _ = (D.Q * D.s_S) ^ d * ((D.x + (i - 1)) * (D.x + 1)) ^ d := mul_pow _ _ _
        _ = D.Q ^ d * D.s_S ^ d * ((D.x + (i - 1)) * (D.x + 1)) ^ d := by rw [mul_pow]
        _ = D.s_S * (D.Q ^ d * D.s_S ^ (d - 1) * ((D.x + (i - 1)) * (D.x + 1)) ^ d) := by
            rw [hs_pow]; ring
    have hcancel_s : D.U ^ (d - 1) * D.x ^ (2 * d) ≤
        D.Q ^ d * D.s_S ^ (d - 1) * ((D.x + (i - 1)) * (D.x + 1)) ^ d :=
      Nat.le_of_mul_le_mul_left (by simpa [mul_assoc] using hmain) D.hs_S_pos
    have hmul10 : (10 ^ d * D.U ^ (d - 1)) * D.x ^ (2 * d) <
        (11 ^ d * D.Q ^ d * D.s_S ^ (d - 1)) * D.x ^ (2 * d) := by
      have hpow11 : ((D.x + (i - 1)) * (D.x + 1) * 10) ^ d < (11 * D.x ^ 2) ^ d :=
        Nat.pow_lt_pow_left h11_10 (by omega)
      have hQs_pos : 0 < D.Q ^ d * D.s_S ^ (d - 1) :=
        Nat.mul_pos (Nat.pow_pos D.hQ_pos) (Nat.pow_pos D.hs_S_pos)
      calc (10 ^ d * D.U ^ (d - 1)) * D.x ^ (2 * d)
          = 10 ^ d * (D.U ^ (d - 1) * D.x ^ (2 * d)) := by ring
        _ ≤ 10 ^ d * (D.Q ^ d * D.s_S ^ (d - 1) * ((D.x + (i - 1)) * (D.x + 1)) ^ d) :=
            Nat.mul_le_mul_left _ hcancel_s
        _ = (D.Q ^ d * D.s_S ^ (d - 1)) * (((D.x + (i - 1)) * (D.x + 1)) ^ d * 10 ^ d) := by ring
        _ = (D.Q ^ d * D.s_S ^ (d - 1)) * ((D.x + (i - 1)) * (D.x + 1) * 10) ^ d := by
            rw [mul_pow ((D.x + (i - 1)) * (D.x + 1)) 10 d]
        _ < (D.Q ^ d * D.s_S ^ (d - 1)) * (11 * D.x ^ 2) ^ d :=
            Nat.mul_lt_mul_of_pos_left hpow11 hQs_pos
        _ = (11 ^ d * D.Q ^ d * D.s_S ^ (d - 1)) * D.x ^ (2 * d) := by
            rw [mul_pow, ← pow_mul]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul10
  -- Non-vanishing: Q^d * s_S^(d-1) ≠ U^(d-1) via p_0 = i - 1 valuation
  have hne_lam : D.Q ^ d * D.s_S ^ (d - 1) ≠ D.U ^ (d - 1) := by
    intro hEq
    have hval := congrArg (fun m => m.factorization (i - 1)) hEq
    have hQd_ne : D.Q ^ d ≠ 0 := pow_ne_zero d (Nat.ne_of_gt D.hQ_pos)
    have hs_ne : D.s_S ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) (Nat.ne_of_gt D.hs_S_pos)
    rw [Nat.factorization_mul hQd_ne hs_ne, Finsupp.add_apply,
        Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
        Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, D.hQ_fact_prime hp0, mul_one] at hval
    have hdvd : (d - 1) ∣ d := by
      refine ⟨D.U.factorization (i - 1) - D.s_S.factorization (i - 1), ?_⟩
      zify [show D.s_S.factorization (i - 1) ≤ D.U.factorization (i - 1) by nlinarith]
      linarith
    exact hndvd_d hdvd
  -- Split on λ < 1 vs λ > 1
  rcases lt_or_gt_of_ne hne_lam with hlt | hgt
  · -- λ < 1: Q^d * s_S^(d-1) + 1 ≤ U^(d-1)
    have hLHS_le : ∏ t ∈ S, (D.Q * D.s_S * D.x * (D.x + 1) + D.U * (i - 1 - t)) ≤
        (D.Q * D.s_S * D.x * (D.x + i)) ^ d := by
      calc ∏ t ∈ S, (D.Q * D.s_S * D.x * (D.x + 1) + D.U * (i - 1 - t))
          ≤ ∏ _t ∈ S, (D.Q * D.s_S * D.x * (D.x + i)) := by
            apply Finset.prod_le_prod
            intro t ht
            have hne0 : t ≠ 0 := fun hEq => h0 (hEq ▸ ht)
            have hd_le : i - 1 - t ≤ i - 2 := by omega
            have hU_le := le_of_lt hU_lt_Q
            have hx_ge_i2 : i - 2 ≤ D.x := by
              have hle1 : i ≤ 2 * d * i := by
                calc i = 1 * i := (one_mul i).symm
                  _ ≤ (2 * d) * i := Nat.mul_le_mul_right i (by omega)
              omega
            have hpoly : (D.x + 1) * (D.x + (i - 2)) ≤ D.x * (D.x + i) := by
              have : D.x * (D.x + i) = (D.x + 1) * (D.x + (i - 2)) + (D.x - (i - 2)) := by
                zify [show 2 ≤ i by omega, hx_ge_i2]; ring
              omega
            calc D.Q * D.s_S * D.x * (D.x + 1) + D.U * (i - 1 - t)
                ≤ D.Q * D.s_S * D.x * (D.x + 1) + (D.Q * D.s_S * (D.x + 1)) * (i - 2) :=
                  Nat.add_le_add_left (Nat.mul_le_mul hU_le hd_le) _
              _ = D.Q * D.s_S * ((D.x + 1) * (D.x + (i - 2))) := by ring
              _ ≤ D.Q * D.s_S * (D.x * (D.x + i)) := Nat.mul_le_mul_left _ hpoly
              _ = D.Q * D.s_S * D.x * (D.x + i) := by ring
        _ = (D.Q * D.s_S * D.x * (D.x + i)) ^ d := by rw [Finset.prod_const, hS_card]
    have hstep : D.U ^ (d - 1) * D.x ^ d ≤ D.Q ^ d * D.s_S ^ (d - 1) * (D.x + i) ^ d := by
      have hRHS_ge : D.s_S * D.U ^ (d - 1) * D.x ^ (2 * d) ≤
          D.s_S * D.U ^ (d - 1) * ∏ a ∈ Finset.range i, (D.x + a) := by
        rw [h2d]; exact Nat.mul_le_mul_left _ (prod_add_range_ge_pow D.x i)
      have hs_pow : D.s_S ^ d = D.s_S * D.s_S ^ (d - 1) := (self_mul_pow_pred (by omega)).symm
      have hbig : (D.s_S * D.x ^ d) * (D.U ^ (d - 1) * D.x ^ d) ≤
          (D.s_S * D.x ^ d) * (D.Q ^ d * D.s_S ^ (d - 1) * (D.x + i) ^ d) := by
        calc (D.s_S * D.x ^ d) * (D.U ^ (d - 1) * D.x ^ d)
            = D.s_S * D.U ^ (d - 1) * (D.x ^ d * D.x ^ d) := by ring
          _ = D.s_S * D.U ^ (d - 1) * D.x ^ (2 * d) := by rw [← pow_add, show d + d = 2 * d by omega]
          _ ≤ D.s_S * D.U ^ (d - 1) * ∏ a ∈ Finset.range i, (D.x + a) := hRHS_ge
          _ = ∏ t ∈ S, (D.Q * D.s_S * D.x * (D.x + 1) + D.U * (i - 1 - t)) := hMaster.symm
          _ ≤ (D.Q * D.s_S * D.x * (D.x + i)) ^ d := hLHS_le
          _ = D.Q ^ d * D.s_S ^ d * D.x ^ d * (D.x + i) ^ d := by rw [mul_pow, mul_pow, mul_pow]
          _ = (D.s_S * D.x ^ d) * (D.Q ^ d * D.s_S ^ (d - 1) * (D.x + i) ^ d) := by rw [hs_pow]; ring
      exact Nat.le_of_mul_le_mul_left hbig (Nat.mul_pos D.hs_S_pos (Nat.pow_pos hx_pos))
    have hbern := bernoulli_pow_le (k := d) (x := D.x) (y := i) (by omega) hx_bern1
    have hlin : D.U ^ (d - 1) * D.x ≤ D.Q ^ d * D.s_S ^ (d - 1) * (D.x + 2 * d * i) := by
      have hxd : D.x ^ d = D.x ^ (d - 1) * D.x := (pow_pred_mul_self (by omega)).symm
      have h1 : D.x ^ (d - 1) * (D.U ^ (d - 1) * D.x) ≤
          D.x ^ (d - 1) * (D.Q ^ d * D.s_S ^ (d - 1) * (D.x + 2 * d * i)) := by
        calc D.x ^ (d - 1) * (D.U ^ (d - 1) * D.x)
            = D.U ^ (d - 1) * D.x ^ d := by rw [hxd]; ring
          _ ≤ D.Q ^ d * D.s_S ^ (d - 1) * (D.x + i) ^ d := hstep
          _ ≤ D.Q ^ d * D.s_S ^ (d - 1) * (D.x ^ (d - 1) * (D.x + 2 * d * i)) :=
              Nat.mul_le_mul_left _ hbern
          _ = D.x ^ (d - 1) * (D.Q ^ d * D.s_S ^ (d - 1) * (D.x + 2 * d * i)) := by ring
      exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hx_pos)
    have hx_le : D.x ≤ 2 * d * i * (D.Q ^ d * D.s_S ^ (d - 1)) := by
      have hgap : D.Q ^ d * D.s_S ^ (d - 1) + 1 ≤ D.U ^ (d - 1) := hlt
      exact le_of_succ_mul_le_mul_add (le_trans (Nat.mul_le_mul_right D.x hgap) hlin)
    have h2di_lt : 2 * d * i < 2 * i ^ 2 := by
      have hi2 : 0 < i ^ 2 := Nat.pow_pos (by omega)
      calc 2 * d * i = i * i := by rw [h2d]
        _ = i ^ 2 := (sq i).symm
        _ < 2 * i ^ 2 := by omega
    have hQs_pos : 0 < D.Q ^ d * D.s_S ^ (d - 1) :=
      Nat.mul_pos (Nat.pow_pos D.hQ_pos) (Nat.pow_pos D.hs_S_pos)
    have hx_lt : D.x < 2 * i ^ 2 * D.Q ^ d * D.s_S ^ (d - 1) := by
      calc D.x ≤ 2 * d * i * (D.Q ^ d * D.s_S ^ (d - 1)) := hx_le
        _ < 2 * i ^ 2 * (D.Q ^ d * D.s_S ^ (d - 1)) := Nat.mul_lt_mul_of_pos_right h2di_lt hQs_pos
        _ = 2 * i ^ 2 * D.Q ^ d * D.s_S ^ (d - 1) := by ring
    have h10_le_11 : 10 ^ d ≤ 11 ^ d := Nat.pow_le_pow_left (by decide) d
    calc 10 ^ d * D.x < 10 ^ d * (2 * i ^ 2 * D.Q ^ d * D.s_S ^ (d - 1)) :=
          Nat.mul_lt_mul_of_pos_left hx_lt (by positivity)
      _ ≤ 11 ^ d * (2 * i ^ 2 * D.Q ^ d * D.s_S ^ (d - 1)) := Nat.mul_le_mul_right _ h10_le_11
      _ = 2 * i ^ 2 * 11 ^ d * D.Q ^ d * D.s_S ^ (d - 1) := by ring
  · -- λ > 1: U^(d-1) + 1 ≤ Q^d * s_S^(d-1)
    have hLHS_ge : D.Q ^ d * D.s_S ^ d * D.x ^ (2 * d) ≤
        ∏ t ∈ S, (D.Q * D.s_S * D.x * (D.x + 1) + D.U * (i - 1 - t)) := by
      calc D.Q ^ d * D.s_S ^ d * D.x ^ (2 * d)
          = (D.Q * D.s_S * D.x ^ 2) ^ d := by rw [mul_pow, mul_pow, ← pow_mul]
        _ = ∏ _t ∈ S, (D.Q * D.s_S * D.x ^ 2) := by rw [Finset.prod_const, hS_card]
        _ ≤ ∏ t ∈ S, (D.Q * D.s_S * D.x * (D.x + 1) + D.U * (i - 1 - t)) := by
            apply Finset.prod_le_prod
            intro t _
            have h1 : D.Q * D.s_S * D.x ^ 2 ≤ D.Q * D.s_S * D.x * (D.x + 1) := by
              calc D.Q * D.s_S * D.x ^ 2 = D.Q * D.s_S * D.x * D.x := by ring
                _ ≤ D.Q * D.s_S * D.x * (D.x + 1) := Nat.mul_le_mul_left _ (Nat.le_succ D.x)
            exact le_trans h1 (Nat.le_add_right _ _)
    have hstep : D.Q ^ d * D.s_S ^ (d - 1) * D.x ^ (i - 1) ≤
        D.U ^ (d - 1) * (D.x + (i - 1)) ^ (i - 1) := by
      have hs_pow : D.s_S ^ d = D.s_S * D.s_S ^ (d - 1) := (self_mul_pow_pred (by omega)).symm
      have hx2d : D.x ^ (2 * d) = D.x * D.x ^ (i - 1) := by
        rw [h2d]; exact (self_mul_pow_pred (by omega)).symm
      have hbig : (D.s_S * D.x) * (D.Q ^ d * D.s_S ^ (d - 1) * D.x ^ (i - 1)) ≤
          (D.s_S * D.x) * (D.U ^ (d - 1) * (D.x + (i - 1)) ^ (i - 1)) := by
        calc (D.s_S * D.x) * (D.Q ^ d * D.s_S ^ (d - 1) * D.x ^ (i - 1))
            = D.Q ^ d * D.s_S ^ d * D.x ^ (2 * d) := by rw [hs_pow, hx2d]; ring
          _ ≤ ∏ t ∈ S, (D.Q * D.s_S * D.x * (D.x + 1) + D.U * (i - 1 - t)) := hLHS_ge
          _ = D.s_S * D.U ^ (d - 1) * ∏ a ∈ Finset.range i, (D.x + a) := hMaster
          _ ≤ D.s_S * D.U ^ (d - 1) * (D.x * (D.x + (i - 1)) ^ (i - 1)) :=
              Nat.mul_le_mul_left _ (prod_add_range_le_mul_pow (by omega))
          _ = (D.s_S * D.x) * (D.U ^ (d - 1) * (D.x + (i - 1)) ^ (i - 1)) := by ring
      exact Nat.le_of_mul_le_mul_left hbig (Nat.mul_pos D.hs_S_pos hx_pos)
    have hbern_arg : 2 * (i - 1) * (i - 1) ≤ D.x := by
      have : 2 * (i - 1) * (i - 1) = 2 * (i - 1) ^ 2 := by ring
      rw [this]; exact hx_bern2
    have hbern := bernoulli_pow_le (k := i - 1) (x := D.x) (y := i - 1) (by omega) hbern_arg
    have hlin : D.Q ^ d * D.s_S ^ (d - 1) * D.x ≤ D.U ^ (d - 1) * (D.x + 2 * (i - 1) ^ 2) := by
      have hxi : D.x ^ (i - 1) = D.x ^ (i - 2) * D.x := by
        have := pow_pred_mul_self (a := D.x) (k := i - 1) (by omega)
        have hsub : i - 1 - 1 = i - 2 := by omega
        rw [hsub] at this; exact this.symm
      have h1 : D.x ^ (i - 2) * (D.Q ^ d * D.s_S ^ (d - 1) * D.x) ≤
          D.x ^ (i - 2) * (D.U ^ (d - 1) * (D.x + 2 * (i - 1) ^ 2)) := by
        calc D.x ^ (i - 2) * (D.Q ^ d * D.s_S ^ (d - 1) * D.x)
            = D.Q ^ d * D.s_S ^ (d - 1) * D.x ^ (i - 1) := by rw [hxi]; ring
          _ ≤ D.U ^ (d - 1) * (D.x + (i - 1)) ^ (i - 1) := hstep
          _ ≤ D.U ^ (d - 1) * (D.x ^ (i - 2) * (D.x + 2 * (i - 1) ^ 2)) := by
              have hEq : 2 * (i - 1) * (i - 1) = 2 * (i - 1) ^ 2 := by ring
              have hsub : i - 1 - 1 = i - 2 := by omega
              rw [hEq, hsub] at hbern
              exact Nat.mul_le_mul_left _ hbern
          _ = D.x ^ (i - 2) * (D.U ^ (d - 1) * (D.x + 2 * (i - 1) ^ 2)) := by ring
      exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hx_pos)
    have hx_le : D.x ≤ 2 * (i - 1) ^ 2 * D.U ^ (d - 1) := by
      have hgap : D.U ^ (d - 1) + 1 ≤ D.Q ^ d * D.s_S ^ (d - 1) := hgt
      exact le_of_succ_mul_le_mul_add (le_trans (Nat.mul_le_mul_right D.x hgap) hlin)
    have h2i2 : 2 * (i - 1) ^ 2 ≤ 2 * i ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.sub_le i 1) 2)
    calc 10 ^ d * D.x
        ≤ 10 ^ d * (2 * (i - 1) ^ 2 * D.U ^ (d - 1)) := Nat.mul_le_mul_left _ hx_le
      _ ≤ 10 ^ d * (2 * i ^ 2 * D.U ^ (d - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2i2)
      _ = (2 * i ^ 2) * (10 ^ d * D.U ^ (d - 1)) := by ring
      _ < (2 * i ^ 2) * (11 ^ d * D.Q ^ d * D.s_S ^ (d - 1)) :=
          Nat.mul_lt_mul_of_pos_left hStep1 (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
      _ = 2 * i ^ 2 * 11 ^ d * D.Q ^ d * D.s_S ^ (d - 1) := by ring

/-- **L5 Zero Case `A_1 = 0` (`i - 2 ∈ S`, `m * s_last + V * u^2 = Q * s_S * u`):**
Proves `x ≤ 4 * d * Q^d * s_S^(d+1) ∨ x ≤ 2 * i^2 * Q^(d-1) * s_S^d`. -/
private lemma L5_zero_A1 {n i j d : ℕ} {S : Finset ℕ}
    (D : L3Data n i j d S)
    (hd2 : 2 ≤ d) (h2d : 2 * d = i) (hS_sub : S ⊆ Finset.range i) (hS_card : S.card = d)
    (h0 : 0 ∉ S)
    (hno_mu1 : ∀ b : ℕ, 1 ≤ b → b ^ (d - 1) ∣ (i - 1).factorial → ¬ (i - 1) ∣ (1 + b) * b ^ (d - 1))
    (hx_bern2 : 2 * (i - 1) ^ 2 ≤ D.x)
    (hA1 : (D.m * D.s_last : ℤ) - (D.Q * D.s_S * D.u : ℤ) + (D.V * D.u ^ 2 : ℤ) = 0) :
    D.x ≤ 4 * d * D.Q ^ d * D.s_S ^ (d + 1) ∨ D.x ≤ 2 * i ^ 2 * D.Q ^ (d - 1) * D.s_S ^ d := by
  have hx_pos : 0 < D.x := lt_of_lt_of_le (by decide) D.hx_ge
  have hsum_nat : D.m * D.s_last + D.U * D.u = D.Q * D.s_S * D.u := by
    have hZ : (D.m : ℤ) * (D.s_last : ℤ) + (D.U : ℤ) * (D.u : ℤ) = (D.Q : ℤ) * (D.s_S : ℤ) * (D.u : ℤ) := by
      have hUZ : (D.U : ℤ) = (D.V : ℤ) * (D.u : ℤ) := by exact_mod_cast D.hU_mul
      rw [hUZ]; linarith
    exact_mod_cast hZ
  have hU_lt_Qs : D.U < D.Q * D.s_S := by
    have hms_pos : 0 < D.m * D.s_last := Nat.mul_pos D.hm_pos D.hs_last_pos
    have : D.U * D.u < (D.Q * D.s_S) * D.u := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  set ΔQ := D.Q * D.s_S - D.U
  have hΔQ_pos : 1 ≤ ΔQ := by omega
  have hms_eq : D.m * D.s_last = ΔQ * D.u := by
    have : ΔQ * D.u + D.U * D.u = D.Q * D.s_S * D.u := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hU_lt_Qs)]
    omega
  have hU_nm : D.U * (n - (i - 1)) = ΔQ * D.x ^ 2 + D.Q * D.s_S * D.x := by
    have h1 : D.u * (D.U * (n - (i - 1))) = D.u * (ΔQ * D.x ^ 2 + D.Q * D.s_S * D.x) := by
      calc D.u * (D.U * (n - (i - 1)))
          = D.V * D.u ^ 2 * (n - (i - 1)) := by rw [D.hU_mul]; ring
        _ = D.m * D.s_last * D.x ^ 2 + D.Q * D.s_S * D.u * D.x := D.hquad
        _ = (ΔQ * D.u) * D.x ^ 2 + D.Q * D.s_S * D.u * D.x := by rw [hms_eq]
        _ = D.u * (ΔQ * D.x ^ 2 + D.Q * D.s_S * D.x) := by ring
    exact Nat.eq_of_mul_eq_mul_left D.hu_pos h1
  -- Master identity for A_1 = 0
  have hMaster : ∏ t ∈ S, (ΔQ * D.x ^ 2 + D.Q * D.s_S * D.x + D.U * (i - 1 - t)) =
      D.s_S * D.U ^ (d - 1) * ∏ a ∈ Finset.range i, (D.x + a) := by
    have hLHS : ∏ t ∈ S, (ΔQ * D.x ^ 2 + D.Q * D.s_S * D.x + D.U * (i - 1 - t)) =
        D.U ^ d * ∏ t ∈ S, (n - t) := by
      have hpow : D.U ^ d = ∏ _t ∈ S, D.U := by rw [Finset.prod_const, hS_card]
      rw [hpow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro t ht
      have hti : t < i := Finset.mem_range.mp (hS_sub ht)
      have hnt : n - t = (n - (i - 1)) + (i - 1 - t) := by
        have hpos_prod : 0 < D.U * (n - (i - 1)) := by
          rw [hU_nm]
          exact Nat.add_pos_left (Nat.mul_pos hΔQ_pos (Nat.pow_pos hx_pos)) _
        have h1 : i - 1 ≤ n := by
          by_contra hlt
          have hsub0 : n - (i - 1) = 0 := by omega
          rw [hsub0, mul_zero] at hpos_prod
          exact Nat.lt_irrefl 0 hpos_prod
        omega
      rw [hnt, mul_add D.U, hU_nm]
    rw [hLHS]
    have hUd : D.U ^ d = D.U ^ (d - 1) * D.U := (pow_pred_mul_self (by omega)).symm
    calc D.U ^ d * ∏ t ∈ S, (n - t)
        = D.U ^ (d - 1) * (D.U * ∏ t ∈ S, (n - t)) := by rw [hUd]; ring
      _ = D.U ^ (d - 1) * (D.s_S * ∏ a ∈ Finset.range i, (D.x + a)) := by rw [D.heq_E]
      _ = D.s_S * D.U ^ (d - 1) * ∏ a ∈ Finset.range i, (D.x + a) := by ring
  -- Non-vanishing: ΔQ^d ≠ s_S * U^(d-1)
  have hne_mu : ΔQ ^ d ≠ D.s_S * D.U ^ (d - 1) := by
    intro hEq
    set g := Nat.gcd ΔQ D.U
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hΔQ_pos
    set a := ΔQ / g
    set b := D.U / g
    have ha_mul : g * a = ΔQ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hb_mul : g * b = D.U := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
    have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0a => by
      rw [h0a, mul_zero] at ha_mul; exact Nat.ne_of_gt hΔQ_pos ha_mul.symm
    have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun h0b => by
      rw [h0b, mul_zero] at hb_mul; exact Nat.ne_of_gt D.hU_pos hb_mul.symm
    have hg_eq : g * a ^ d = D.s_S * b ^ (d - 1) := by
      have hgd : g ^ d = g ^ (d - 1) * g := (pow_pred_mul_self (by omega)).symm
      have h1 : g ^ (d - 1) * (g * a ^ d) = g ^ (d - 1) * (D.s_S * b ^ (d - 1)) := by
        calc g ^ (d - 1) * (g * a ^ d) = (g * a) ^ d := by rw [mul_pow, hgd]; ring
          _ = ΔQ ^ d := by rw [ha_mul]
          _ = D.s_S * D.U ^ (d - 1) := hEq
          _ = D.s_S * (g * b) ^ (d - 1) := by rw [hb_mul]
          _ = g ^ (d - 1) * (D.s_S * b ^ (d - 1)) := by rw [mul_pow]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos) h1
    have hQ_eq : D.Q * a ^ d = (a + b) * b ^ (d - 1) := by
      have hQs_ab : D.Q * D.s_S = g * (a + b) := by
        rw [mul_add, ha_mul, hb_mul]
        exact (Nat.sub_add_cancel (le_of_lt hU_lt_Qs)).symm
      have h1 : D.s_S * (D.Q * a ^ d) = D.s_S * ((a + b) * b ^ (d - 1)) := by
        calc D.s_S * (D.Q * a ^ d) = (D.Q * D.s_S) * a ^ d := by ring
          _ = g * (a + b) * a ^ d := by rw [hQs_ab]
          _ = (g * a ^ d) * (a + b) := by ring
          _ = (D.s_S * b ^ (d - 1)) * (a + b) := by rw [hg_eq]
          _ = D.s_S * ((a + b) * b ^ (d - 1)) := by ring
      exact Nat.eq_of_mul_eq_mul_left D.hs_S_pos h1
    have hcop_ad : Nat.Coprime (a ^ d) ((a + b) * b ^ (d - 1)) := by
      have h1 : Nat.Coprime a (a + b) := Nat.coprime_self_add_right.mpr hcop_ab
      have h2 : Nat.Coprime a (b ^ (d - 1)) := hcop_ab.pow_right (d - 1)
      exact (h1.mul_right h2).pow_left d
    have ha_pow_dvd : a ^ d ∣ (a + b) * b ^ (d - 1) := ⟨D.Q, by rw [← hQ_eq, mul_comm]⟩
    have ha_pow_eq1 : a ^ d = 1 := by
      have := Nat.dvd_gcd (dvd_refl (a ^ d)) ha_pow_dvd
      rw [hcop_ad.gcd_eq_one] at this
      exact Nat.eq_one_of_dvd_one this
    have ha_eq1 : a = 1 := by
      by_contra hne1
      have ha2 : 2 ≤ a := by omega
      have : 2 ^ d ≤ a ^ d := Nat.pow_le_pow_left ha2 d
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [ha_eq1, one_pow, mul_one] at hQ_eq
    have hb_dvd_fact : b ^ (d - 1) ∣ (i - 1).factorial :=
      dvd_trans ⟨1 + b, by rw [hQ_eq, mul_comm]⟩ D.hQ_dvd_fact
    have him1_dvd : (i - 1) ∣ (1 + b) * b ^ (d - 1) := hQ_eq ▸ D.hQ_im1_dvd
    exact hno_mu1 b hb_pos hb_dvd_fact him1_dvd
  -- Split on x < 4 * d * Q * s_S vs 4 * d * Q * s_S ≤ x
  by_cases hx_small : D.x < 4 * d * D.Q * D.s_S
  · left
    have hQpow : D.Q ≤ D.Q ^ d := by
      calc D.Q = D.Q ^ 1 := (pow_one _).symm
        _ ≤ D.Q ^ d := Nat.pow_le_pow_right D.hQ_pos (by omega)
    have hspow : D.s_S ≤ D.s_S ^ (d + 1) := by
      calc D.s_S = D.s_S ^ 1 := (pow_one _).symm
        _ ≤ D.s_S ^ (d + 1) := Nat.pow_le_pow_right D.hs_S_pos (by omega)
    calc D.x ≤ 4 * d * D.Q * D.s_S := le_of_lt hx_small
      _ = 4 * d * (D.Q * D.s_S) := by ring
      _ ≤ 4 * d * (D.Q ^ d * D.s_S ^ (d + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hQpow hspow)
      _ = 4 * d * D.Q ^ d * D.s_S ^ (d + 1) := by ring
  · push Not at hx_small
    rcases lt_or_gt_of_ne hne_mu with hlt | hgt
    · -- μ < 1: ΔQ^d + 1 ≤ s_S * U^(d-1)
      left
      have hLHS_le : ∏ t ∈ S, (ΔQ * D.x ^ 2 + D.Q * D.s_S * D.x + D.U * (i - 1 - t)) ≤
          ΔQ ^ d * D.x ^ d * (D.x + 2 * D.Q * D.s_S) ^ d := by
        calc ∏ t ∈ S, (ΔQ * D.x ^ 2 + D.Q * D.s_S * D.x + D.U * (i - 1 - t))
            ≤ ∏ _t ∈ S, (ΔQ * D.x * (D.x + 2 * D.Q * D.s_S)) := by
              apply Finset.prod_le_prod
              intro t ht
              have hne0 : t ≠ 0 := fun hEq => h0 (hEq ▸ ht)
              have hd_le_x : i - 1 - t ≤ D.x := by
                have h1 : i - 2 ≤ 2 * (i - 1) ^ 2 := by
                  calc i - 2 ≤ i - 1 := by omega
                    _ ≤ (i - 1) * (i - 1) := Nat.le_mul_self (i - 1)
                    _ ≤ 2 * (i - 1) ^ 2 := by rw [sq]; omega
                omega
              have hU_term : D.U * (i - 1 - t) ≤ D.Q * D.s_S * D.x :=
                Nat.mul_le_mul (le_of_lt hU_lt_Qs) hd_le_x
              have h2Qs : 2 * D.Q * D.s_S * D.x ≤ ΔQ * D.x * (2 * D.Q * D.s_S) := by
                calc 2 * D.Q * D.s_S * D.x = 1 * (D.x * (2 * D.Q * D.s_S)) := by ring
                  _ ≤ ΔQ * (D.x * (2 * D.Q * D.s_S)) := Nat.mul_le_mul_right _ hΔQ_pos
                  _ = ΔQ * D.x * (2 * D.Q * D.s_S) := by ring
              calc ΔQ * D.x ^ 2 + D.Q * D.s_S * D.x + D.U * (i - 1 - t)
                  ≤ ΔQ * D.x ^ 2 + D.Q * D.s_S * D.x + D.Q * D.s_S * D.x :=
                    Nat.add_le_add_left hU_term _
                _ = ΔQ * D.x ^ 2 + 2 * D.Q * D.s_S * D.x := by ring
                _ ≤ ΔQ * D.x ^ 2 + ΔQ * D.x * (2 * D.Q * D.s_S) := Nat.add_le_add_left h2Qs _
                _ = ΔQ * D.x * (D.x + 2 * D.Q * D.s_S) := by ring
          _ = (ΔQ * D.x * (D.x + 2 * D.Q * D.s_S)) ^ d := by rw [Finset.prod_const, hS_card]
          _ = ΔQ ^ d * D.x ^ d * (D.x + 2 * D.Q * D.s_S) ^ d := by rw [mul_pow, mul_pow]
      have hstep : D.s_S * D.U ^ (d - 1) * D.x ^ d ≤ ΔQ ^ d * (D.x + 2 * D.Q * D.s_S) ^ d := by
        have hRHS_ge : D.s_S * D.U ^ (d - 1) * D.x ^ (2 * d) ≤
            D.s_S * D.U ^ (d - 1) * ∏ a ∈ Finset.range i, (D.x + a) := by
          rw [h2d]; exact Nat.mul_le_mul_left _ (prod_add_range_ge_pow D.x i)
        have h1 : D.x ^ d * (D.s_S * D.U ^ (d - 1) * D.x ^ d) ≤
            D.x ^ d * (ΔQ ^ d * (D.x + 2 * D.Q * D.s_S) ^ d) := by
          calc D.x ^ d * (D.s_S * D.U ^ (d - 1) * D.x ^ d)
              = D.s_S * D.U ^ (d - 1) * (D.x ^ d * D.x ^ d) := by ring
            _ = D.s_S * D.U ^ (d - 1) * D.x ^ (2 * d) := by
                rw [← pow_add, show d + d = 2 * d by omega]
            _ ≤ D.s_S * D.U ^ (d - 1) * ∏ a ∈ Finset.range i, (D.x + a) := hRHS_ge
            _ = ∏ t ∈ S, (ΔQ * D.x ^ 2 + D.Q * D.s_S * D.x + D.U * (i - 1 - t)) := hMaster.symm
            _ ≤ ΔQ ^ d * D.x ^ d * (D.x + 2 * D.Q * D.s_S) ^ d := hLHS_le
            _ = D.x ^ d * (ΔQ ^ d * (D.x + 2 * D.Q * D.s_S) ^ d) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hx_pos)
      have hbern_arg : 2 * d * (2 * D.Q * D.s_S) ≤ D.x := by
        have h4 : 2 * d * (2 * D.Q * D.s_S) = 4 * d * D.Q * D.s_S := by ring
        rw [h4]; exact hx_small
      have hbern := bernoulli_pow_le (k := d) (x := D.x) (y := 2 * D.Q * D.s_S) (by omega) hbern_arg
      have hlin : D.s_S * D.U ^ (d - 1) * D.x ≤ ΔQ ^ d * (D.x + 4 * d * D.Q * D.s_S) := by
        have hxd : D.x ^ d = D.x ^ (d - 1) * D.x := (pow_pred_mul_self (by omega)).symm
        have h1 : D.x ^ (d - 1) * (D.s_S * D.U ^ (d - 1) * D.x) ≤
            D.x ^ (d - 1) * (ΔQ ^ d * (D.x + 4 * d * D.Q * D.s_S)) := by
          calc D.x ^ (d - 1) * (D.s_S * D.U ^ (d - 1) * D.x)
              = D.s_S * D.U ^ (d - 1) * D.x ^ d := by rw [hxd]; ring
            _ ≤ ΔQ ^ d * (D.x + 2 * D.Q * D.s_S) ^ d := hstep
            _ ≤ ΔQ ^ d * (D.x ^ (d - 1) * (D.x + 2 * d * (2 * D.Q * D.s_S))) :=
                Nat.mul_le_mul_left _ hbern
            _ = D.x ^ (d - 1) * (ΔQ ^ d * (D.x + 4 * d * D.Q * D.s_S)) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hx_pos)
      have hx_le : D.x ≤ (4 * d * D.Q * D.s_S) * ΔQ ^ d := by
        have hgap : ΔQ ^ d + 1 ≤ D.s_S * D.U ^ (d - 1) := hlt
        exact le_of_succ_mul_le_mul_add (le_trans (Nat.mul_le_mul_right D.x hgap) hlin)
      have hΔQ_le : ΔQ ^ d ≤ D.Q ^ (d - 1) * D.s_S ^ d := by
        calc ΔQ ^ d ≤ D.s_S * D.U ^ (d - 1) := le_of_lt hlt
          _ ≤ D.s_S * (D.Q * D.s_S) ^ (d - 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hU_lt_Qs) (d - 1))
          _ = D.Q ^ (d - 1) * (D.s_S * D.s_S ^ (d - 1)) := by rw [mul_pow]; ring
          _ = D.Q ^ (d - 1) * D.s_S ^ d := by rw [self_mul_pow_pred (by omega)]
      calc D.x ≤ (4 * d * D.Q * D.s_S) * ΔQ ^ d := hx_le
        _ ≤ (4 * d * D.Q * D.s_S) * (D.Q ^ (d - 1) * D.s_S ^ d) := Nat.mul_le_mul_left _ hΔQ_le
        _ = 4 * d * (D.Q * D.Q ^ (d - 1)) * (D.s_S * D.s_S ^ d) := by ring
        _ = 4 * d * D.Q ^ d * D.s_S ^ (d + 1) := by
            rw [self_mul_pow_pred (by omega), show D.s_S * D.s_S ^ d = D.s_S ^ (d + 1) by
              rw [pow_succ, mul_comm]]
    · -- μ > 1: s_S * U^(d-1) + 1 ≤ ΔQ^d
      right
      have hLHS_ge : ΔQ ^ d * D.x ^ (2 * d) ≤
          ∏ t ∈ S, (ΔQ * D.x ^ 2 + D.Q * D.s_S * D.x + D.U * (i - 1 - t)) := by
        calc ΔQ ^ d * D.x ^ (2 * d)
            = (ΔQ * D.x ^ 2) ^ d := by rw [mul_pow, ← pow_mul]
          _ = ∏ _t ∈ S, (ΔQ * D.x ^ 2) := by rw [Finset.prod_const, hS_card]
          _ ≤ ∏ t ∈ S, (ΔQ * D.x ^ 2 + D.Q * D.s_S * D.x + D.U * (i - 1 - t)) := by
              apply Finset.prod_le_prod
              intro t _
              exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      have hstep : ΔQ ^ d * D.x ^ (i - 1) ≤ D.s_S * D.U ^ (d - 1) * (D.x + (i - 1)) ^ (i - 1) := by
        have hx2d : D.x ^ (2 * d) = D.x * D.x ^ (i - 1) := by
          rw [h2d]; exact (self_mul_pow_pred (by omega)).symm
        have h1 : D.x * (ΔQ ^ d * D.x ^ (i - 1)) ≤
            D.x * (D.s_S * D.U ^ (d - 1) * (D.x + (i - 1)) ^ (i - 1)) := by
          calc D.x * (ΔQ ^ d * D.x ^ (i - 1))
              = ΔQ ^ d * D.x ^ (2 * d) := by rw [hx2d]; ring
            _ ≤ ∏ t ∈ S, (ΔQ * D.x ^ 2 + D.Q * D.s_S * D.x + D.U * (i - 1 - t)) := hLHS_ge
            _ = D.s_S * D.U ^ (d - 1) * ∏ a ∈ Finset.range i, (D.x + a) := hMaster
            _ ≤ D.s_S * D.U ^ (d - 1) * (D.x * (D.x + (i - 1)) ^ (i - 1)) :=
                Nat.mul_le_mul_left _ (prod_add_range_le_mul_pow (by omega))
            _ = D.x * (D.s_S * D.U ^ (d - 1) * (D.x + (i - 1)) ^ (i - 1)) := by ring
        exact Nat.le_of_mul_le_mul_left h1 hx_pos
      have hbern_arg : 2 * (i - 1) * (i - 1) ≤ D.x := by
        have : 2 * (i - 1) * (i - 1) = 2 * (i - 1) ^ 2 := by ring
        rw [this]; exact hx_bern2
      have hbern := bernoulli_pow_le (k := i - 1) (x := D.x) (y := i - 1) (by omega) hbern_arg
      have hlin : ΔQ ^ d * D.x ≤ D.s_S * D.U ^ (d - 1) * (D.x + 2 * (i - 1) ^ 2) := by
        have hxi : D.x ^ (i - 1) = D.x ^ (i - 2) * D.x := by
          have := pow_pred_mul_self (a := D.x) (k := i - 1) (by omega)
          have hsub : i - 1 - 1 = i - 2 := by omega
          rw [hsub] at this; exact this.symm
        have h1 : D.x ^ (i - 2) * (ΔQ ^ d * D.x) ≤
            D.x ^ (i - 2) * (D.s_S * D.U ^ (d - 1) * (D.x + 2 * (i - 1) ^ 2)) := by
          calc D.x ^ (i - 2) * (ΔQ ^ d * D.x)
              = ΔQ ^ d * D.x ^ (i - 1) := by rw [hxi]; ring
            _ ≤ D.s_S * D.U ^ (d - 1) * (D.x + (i - 1)) ^ (i - 1) := hstep
            _ ≤ D.s_S * D.U ^ (d - 1) * (D.x ^ (i - 2) * (D.x + 2 * (i - 1) ^ 2)) := by
                have hEq : 2 * (i - 1) * (i - 1) = 2 * (i - 1) ^ 2 := by ring
                have hsub : i - 1 - 1 = i - 2 := by omega
                rw [hEq, hsub] at hbern
                exact Nat.mul_le_mul_left _ hbern
            _ = D.x ^ (i - 2) * (D.s_S * D.U ^ (d - 1) * (D.x + 2 * (i - 1) ^ 2)) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hx_pos)
      have hx_le : D.x ≤ 2 * (i - 1) ^ 2 * (D.s_S * D.U ^ (d - 1)) := by
        have hgap : D.s_S * D.U ^ (d - 1) + 1 ≤ ΔQ ^ d := hgt
        exact le_of_succ_mul_le_mul_add (le_trans (Nat.mul_le_mul_right D.x hgap) hlin)
      have h2i2 : 2 * (i - 1) ^ 2 ≤ 2 * i ^ 2 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.sub_le i 1) 2)
      have hsU : D.s_S * D.U ^ (d - 1) ≤ D.Q ^ (d - 1) * D.s_S ^ d := by
        calc D.s_S * D.U ^ (d - 1)
            ≤ D.s_S * (D.Q * D.s_S) ^ (d - 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hU_lt_Qs) (d - 1))
          _ = D.Q ^ (d - 1) * (D.s_S * D.s_S ^ (d - 1)) := by rw [mul_pow]; ring
          _ = D.Q ^ (d - 1) * D.s_S ^ d := by rw [self_mul_pow_pred (by omega)]
      calc D.x ≤ 2 * (i - 1) ^ 2 * (D.s_S * D.U ^ (d - 1)) := hx_le
        _ ≤ 2 * i ^ 2 * (D.Q ^ (d - 1) * D.s_S ^ d) := Nat.mul_le_mul h2i2 hsU
        _ = 2 * i ^ 2 * D.Q ^ (d - 1) * D.s_S ^ d := by ring

/-! ### Lemma L5 at `i = 6`: `n ^ 11 < 33 ^ 11 * j ^ 21` -/

private lemma L5_i6_fall_thresh {j : ℕ} (hj : 200 ≤ j) :
    (6 - 1).factorial * j ^ (6 - 2) < ∏ r ∈ Finset.range (6 - 1), (j - r) := by
  have hfact5 : (6 - 1).factorial = 120 := by decide
  rw [hfact5, show 6 - 2 = 4 by decide]
  have hge := prod_sub_range_ge_mul_pow (j := j) (i := 6) (by decide)
  have hratio : 196 * j ≤ 200 * (j - 4) := by omega
  have h1 : 200 ^ 4 * (120 * j ^ 4) < 200 ^ 4 * (j * (j - 4) ^ 4) := by
    have hj4_pos : 0 < j ^ 4 := Nat.pow_pos (by omega)
    calc 200 ^ 4 * (120 * j ^ 4)
        = (120 * 200 ^ 3) * (200 * j ^ 4) := by ring
      _ < 196 ^ 4 * (200 * j ^ 4) := Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.mul_pos (by decide) hj4_pos)
      _ ≤ 196 ^ 4 * (j * j ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj)
      _ = j * (196 * j) ^ 4 := by ring
      _ ≤ j * (200 * (j - 4)) ^ 4 := Nat.mul_le_mul_left j (Nat.pow_le_pow_left hratio 4)
      _ = 200 ^ 4 * (j * (j - 4) ^ 4) := by ring
  exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left h1) (by simpa using hge)

private lemma L5_i6_prod_thresh {j : ℕ} (hj : 200 ≤ j) :
    ∏ a ∈ Finset.range 6, (j - (6 - 1) + a) < 2 * (j - (6 - 1)) ^ 6 := by
  set x := j - 5
  have hx : 195 ≤ x := by omega
  change ∏ a ∈ Finset.range 6, (x + a) < 2 * x ^ 6
  have hle := prod_add_range_le_mul_pow (x := x) (i := 6) (by decide)
  have hratio : 195 * (x + 5) ≤ 200 * x := by omega
  have h1 : 195 ^ 5 * (x * (x + 5) ^ 5) < 195 ^ 5 * (2 * x ^ 6) := by
    have hx6_pos : 0 < x ^ 6 := Nat.pow_pos (by omega)
    calc 195 ^ 5 * (x * (x + 5) ^ 5)
        = x * (195 * (x + 5)) ^ 5 := by ring
      _ ≤ x * (200 * x) ^ 5 := Nat.mul_le_mul_left x (Nat.pow_le_pow_left hratio 5)
      _ = 200 ^ 5 * x ^ 6 := by ring
      _ < (2 * 195 ^ 5) * x ^ 6 := Nat.mul_lt_mul_of_pos_right (by norm_num) hx6_pos
      _ = 195 ^ 5 * (2 * x ^ 6) := by ring
  exact lt_of_le_of_lt (by simpa using hle) (Nat.lt_of_mul_lt_mul_left h1)

/-- **Lemma L5 (`i = 6`):** Any counterexample at `i = 6` satisfies `n ^ 11 < 33 ^ 11 * j ^ 21`. -/
public theorem L5_case_i6 {n j : ℕ} (h : IsCounterexample n 6 j) : n ^ 11 < 33 ^ 11 * j ^ 21 := by
  have hij : 6 < j := h.2.1
  have hjn : j ≤ n / 2 := h.2.2.1
  have hn_lt_j2 : n < j ^ 2 := counterexample_lt_sq h
  by_cases hj200 : j < 200
  · calc n ^ 11 < (j ^ 2) ^ 11 := Nat.pow_lt_pow_left hn_lt_j2 (by decide)
      _ = j * j ^ 21 := by ring
      _ < 33 ^ 11 * j ^ 21 := Nat.mul_lt_mul_of_pos_right (by norm_num; omega) (Nat.pow_pos (by omega))
  · push Not at hj200
    have hn400 : 400 ≤ n := by omega
    have hcomp6 : ¬ Nat.Prime 6 := by decide
    have hfact5 : (6 - 1).factorial = 120 := by decide
    obtain ⟨S, hS_sub, hS_card, hs_dvd⟩ := L2_smooth_allocation (n := n) (i := 6)
      (by decide) (by decide) (by omega)
    by_cases h0 : 0 ∈ S
    · have hlin : n ≤ 120 * j := by
        have := L2_bound_zero_mem h hcomp6 hS_sub h0 hs_dvd
        rwa [hfact5] at this
      have hj10 : 200 ^ 10 ≤ j ^ 10 := Nat.pow_le_pow_left hj200 10
      have hj11_pos : 0 < j ^ 11 := Nat.pow_pos (by omega)
      calc n ^ 11 ≤ (120 * j) ^ 11 := Nat.pow_le_pow_left hlin 11
        _ = 120 ^ 11 * j ^ 11 := by ring
        _ < (33 ^ 11 * 200 ^ 10) * j ^ 11 := Nat.mul_lt_mul_of_pos_right (by norm_num) hj11_pos
        _ ≤ (33 ^ 11 * j ^ 10) * j ^ 11 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj10)
        _ = 33 ^ 11 * j ^ 21 := by ring
    · by_cases h5 : 5 ∈ S
      · obtain ⟨D⟩ := L3_build h hcomp6 (d := 3) (by decide) (by decide) hS_sub hS_card h0 h5
          hs_dvd (L5_i6_fall_thresh hj200) (L5_i6_prod_thresh hj200)
        have hQ_max : D.Q ≤ 60 := by
          have := D.hQ_le
          have hval : (6 - 1).factorial / (3 - 1).factorial = 60 := by decide
          rwa [hval] at this
        have hs_max : D.s_S ≤ 120 := by
          have := D.hs_S_dvd; rw [hfact5] at this; exact Nat.le_of_dvd (by decide) this
        have hx195 : 195 ≤ D.x := by rw [D.hx_eq]; omega
        have hx_lt_j : D.x < j := by rw [D.hx_eq]; omega
        by_cases hA0 : (D.m : ℤ) - (D.Q * D.s_Sp * D.u : ℤ) = 0
        · -- Zero case A_0 = 0
          have h11_10 : (D.x + (6 - 1)) * (D.x + 1) * 10 < 11 * D.x ^ 2 := by
            have hr1 : 195 * (D.x + 5) ≤ 200 * D.x := by omega
            have hr2 : 195 * (D.x + 1) ≤ 196 * D.x := by omega
            have h1 : 195 ^ 2 * ((D.x + 5) * (D.x + 1) * 10) < 195 ^ 2 * (11 * D.x ^ 2) := by
              have hx2_pos : 0 < D.x ^ 2 := Nat.pow_pos (by omega)
              calc 195 ^ 2 * ((D.x + 5) * (D.x + 1) * 10)
                  = (195 * (D.x + 5)) * (195 * (D.x + 1)) * 10 := by ring
                _ ≤ (200 * D.x) * (196 * D.x) * 10 :=
                    Nat.mul_le_mul_right 10 (Nat.mul_le_mul hr1 hr2)
                _ = (200 * 196 * 10) * D.x ^ 2 := by ring
                _ < (195 ^ 2 * 11) * D.x ^ 2 := Nat.mul_lt_mul_of_pos_right (by norm_num) hx2_pos
                _ = 195 ^ 2 * (11 * D.x ^ 2) := by ring
            exact Nat.lt_of_mul_lt_mul_left h1
          have hA0_lt := L5_zero_A0 D (by decide) (by decide) hS_sub hS_card h0 (by omega)
            (by decide) (by decide) h11_10 (by omega) (by omega) hA0
          have hj_lt : j < 33 ^ 11 := by
            have h1 : 10 ^ 3 * j < 10 ^ 3 * 33 ^ 11 := by
              have hQ3 : D.Q ^ 3 ≤ 60 ^ 3 := Nat.pow_le_pow_left hQ_max 3
              have hs2 : D.s_S ^ 2 ≤ 120 ^ 2 := Nat.pow_le_pow_left hs_max 2
              have h2 : 10 ^ 3 * D.x < 2 * 6 ^ 2 * 11 ^ 3 * 60 ^ 3 * 120 ^ 2 := by
                calc 10 ^ 3 * D.x < 2 * 6 ^ 2 * 11 ^ 3 * D.Q ^ 3 * D.s_S ^ 2 := hA0_lt
                  _ ≤ 2 * 6 ^ 2 * 11 ^ 3 * 60 ^ 3 * 120 ^ 2 :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ3) hs2
              have hj_eq : j = D.x + 5 := by rw [D.hx_eq]; omega
              rw [hj_eq]
              omega
            exact Nat.lt_of_mul_lt_mul_left h1
          calc n ^ 11 < (j ^ 2) ^ 11 := Nat.pow_lt_pow_left hn_lt_j2 (by decide)
            _ = j * j ^ 21 := by ring
            _ < 33 ^ 11 * j ^ 21 := Nat.mul_lt_mul_of_pos_right hj_lt (Nat.pow_pos (by omega))
        · by_cases hA1 : ∃ (_ : 4 ∈ S),
              (D.m * D.s_last : ℤ) - (D.Q * D.s_S * D.u : ℤ) + (D.V * D.u ^ 2 : ℤ) = 0
          · -- Zero case A_1 = 0
            rcases hA1 with ⟨_, hA1_eq⟩
            have hno_mu1 : ∀ b : ℕ, 1 ≤ b → b ^ 2 ∣ (6 - 1).factorial → ¬ 5 ∣ (1 + b) * b ^ 2 := by
              intro b hb1 hbdvd
              rw [hfact5] at hbdvd
              have hb_lt11 : b < 11 := by
                by_contra hge
                push Not at hge
                have h121 : 121 ≤ b ^ 2 := by
                  calc 121 = 11 ^ 2 := by norm_num
                    _ ≤ b ^ 2 := Nat.pow_le_pow_left hge 2
                have hle : b ^ 2 ≤ 120 := Nat.le_of_dvd (by decide) hbdvd
                omega
              have hdec : ∀ m ∈ Finset.range 11, 1 ≤ m → m ^ 2 ∣ 120 → ¬ 5 ∣ (1 + m) * m ^ 2 := by decide
              exact hdec b (Finset.mem_range.mpr hb_lt11) hb1 hbdvd
            have hA1_le := L5_zero_A1 D (by decide) (by decide) hS_sub hS_card h0 hno_mu1
              (by omega) hA1_eq
            have hj_lt : j < 33 ^ 11 := by
              have hj_eq : j = D.x + 5 := by rw [D.hx_eq]; omega
              rcases hA1_le with h1 | h2
              · have hQ3 : D.Q ^ 3 ≤ 60 ^ 3 := Nat.pow_le_pow_left hQ_max 3
                have hs4 : D.s_S ^ 4 ≤ 120 ^ 4 := Nat.pow_le_pow_left hs_max 4
                have hx_ub : D.x ≤ 4 * 3 * 60 ^ 3 * 120 ^ 4 :=
                  le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ3) hs4)
                omega
              · have hQ2 : D.Q ^ 2 ≤ 60 ^ 2 := Nat.pow_le_pow_left hQ_max 2
                have hs3 : D.s_S ^ 3 ≤ 120 ^ 3 := Nat.pow_le_pow_left hs_max 3
                have hx_ub : D.x ≤ 2 * 6 ^ 2 * 60 ^ 2 * 120 ^ 3 :=
                  le_trans h2 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ2) hs3)
                omega
            calc n ^ 11 < (j ^ 2) ^ 11 := Nat.pow_lt_pow_left hn_lt_j2 (by decide)
              _ = j * j ^ 21 := by ring
              _ < 33 ^ 11 * j ^ 21 := Nat.mul_lt_mul_of_pos_right hj_lt (Nat.pow_pos (by omega))
          · -- Generic case
            have hA1_ne : 6 - 2 ∈ S →
                (D.m * D.s_last : ℤ) - (D.Q * D.s_S * D.u : ℤ) + (D.V * D.u ^ 2 : ℤ) ≠ 0 := by
              intro hmem heq; exact hA1 ⟨hmem, heq⟩
            have hgen := L5_generic (M_int := 7) (Q_max := 60) (s_max := 120) D (by decide)
              hQ_max hs_max (by norm_num) hA0 hA1_ne
            dsimp only at hgen
            have hconst : (2 * 120 : ℕ) ^ 11 * ((1 + (7 + 60 * 120)) * (7 + 60 * 120)) ^ 3 < 32 ^ 33 := by
              norm_num
            have hn5_33 : (n - 5) ^ 33 < 32 ^ 33 * D.x ^ 63 := by
              have hx63_pos : 0 < D.x ^ 63 := Nat.pow_pos (by omega)
              calc (n - 5) ^ 33
                  < (2 * 120) ^ 11 * ((1 + (7 + 60 * 120)) * (7 + 60 * 120)) ^ 3 * D.x ^ 63 := hgen
                _ < 32 ^ 33 * D.x ^ 63 := Nat.mul_lt_mul_of_pos_right hconst hx63_pos
            have hratio : 32 * n ≤ 33 * (n - 5) := by omega
            have h33_lt : 32 ^ 33 * n ^ 33 < 32 ^ 33 * (33 ^ 11 * j ^ 21) ^ 3 := by
              have hx63_le : D.x ^ 63 ≤ j ^ 63 := Nat.pow_le_pow_left (le_of_lt hx_lt_j) 63
              calc 32 ^ 33 * n ^ 33
                  = (32 * n) ^ 33 := by ring
                _ ≤ (33 * (n - 5)) ^ 33 := Nat.pow_le_pow_left hratio 33
                _ = 33 ^ 33 * (n - 5) ^ 33 := by ring
                _ < 33 ^ 33 * (32 ^ 33 * D.x ^ 63) := Nat.mul_lt_mul_of_pos_left hn5_33 (by positivity)
                _ ≤ 33 ^ 33 * (32 ^ 33 * j ^ 63) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx63_le)
                _ = 32 ^ 33 * (33 ^ 11 * j ^ 21) ^ 3 := by ring
            have hn33 : (n ^ 11) ^ 3 < (33 ^ 11 * j ^ 21) ^ 3 := by
              have := Nat.lt_of_mul_lt_mul_left h33_lt
              simpa only [← pow_mul] using this
            exact (Nat.pow_lt_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp hn33
      · -- 5 ∉ S: (n - 5)^3 < 120 * j^5
        have hcb : (n - 5) ^ 3 < 120 * j ^ 5 := by
          have := L2_bound_last_not_mem h hcomp6 (d := 3) (by decide) hS_sub hS_card h5 hs_dvd
          rwa [hfact5] at this
        have hratio : 395 * n ≤ 400 * (n - 5) := by omega
        have h33_lt : 395 ^ 33 * n ^ 33 < 395 ^ 33 * (33 ^ 11 * j ^ 21) ^ 3 := by
          have hj8 : 200 ^ 8 ≤ j ^ 8 := Nat.pow_le_pow_left hj200 8
          have hj55_pos : 0 < j ^ 55 := Nat.pow_pos (by omega)
          calc 395 ^ 33 * n ^ 33
              = ((395 * n) ^ 3) ^ 11 := by ring
            _ ≤ ((400 * (n - 5)) ^ 3) ^ 11 :=
                Nat.pow_le_pow_left (Nat.pow_le_pow_left hratio 3) 11
            _ = 400 ^ 33 * ((n - 5) ^ 3) ^ 11 := by ring
            _ < 400 ^ 33 * (120 * j ^ 5) ^ 11 :=
                Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hcb (by decide)) (by positivity)
            _ = (400 ^ 33 * 120 ^ 11) * j ^ 55 := by ring
            _ < (395 ^ 33 * 33 ^ 33 * 200 ^ 8) * j ^ 55 :=
                Nat.mul_lt_mul_of_pos_right (by norm_num) hj55_pos
            _ ≤ (395 ^ 33 * 33 ^ 33 * j ^ 8) * j ^ 55 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj8)
            _ = 395 ^ 33 * (33 ^ 11 * j ^ 21) ^ 3 := by ring
        have hn33 : (n ^ 11) ^ 3 < (33 ^ 11 * j ^ 21) ^ 3 := by
          have := Nat.lt_of_mul_lt_mul_left h33_lt
          simpa only [← pow_mul] using this
        exact (Nat.pow_lt_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp hn33

/-! ### Lemma L5 at `i = 8`: `n ^ 15 < 125 ^ 15 * j ^ 29` -/

private lemma L5_i8_fall_thresh {j : ℕ} (hj : 6000 ≤ j) :
    (8 - 1).factorial * j ^ (8 - 2) < ∏ r ∈ Finset.range (8 - 1), (j - r) := by
  have hfact7 : (8 - 1).factorial = 5040 := by decide
  rw [hfact7, show 8 - 2 = 6 by decide]
  have hge := prod_sub_range_ge_mul_pow (j := j) (i := 8) (by decide)
  have hratio : 5994 * j ≤ 6000 * (j - 6) := by omega
  have h1 : 6000 ^ 6 * (5040 * j ^ 6) < 6000 ^ 6 * (j * (j - 6) ^ 6) := by
    have hj6_pos : 0 < j ^ 6 := Nat.pow_pos (by omega)
    calc 6000 ^ 6 * (5040 * j ^ 6)
        = (5040 * 6000 ^ 5) * (6000 * j ^ 6) := by ring
      _ < 5994 ^ 6 * (6000 * j ^ 6) :=
          Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.mul_pos (by decide) hj6_pos)
      _ ≤ 5994 ^ 6 * (j * j ^ 6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj)
      _ = j * (5994 * j) ^ 6 := by ring
      _ ≤ j * (6000 * (j - 6)) ^ 6 := Nat.mul_le_mul_left j (Nat.pow_le_pow_left hratio 6)
      _ = 6000 ^ 6 * (j * (j - 6) ^ 6) := by ring
  exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left h1) (by simpa using hge)

private lemma L5_i8_prod_thresh {j : ℕ} (hj : 6000 ≤ j) :
    ∏ a ∈ Finset.range 8, (j - (8 - 1) + a) < 2 * (j - (8 - 1)) ^ 8 := by
  set x := j - 7
  have hx : 5993 ≤ x := by omega
  change ∏ a ∈ Finset.range 8, (x + a) < 2 * x ^ 8
  have hle := prod_add_range_le_mul_pow (x := x) (i := 8) (by decide)
  have hratio : 5993 * (x + 7) ≤ 6000 * x := by omega
  have h1 : 5993 ^ 7 * (x * (x + 7) ^ 7) < 5993 ^ 7 * (2 * x ^ 8) := by
    have hx8_pos : 0 < x ^ 8 := Nat.pow_pos (by omega)
    calc 5993 ^ 7 * (x * (x + 7) ^ 7)
        = x * (5993 * (x + 7)) ^ 7 := by ring
      _ ≤ x * (6000 * x) ^ 7 := Nat.mul_le_mul_left x (Nat.pow_le_pow_left hratio 7)
      _ = 6000 ^ 7 * x ^ 8 := by ring
      _ < (2 * 5993 ^ 7) * x ^ 8 := Nat.mul_lt_mul_of_pos_right (by norm_num) hx8_pos
      _ = 5993 ^ 7 * (2 * x ^ 8) := by ring
  exact lt_of_le_of_lt (by simpa using hle) (Nat.lt_of_mul_lt_mul_left h1)

/-- **Lemma L5 (`i = 8`):** Any counterexample at `i = 8` satisfies `n ^ 15 < 125 ^ 15 * j ^ 29`. -/
public theorem L5_case_i8 {n j : ℕ} (h : IsCounterexample n 8 j) : n ^ 15 < 125 ^ 15 * j ^ 29 := by
  have hij : 8 < j := h.2.1
  have hjn : j ≤ n / 2 := h.2.2.1
  have hn_lt_j2 : n < j ^ 2 := counterexample_lt_sq h
  by_cases hj6000 : j < 6000
  · calc n ^ 15 < (j ^ 2) ^ 15 := Nat.pow_lt_pow_left hn_lt_j2 (by decide)
      _ = j * j ^ 29 := by ring
      _ < 125 ^ 15 * j ^ 29 := Nat.mul_lt_mul_of_pos_right (by norm_num; omega) (Nat.pow_pos (by omega))
  · push Not at hj6000
    have hn12000 : 12000 ≤ n := by omega
    have hcomp8 : ¬ Nat.Prime 8 := by decide
    have hfact7 : (8 - 1).factorial = 5040 := by decide
    obtain ⟨S, hS_sub, hS_card, hs_dvd⟩ := L2_smooth_allocation (n := n) (i := 8)
      (by decide) (by decide) (by omega)
    by_cases h0 : 0 ∈ S
    · have hlin : n ≤ 5040 * j := by
        have := L2_bound_zero_mem h hcomp8 hS_sub h0 hs_dvd
        rwa [hfact7] at this
      have hj14 : 6000 ^ 14 ≤ j ^ 14 := Nat.pow_le_pow_left hj6000 14
      have hj15_pos : 0 < j ^ 15 := Nat.pow_pos (by omega)
      calc n ^ 15 ≤ (5040 * j) ^ 15 := Nat.pow_le_pow_left hlin 15
        _ = 5040 ^ 15 * j ^ 15 := by ring
        _ < (125 ^ 15 * 6000 ^ 14) * j ^ 15 := Nat.mul_lt_mul_of_pos_right (by norm_num) hj15_pos
        _ ≤ (125 ^ 15 * j ^ 14) * j ^ 15 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj14)
        _ = 125 ^ 15 * j ^ 29 := by ring
    · by_cases h7 : 7 ∈ S
      · obtain ⟨D⟩ := L3_build h hcomp8 (d := 4) (by decide) (by decide) hS_sub hS_card h0 h7
          hs_dvd (L5_i8_fall_thresh hj6000) (L5_i8_prod_thresh hj6000)
        have hQ_max : D.Q ≤ 840 := by
          have := D.hQ_le
          have hval : (8 - 1).factorial / (4 - 1).factorial = 840 := by decide
          rwa [hval] at this
        have hs_max : D.s_S ≤ 5040 := by
          have := D.hs_S_dvd; rw [hfact7] at this; exact Nat.le_of_dvd (by decide) this
        have hx5993 : 5993 ≤ D.x := by rw [D.hx_eq]; omega
        have hx_lt_j : D.x < j := by rw [D.hx_eq]; omega
        by_cases hA0 : (D.m : ℤ) - (D.Q * D.s_Sp * D.u : ℤ) = 0
        · -- Zero case A_0 = 0
          have h11_10 : (D.x + (8 - 1)) * (D.x + 1) * 10 < 11 * D.x ^ 2 := by
            have hr1 : 5993 * (D.x + 7) ≤ 6000 * D.x := by omega
            have hr2 : 5993 * (D.x + 1) ≤ 5994 * D.x := by omega
            have h1 : 5993 ^ 2 * ((D.x + 7) * (D.x + 1) * 10) < 5993 ^ 2 * (11 * D.x ^ 2) := by
              have hx2_pos : 0 < D.x ^ 2 := Nat.pow_pos (by omega)
              calc 5993 ^ 2 * ((D.x + 7) * (D.x + 1) * 10)
                  = (5993 * (D.x + 7)) * (5993 * (D.x + 1)) * 10 := by ring
                _ ≤ (6000 * D.x) * (5994 * D.x) * 10 :=
                    Nat.mul_le_mul_right 10 (Nat.mul_le_mul hr1 hr2)
                _ = (6000 * 5994 * 10) * D.x ^ 2 := by ring
                _ < (5993 ^ 2 * 11) * D.x ^ 2 := Nat.mul_lt_mul_of_pos_right (by norm_num) hx2_pos
                _ = 5993 ^ 2 * (11 * D.x ^ 2) := by ring
            exact Nat.lt_of_mul_lt_mul_left h1
          have hA0_lt := L5_zero_A0 D (by decide) (by decide) hS_sub hS_card h0 (by omega)
            (by decide) (by decide) h11_10 (by omega) (by omega) hA0
          have hj_lt : j < 125 ^ 15 := by
            have h1 : 10 ^ 4 * j < 10 ^ 4 * 125 ^ 15 := by
              have hQ4 : D.Q ^ 4 ≤ 840 ^ 4 := Nat.pow_le_pow_left hQ_max 4
              have hs3 : D.s_S ^ 3 ≤ 5040 ^ 3 := Nat.pow_le_pow_left hs_max 3
              have h2 : 10 ^ 4 * D.x < 2 * 8 ^ 2 * 11 ^ 4 * 840 ^ 4 * 5040 ^ 3 := by
                calc 10 ^ 4 * D.x < 2 * 8 ^ 2 * 11 ^ 4 * D.Q ^ 4 * D.s_S ^ 3 := hA0_lt
                  _ ≤ 2 * 8 ^ 2 * 11 ^ 4 * 840 ^ 4 * 5040 ^ 3 :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ4) hs3
              have hj_eq : j = D.x + 7 := by rw [D.hx_eq]; omega
              rw [hj_eq]
              omega
            exact Nat.lt_of_mul_lt_mul_left h1
          calc n ^ 15 < (j ^ 2) ^ 15 := Nat.pow_lt_pow_left hn_lt_j2 (by decide)
            _ = j * j ^ 29 := by ring
            _ < 125 ^ 15 * j ^ 29 := Nat.mul_lt_mul_of_pos_right hj_lt (Nat.pow_pos (by omega))
        · by_cases hA1 : ∃ (_ : 6 ∈ S),
              (D.m * D.s_last : ℤ) - (D.Q * D.s_S * D.u : ℤ) + (D.V * D.u ^ 2 : ℤ) = 0
          · -- Zero case A_1 = 0
            rcases hA1 with ⟨_, hA1_eq⟩
            have hno_mu1 : ∀ b : ℕ, 1 ≤ b → b ^ 3 ∣ (8 - 1).factorial → ¬ 7 ∣ (1 + b) * b ^ 3 := by
              intro b hb1 hbdvd
              rw [hfact7] at hbdvd
              have hb_lt18 : b < 18 := by
                by_contra hge
                push Not at hge
                have h5832 : 5832 ≤ b ^ 3 := by
                  calc 5832 = 18 ^ 3 := by norm_num
                    _ ≤ b ^ 3 := Nat.pow_le_pow_left hge 3
                have hle : b ^ 3 ≤ 5040 := Nat.le_of_dvd (by decide) hbdvd
                omega
              have hdec : ∀ m ∈ Finset.range 18, 1 ≤ m → m ^ 3 ∣ 5040 → ¬ 7 ∣ (1 + m) * m ^ 3 := by decide
              exact hdec b (Finset.mem_range.mpr hb_lt18) hb1 hbdvd
            have hA1_le := L5_zero_A1 D (by decide) (by decide) hS_sub hS_card h0 hno_mu1
              (by omega) hA1_eq
            have hj_lt : j < 125 ^ 15 := by
              have hj_eq : j = D.x + 7 := by rw [D.hx_eq]; omega
              rcases hA1_le with h1 | h2
              · have hQ4 : D.Q ^ 4 ≤ 840 ^ 4 := Nat.pow_le_pow_left hQ_max 4
                have hs5 : D.s_S ^ 5 ≤ 5040 ^ 5 := Nat.pow_le_pow_left hs_max 5
                have hx_ub : D.x ≤ 4 * 4 * 840 ^ 4 * 5040 ^ 5 :=
                  le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ4) hs5)
                omega
              · have hQ3 : D.Q ^ 3 ≤ 840 ^ 3 := Nat.pow_le_pow_left hQ_max 3
                have hs4 : D.s_S ^ 4 ≤ 5040 ^ 4 := Nat.pow_le_pow_left hs_max 4
                have hx_ub : D.x ≤ 2 * 8 ^ 2 * 840 ^ 3 * 5040 ^ 4 :=
                  le_trans h2 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ3) hs4)
                omega
            calc n ^ 15 < (j ^ 2) ^ 15 := Nat.pow_lt_pow_left hn_lt_j2 (by decide)
              _ = j * j ^ 29 := by ring
              _ < 125 ^ 15 * j ^ 29 := Nat.mul_lt_mul_of_pos_right hj_lt (Nat.pow_pos (by omega))
          · -- Generic case
            have hA1_ne : 8 - 2 ∈ S →
                (D.m * D.s_last : ℤ) - (D.Q * D.s_S * D.u : ℤ) + (D.V * D.u ^ 2 : ℤ) ≠ 0 := by
              intro hmem heq; exact hA1 ⟨hmem, heq⟩
            have hgen := L5_generic (M_int := 11) (Q_max := 840) (s_max := 5040) D (by decide)
              hQ_max hs_max (by norm_num) hA0 hA1_ne
            dsimp only at hgen
            have hconst : (2 * 5040 : ℕ) ^ 15 * ((1 + (11 + 840 * 5040)) * (11 + 840 * 5040)) ^ 4 <
                124 ^ 60 := by
              norm_num
            have hn7_60 : (n - 7) ^ 60 < 124 ^ 60 * D.x ^ 116 := by
              have hx116_pos : 0 < D.x ^ 116 := Nat.pow_pos (by omega)
              calc (n - 7) ^ 60
                  < (2 * 5040) ^ 15 * ((1 + (11 + 840 * 5040)) * (11 + 840 * 5040)) ^ 4 * D.x ^ 116 := hgen
                _ < 124 ^ 60 * D.x ^ 116 := Nat.mul_lt_mul_of_pos_right hconst hx116_pos
            have hratio : 124 * n ≤ 125 * (n - 7) := by omega
            have h60_lt : 124 ^ 60 * n ^ 60 < 124 ^ 60 * (125 ^ 15 * j ^ 29) ^ 4 := by
              have hx116_le : D.x ^ 116 ≤ j ^ 116 := Nat.pow_le_pow_left (le_of_lt hx_lt_j) 116
              calc 124 ^ 60 * n ^ 60
                  = (124 * n) ^ 60 := by ring
                _ ≤ (125 * (n - 7)) ^ 60 := Nat.pow_le_pow_left hratio 60
                _ = 125 ^ 60 * (n - 7) ^ 60 := by ring
                _ < 125 ^ 60 * (124 ^ 60 * D.x ^ 116) := Nat.mul_lt_mul_of_pos_left hn7_60 (by positivity)
                _ ≤ 125 ^ 60 * (124 ^ 60 * j ^ 116) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx116_le)
                _ = 124 ^ 60 * (125 ^ 15 * j ^ 29) ^ 4 := by ring
            have hn60 : (n ^ 15) ^ 4 < (125 ^ 15 * j ^ 29) ^ 4 := by
              have := Nat.lt_of_mul_lt_mul_left h60_lt
              simpa only [← pow_mul] using this
            exact (Nat.pow_lt_pow_iff_left (by decide : (4 : ℕ) ≠ 0)).mp hn60
      · -- 7 ∉ S: (n - 7)^4 < 5040 * j^7
        have hq : (n - 7) ^ 4 < 5040 * j ^ 7 := by
          have := L2_bound_last_not_mem h hcomp8 (d := 4) (by decide) hS_sub hS_card h7 hs_dvd
          rwa [hfact7] at this
        have hratio : 11993 * n ≤ 12000 * (n - 7) := by omega
        have h60_lt : 11993 ^ 60 * n ^ 60 < 11993 ^ 60 * (125 ^ 15 * j ^ 29) ^ 4 := by
          have hj11 : 6000 ^ 11 ≤ j ^ 11 := Nat.pow_le_pow_left hj6000 11
          have hj105_pos : 0 < j ^ 105 := Nat.pow_pos (by omega)
          calc 11993 ^ 60 * n ^ 60
              = ((11993 * n) ^ 4) ^ 15 := by ring
            _ ≤ ((12000 * (n - 7)) ^ 4) ^ 15 :=
                Nat.pow_le_pow_left (Nat.pow_le_pow_left hratio 4) 15
            _ = 12000 ^ 60 * ((n - 7) ^ 4) ^ 15 := by ring
            _ < 12000 ^ 60 * (5040 * j ^ 7) ^ 15 :=
                Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq (by decide)) (by positivity)
            _ = (12000 ^ 60 * 5040 ^ 15) * j ^ 105 := by ring
            _ < (11993 ^ 60 * 125 ^ 60 * 6000 ^ 11) * j ^ 105 :=
                Nat.mul_lt_mul_of_pos_right (by norm_num) hj105_pos
            _ ≤ (11993 ^ 60 * 125 ^ 60 * j ^ 11) * j ^ 105 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj11)
            _ = 11993 ^ 60 * (125 ^ 15 * j ^ 29) ^ 4 := by ring
        have hn60 : (n ^ 15) ^ 4 < (125 ^ 15 * j ^ 29) ^ 4 := by
          have := Nat.lt_of_mul_lt_mul_left h60_lt
          simpa only [← pow_mul] using this
        exact (Nat.pow_lt_pow_iff_left (by decide : (4 : ℕ) ≠ 0)).mp hn60

/-! ## Section: Main.lean -/

/-- Global sub-quadratic counterexample bound:
every counterexample `(n, i, j)` to Erdős Problem #699 satisfies `n ^ 15 < 125 ^ 15 * j ^ 29`. -/
public theorem counterexample_pow_15_lt {n i j : ℕ} (h : IsCounterexample n i j) :
    n ^ 15 < 125 ^ 15 * j ^ 29 := by
  have hj_pos : 1 ≤ j := by rcases h with ⟨hi1, hij, _, _⟩; omega
  by_cases h4 : i = 4
  · subst h4
    have h6 := L4_case_i4 h
    have h30 : (n ^ 15) ^ 2 < (125 ^ 15 * j ^ 29) ^ 2 := by
      have hj3 : 1 ≤ j ^ 3 := Nat.one_le_pow 3 j hj_pos
      have hj55_pos : 0 < j ^ 55 := Nat.pow_pos hj_pos
      calc (n ^ 15) ^ 2 = (n ^ 6) ^ 5 := by ring
        _ < (10 ^ 6 * j ^ 11) ^ 5 := Nat.pow_lt_pow_left h6 (by decide)
        _ = 10 ^ 30 * j ^ 55 := by ring
        _ < 125 ^ 30 * j ^ 55 := Nat.mul_lt_mul_of_pos_right (by norm_num) hj55_pos
        _ = 125 ^ 30 * (1 * j ^ 55) := by ring
        _ ≤ 125 ^ 30 * (j ^ 3 * j ^ 55) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj3)
        _ = (125 ^ 15 * j ^ 29) ^ 2 := by ring
    exact (Nat.pow_lt_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp h30
  · by_cases h6 : i = 6
    · subst h6
      have h11 := L5_case_i6 h
      have h165 : (n ^ 15) ^ 11 < (125 ^ 15 * j ^ 29) ^ 11 := by
        have hj4 : 1 ≤ j ^ 4 := Nat.one_le_pow 4 j hj_pos
        have hj315_pos : 0 < (j ^ 21) ^ 15 := Nat.pow_pos (Nat.pow_pos hj_pos)
        have h33_lt : (33 ^ 11) ^ 15 < (125 ^ 11) ^ 15 :=
          Nat.pow_lt_pow_left (Nat.pow_lt_pow_left (by decide : 33 < 125) (by decide)) (by decide)
        have hLHS_eq : (n ^ 15) ^ 11 = (n ^ 11) ^ 15 := by rw [← pow_mul, ← pow_mul]
        have hRHS_eq : (125 ^ 11) ^ 15 * (j ^ 4 * (j ^ 21) ^ 15) = (125 ^ 15 * j ^ 29) ^ 11 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        calc (n ^ 15) ^ 11 = (n ^ 11) ^ 15 := hLHS_eq
          _ < (33 ^ 11 * j ^ 21) ^ 15 := Nat.pow_lt_pow_left h11 (by decide)
          _ = (33 ^ 11) ^ 15 * (j ^ 21) ^ 15 := mul_pow _ _ _
          _ < (125 ^ 11) ^ 15 * (j ^ 21) ^ 15 := Nat.mul_lt_mul_of_pos_right h33_lt hj315_pos
          _ = (125 ^ 11) ^ 15 * (1 * (j ^ 21) ^ 15) := by rw [one_mul]
          _ ≤ (125 ^ 11) ^ 15 * (j ^ 4 * (j ^ 21) ^ 15) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj4)
          _ = (125 ^ 15 * j ^ 29) ^ 11 := hRHS_eq
      exact (Nat.pow_lt_pow_iff_left (by decide : (11 : ℕ) ≠ 0)).mp h165
    · by_cases h8 : i = 8
      · subst h8
        exact L5_case_i8 h
      · have h5 := L1_outside_4_6_8 h h4 h6 h8
        have hj2 : 1 ≤ j ^ 2 := Nat.one_le_pow 2 j hj_pos
        have hj27_pos : 0 < j ^ 27 := Nat.pow_pos hj_pos
        calc n ^ 15 = (n ^ 5) ^ 3 := by ring
          _ < (j ^ 9) ^ 3 := Nat.pow_lt_pow_left h5 (by decide)
          _ = 1 * (1 * j ^ 27) := by ring
          _ ≤ 125 ^ 15 * (j ^ 2 * j ^ 27) :=
              Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_right _ hj2)
          _ = 125 ^ 15 * j ^ 29 := by ring

/-- **Erdős Problem #699 — Global Unconditional Sub-Quadratic Exponent (`n^15 < 125^15 * j^29`):**
For all `1 ≤ i < j ≤ n / 2` with `125 ^ 15 * j ^ 29 ≤ n ^ 15`, there exists a prime `p ≥ i`
dividing `Nat.gcd (Nat.choose n i) (Nat.choose n j)`. -/
public theorem erdos_699_of_pow_29_lt :
    ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → 125 ^ 15 * j ^ 29 ≤ n ^ 15 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  intro n i j hi1 hij hjn hpow
  by_contra hno
  push Not at hno
  have hlt : n ^ 15 < 125 ^ 15 * j ^ 29 := counterexample_pow_15_lt ⟨hi1, hij, hjn, hno⟩
  omega

end Erdos699Track1
