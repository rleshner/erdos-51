import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

/-!
# Least preimages of Euler's totient · companion to Erdős problem 51

Author: Robert Leshner

Lean development and verification assisted by OpenAI Codex.
This file checks selected results in the accompanying paper using only Mathlib.
It can be run with `lake env lean Erdos51Progress.lean` from the project
root with Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. Every computed certificate is
discharged by the Lean kernel.

## Reading guide

* `erdos51_iff_unbounded_least_preimages` and `not_erdos51_iff_universal_cap`
  identify the two possible answers precisely.
* `erdos_51_of_unbounded_half_gain_chain` and
  `erdos_51_of_unbounded_weighted_prime_mass` give two sufficient conditions for
  an affirmative answer, each with an explicit unboundedness hypothesis.
* `least_preimage_bound_mod_four` and `sharp_three_halves` prove the optimal
  bound on targets congruent to 2 modulo 4. `single_prime_family` identifies
  every preimage on an explicit repeated-prime family.
* `bound_of_first_height_bound` reduces a universal cap to the first attained
  dyadic row. `firstHeight_least_after_removing_block` and
  `ordinary_supplier_descent` give exact descent steps there.
* `fixed_smoothness_of_universal_cap` gives a necessary prime-supply condition.
  `four_on_powers_of_210_iff` proves both directions for a single diagonal.
* `two_block_fiber`, `totient_eq_128_iff`, and `two_block_least` certify the
  highlighted finite example, including all nine preimages and their minimum.

The counting estimates over growing residual targets and the proposed uniform
weight bound are discussed in the paper. The conditions in the implications
below remain explicit hypotheses.
-/

namespace Erdos51Progress

open Filter Set

/-- The affirmative statement of Erdős problem 51, written without importing
a declaration of the open problem. -/
def Erdos51Statement : Prop :=
  ∃ A : Set ℕ, ∃ n : A → ℕ,
    A.Infinite ∧ (∀ a : A, IsLeast (Nat.totient ⁻¹' {(a : ℕ)}) (n a)) ∧
      Tendsto (fun a : A => (n a : ℝ) / (a : ℝ)) atTop atTop

/-! ## Euler ratios and valuation weights -/

/-- The number of distinct odd prime divisors of n is at most v₂(φ(n)). -/
theorem odd_prime_count_le_totient_v₂ {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.erase 2).card ≤ n.totient.factorization 2 := by
  have hpred (q : ℕ) (hq : q ∈ n.primeFactors) : q - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt
  have hprod : ∏ q ∈ n.primeFactors, (q - 1) ≠ (0 : ℕ) :=
    Finset.prod_ne_zero_iff.mpr hpred
  have hquot : n / (∏ q ∈ n.primeFactors, q) ≠ 0 := by
    intro heq
    exact hn (by simpa [heq] using (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)).symm)
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.factorization_mul hquot hprod,
    Finsupp.add_apply, Nat.factorization_prod_apply hpred]
  calc
    _ = ∑ _q ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ ∑ q ∈ n.primeFactors.erase 2, (q - 1).factorization 2 := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
      exact Nat.prime_two.factorization_pos_of_dvd (hpred q hmem)
        ((Nat.prime_of_mem_primeFactors hmem).even_sub_one hne).two_dvd
    _ ≤ ∑ q ∈ n.primeFactors, (q - 1).factorization 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by simp)
    _ ≤ _ := Nat.le_add_left _ _

/-- The rational factor contributed by a prime to the inverse totient ratio. -/
def primeRatio (q : ℕ) : ℚ := (q : ℚ) / (q - 1 : ℚ)

/-- Express the ratio over the distinct primes dividing the preimage. -/
theorem totient_ratio_eq_product {n : ℕ} (hn : n ≠ 0) :
    (n : ℚ) / n.totient = ∏ q ∈ n.primeFactors, primeRatio q := by
  rw [Nat.totient_eq_mul_prod_factors, div_eq_mul_inv, mul_inv_rev, ← Finset.prod_inv_distrib]
  have hne : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqn : 1 < q := (Nat.prime_of_mem_primeFactors hq).one_lt
  have hq1 : (1 : ℚ) < q := by exact_mod_cast hqn
  dsimp [primeRatio]
  field_simp

/-- For k = v₂(φ(n)), every preimage satisfies n/φ(n) ≤ 2(3/2)^k. -/
theorem preimage_ratio_le_of_totient_v₂ {n : ℕ} (hn : n ≠ 0) :
    (n : ℚ) / n.totient ≤ 2 * (3 / 2 : ℚ) ^ n.totient.factorization 2 := by
  have hodd (q : ℕ) (hq : q ∈ n.primeFactors.erase 2) : 0 ≤ primeRatio q ∧ primeRatio q ≤ 3 / 2 := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    have hge : 3 ≤ q := by have := (Nat.prime_of_mem_primeFactors hmem).two_le; omega
    have hqQ : (3 : ℚ) ≤ q := by exact_mod_cast hge
    have hdenom : 0 < (q : ℚ) - 1 := by linarith
    constructor
    · exact div_nonneg (by positivity) hdenom.le
    · rw [primeRatio, div_le_iff₀ hdenom]
      linarith
  have herase : ∏ q ∈ n.primeFactors.erase 2, primeRatio q ≤
      (3 / 2 : ℚ) ^ (n.primeFactors.erase 2).card := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod (fun q hq => (hodd q hq).1) (fun q hq => (hodd q hq).2)
  rw [totient_ratio_eq_product hn]
  calc
    _ ≤ 2 * (3 / 2 : ℚ) ^ (n.primeFactors.erase 2).card := by
      by_cases htwo : 2 ∈ n.primeFactors
      · rw [← Finset.mul_prod_erase _ primeRatio htwo, show primeRatio 2 = 2 by norm_num [primeRatio]]
        gcongr
      · rw [Finset.erase_eq_of_notMem htwo] at herase ⊢
        have hnonneg : 0 ≤ (3 / 2 : ℚ) ^ n.primeFactors.card := by positivity
        linarith
    _ ≤ _ := by
      gcongr
      · norm_num
      · exact odd_prime_count_le_totient_v₂ hn

/-- Among odd integers at least three, every element has the form 2j + 3,
so an odd integer above all members of s is at least 2|s| + 3. -/
private theorem odd_rank_bound {s : Finset ℕ} {q : ℕ}
    (hs : ∀ x ∈ s, 3 ≤ x ∧ x % 2 = 1) (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (hmax : ∀ x ∈ s, x < q) : 2 * s.card + 3 ≤ q := by
  have hmap : Set.MapsTo (fun x : ℕ => (x - 3) / 2) s (Finset.range ((q - 3) / 2)) := by
    intro x hx
    obtain ⟨hxge, hxodd⟩ := hs x hx
    have hxlt := hmax x hx
    apply Finset.mem_range.mpr
    change (x - 3) / 2 < (q - 3) / 2
    omega
  have hinj : (s : Set ℕ).InjOn (fun x : ℕ => (x - 3) / 2) := by
    intro x hx y hy heq
    obtain ⟨hxge, hxodd⟩ := hs x hx
    obtain ⟨hyge, hyodd⟩ := hs y hy
    dsimp at heq
    omega
  have hcard := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Finset.card_range] at hcard
  omega

private theorem odd_ratio_product_sq (s : Finset ℕ) (hs : ∀ q ∈ s, 3 ≤ q ∧ q % 2 = 1) :
    (∏ q ∈ s, primeRatio q) ^ 2 ≤ 2 * (s.card : ℚ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert q s hmax ih =>
    have hqs : q ∉ s := fun h => (lt_irrefl _) (hmax q h)
    have hs' : ∀ x ∈ s, 3 ≤ x ∧ x % 2 = 1 := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨hq, hqodd⟩ := hs q (Finset.mem_insert_self _ _)
    have hrank : 2 * (s.card : ℚ) + 3 ≤ q := by
      exact_mod_cast odd_rank_bound hs' hq hqodd hmax
    have hdenom : 0 < (q : ℚ) - 1 := by
      have : (3 : ℚ) ≤ q := by exact_mod_cast hq
      linarith
    rw [Finset.prod_insert hqs, mul_pow, Finset.card_insert_of_notMem hqs]
    push_cast
    calc
      _ ≤ (primeRatio q) ^ 2 * (2 * (s.card : ℚ) + 1) :=
        mul_le_mul_of_nonneg_left (ih hs') (sq_nonneg _)
      _ ≤ _ := by
        rw [primeRatio, div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hdenom)]
        nlinarith [mul_nonneg (show 0 ≤ (q : ℚ) by positivity) (sub_nonneg.mpr hrank)]

/-- A polynomial bound valid for every positive n. Write k = v₂(φ(n));
then the square of the ratio n/φ(n) is at most 4(2k+1). -/
theorem preimage_ratio_sq_le_of_totient_v₂ {n : ℕ} (hn : n ≠ 0) :
    ((n : ℚ) / n.totient) ^ 2 ≤ 4 * (2 * (n.totient.factorization 2 : ℚ) + 1) := by
  have hodd (q : ℕ) (hq : q ∈ n.primeFactors.erase 2) : 3 ≤ q ∧ q % 2 = 1 := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    have hp := Nat.prime_of_mem_primeFactors hmem
    exact ⟨by have := hp.two_le; omega, hp.eq_two_or_odd.resolve_left hne⟩
  have hprod := odd_ratio_product_sq (n.primeFactors.erase 2) hodd
  have hcard : ((n.primeFactors.erase 2).card : ℚ) ≤ n.totient.factorization 2 := by
    exact_mod_cast odd_prime_count_le_totient_v₂ hn
  rw [totient_ratio_eq_product hn]
  by_cases htwo : 2 ∈ n.primeFactors
  · rw [← Finset.mul_prod_erase _ primeRatio htwo, show primeRatio 2 = 2 by norm_num [primeRatio],
      mul_pow]
    linarith
  · rw [Finset.erase_eq_of_notMem htwo] at hprod hcard
    linarith [show (0 : ℚ) ≤ n.totient.factorization 2 by positivity]

/-- Comparing the same weighted matrix by rows and by columns rules out an
omission. The weights, demands, supplies and costs are exact rationals. -/
theorem empty_of_weighted_omissions {ι κ : Type*} (rows : Finset ι) (cols : Finset κ)
    (weight demand : ι → ℚ) (entry : ι → κ → ℚ) (cost : κ → ℚ)
    (hw : ∀ i ∈ rows, 0 ≤ weight i) (hd : ∀ i ∈ rows, 0 < demand i)
    (supply : ∀ i ∈ rows, demand i ≤ ∑ j ∈ cols, entry i j)
    (strict : ∀ j ∈ cols, (∑ i ∈ rows, weight i * entry i j) < cost j)
    (budget : (∑ j ∈ cols, cost j) ≤ ∑ i ∈ rows, weight i * demand i) :
    rows = ∅ := by
  by_contra nonempty
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
  have hc : cols.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hle := supply i hi
    simp [he] at hle
    exact (not_lt_of_ge hle) (hd i hi)
  have upper : (∑ i ∈ rows, weight i * demand i) < ∑ j ∈ cols, cost j := calc
    _ ≤ ∑ i ∈ rows, weight i * ∑ j ∈ cols, entry i j :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (supply i hi) (hw i hi)
    _ = ∑ j ∈ cols, ∑ i ∈ rows, weight i * entry i j := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ < _ := Finset.sum_lt_sum_of_nonempty hc strict
  exact (not_lt_of_ge budget) upper

private theorem valuation_zero_of_absent {n p : ℕ} (h : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  exact Finsupp.notMem_support_iff.mp h

/-- At any prime, the valuation of a totient comes from the old power and
from one predecessor for each distinct prime. Erasing 2 loses no predecessor. -/
theorem valuation_totient_odd_predecessors {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    n.totient.factorization p =
      n.factorization p - 1 + ∑ q ∈ n.primeFactors.erase 2, (q-1).factorization p := by
  have hpred (q : ℕ) (hq : q ∈ n.primeFactors) : q - 1 ≠ 0 := by
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    omega
  have nz (q : ℕ) (hq : q ∈ n.primeFactors) : q^(n.factorization q-1)*(q-1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero) (hpred q hq)
  have erase : (∑ q ∈ n.primeFactors, (q-1).factorization p) =
      ∑ q ∈ n.primeFactors.erase 2, (q-1).factorization p := by
    by_cases h : 2 ∈ n.primeFactors
    · simpa using (n.primeFactors.sum_erase_add (fun q => (q-1).factorization p) h).symm
    · rw [Finset.erase_eq_of_notMem h]
  rw [Nat.totient_eq_prod_factorization hn, Finsupp.prod, Nat.support_factorization, Nat.factorization_prod nz, Finsupp.finsetSum_apply]
  calc
    _ = ∑ q ∈ n.primeFactors, ((if q = p then n.factorization q-1 else 0) +
        (q-1).factorization p) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hp := Nat.prime_of_mem_primeFactors hq
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (hpred q hq),
        Finsupp.add_apply, hp.factorization_pow]
      by_cases h : q = p <;> simp [h]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', erase]
      by_cases h : p ∈ n.primeFactors
      · simp [h]
      · simp [h, valuation_zero_of_absent h]

private theorem sum_common_and_difference (A B : Finset ℕ) (f : ℕ → ℕ) :
    (∑ p ∈ A, f p) = (∑ p ∈ A ∩ B, f p) + ∑ p ∈ A \ B, f p := by
  rw [← Finset.sum_union]
  · congr 1
    ext p
    simp
    tauto
  · exact Finset.disjoint_left.mpr fun p hp hp' =>
      (Finset.mem_sdiff.mp hp').2 (Finset.mem_inter.mp hp).2

/-- For an odd candidate with every prime exponent at least two, strict weighted
bounds on all outside predecessors determine the entire positive totient fiber.
The calibration of each rational weight is its two-adic cost divided by its
exponent minus one, expressed without division. -/
theorem totient_fiber_of_omission_weights {n m : ℕ} (hn : n ≠ 0) (hodd : ¬ 2 ∣ n)
    (he : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) (weight : ℕ → ℚ)
    (hw : ∀ p ∈ n.primeFactors, 0 ≤ weight p)
    (calibrate : ∀ p ∈ n.primeFactors,
      weight p * ((n.factorization p - 1 : ℕ) : ℚ) = ((p-1).factorization 2 : ℚ))
    (strict : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ n.primeFactors → q-1 ∣ n.totient →
      (∑ p ∈ n.primeFactors, weight p * ((q-1).factorization p : ℚ)) <
        ((q-1).factorization 2 : ℚ))
    : m.totient = n.totient ↔ m = n ∨ m = 2 * n := by
  classical
  constructor
  · intro same
    have hm : m ≠ 0 := by
      rintro rfl
      have hpos := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
      simp at same
      omega
    let S := n.primeFactors
    let T := m.primeFactors.erase 2
    have hn2 := Nat.factorization_eq_zero_of_not_dvd hodd
    have hs2 : 2 ∉ S := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
    have balance (p : ℕ) :
        (n.factorization p-1) + (∑ q ∈ S \ T, (q-1).factorization p) =
        (m.factorization p-1) + (∑ q ∈ T \ S, (q-1).factorization p) := by
      have h := congrArg (fun a : ℕ => a.factorization p) same.symm
      change n.totient.factorization p = m.totient.factorization p at h
      rw [valuation_totient_odd_predecessors hn, valuation_totient_odd_predecessors hm] at h
      change n.factorization p - 1 + (∑ q ∈ S.erase 2, (q-1).factorization p) =
        m.factorization p - 1 + (∑ q ∈ T, (q-1).factorization p) at h
      rw [Finset.erase_eq_of_notMem hs2, sum_common_and_difference S T,
        sum_common_and_difference T S, Finset.inter_comm T S] at h
      omega
    have row (p : ℕ) (hp : p ∈ S \ T) :
        n.factorization p - 1 ≤ ∑ q ∈ T \ S, (q-1).factorization p := by
      obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hp
      have hm0 : m.factorization p = 0 := valuation_zero_of_absent fun h =>
        ht (Finset.mem_erase.mpr ⟨fun h => hs2 (h ▸ hs), h⟩)
      have hh := balance p
      omega
    have budget : (∑ q ∈ T \ S, (q-1).factorization 2) ≤
        ∑ p ∈ S \ T, (p-1).factorization 2 := by
      have hh := balance 2
      omega
    have empt : S \ T = ∅ := by
      apply empty_of_weighted_omissions (S \ T) (T \ S) weight
        (fun p => ((n.factorization p - 1 : ℕ) : ℚ))
        (fun p q => ((q-1).factorization p : ℚ)) (fun q => ((q-1).factorization 2 : ℚ))
      · exact fun p hp => hw p (Finset.mem_sdiff.mp hp).1
      · intro p hp
        have hh := he p (Finset.mem_sdiff.mp hp).1
        exact_mod_cast (by omega : 0 < n.factorization p - 1)
      · intro p hp
        exact_mod_cast row p hp
      · intro q hq
        obtain ⟨ht, hs⟩ := Finset.mem_sdiff.mp hq
        obtain ⟨h2, hmm⟩ := Finset.mem_erase.mp ht
        have hprime := Nat.prime_of_mem_primeFactors hmm
        have hd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hmm)
        rw [Nat.totient_prime hprime, same] at hd
        refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.sdiff_subset : S \ T ⊆ S) ?_) (strict q hprime h2 hs hd)
        intro p hp _
        exact mul_nonneg (hw p hp) (Nat.cast_nonneg _)
      · rw [Finset.sum_congr rfl (fun p hp => calibrate p (Finset.mem_sdiff.mp hp).1)]
        exact_mod_cast budget
    have empt' : T \ S = ∅ := by
      by_contra hmts
      obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr hmts
      obtain ⟨hneq, hpm⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1
      have hprime := Nat.prime_of_mem_primeFactors hpm
      have predpos : 0 < q-1 := by have := hprime.two_le; omega
      have pe := Nat.prime_two.factorization_pos_of_dvd predpos.ne'
        (even_iff_two_dvd.mp (hprime.even_sub_one hneq))
      have hle := Finset.single_le_sum (f := fun q : ℕ => (q-1).factorization 2)
        (fun _ _ => Nat.zero_le _) hq
      rw [empt, Finset.sum_empty] at budget
      omega
    have same_sets := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp empt)
      (Finset.sdiff_eq_empty_iff_subset.mp empt')
    have truncated (p : ℕ) : n.factorization p-1 = m.factorization p-1 := by
      simpa [empt, empt'] using balance p
    have same_odd (p : ℕ) (hp : p ≠ 2) : m.factorization p = n.factorization p := by
      by_cases hs : p ∈ S
      · have hv := he p hs
        have ht := truncated p
        omega
      · have ht : p ∉ T := same_sets ▸ hs
        rw [valuation_zero_of_absent (n := n) hs, valuation_zero_of_absent (n := m)
          (fun h => ht (Finset.mem_erase.mpr ⟨hp,h⟩))]
    have m2 := truncated 2
    by_cases hm2 : m.factorization 2 = 0
    · exact Or.inl (Nat.eq_of_factorization_eq hm hn fun p => by
        by_cases h : p = 2
        · simp only [h, hm2, hn2]
        · exact same_odd p h)
    · right
      apply Nat.eq_of_factorization_eq hm (mul_ne_zero (by decide) hn)
      intro p
      rw [Nat.factorization_mul (by decide) hn, Finsupp.add_apply,
        Nat.Prime.factorization Nat.prime_two]
      by_cases h : p = 2
      · subst p
        simp only [Finsupp.single_eq_same, hn2, add_zero]
        omega
      · simpa [Finsupp.single_apply, Ne.symm h] using same_odd p h
  · rintro (rfl | rfl)
    · rfl
    · rw [Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)]
      simp

/-- Choose the rational weight of a prime from the candidate's prime exponent
and its predecessor's two-adic cost. -/
def omissionWeight (n p : ℕ) : ℚ :=
  ((p-1).factorization 2 : ℚ) / ((n.factorization p - 1 : ℕ) : ℚ)

/-- The numerical predecessor test implies exactly two preimages, for arbitrary
odd support and arbitrary target exponents at least two. -/
theorem exact_fiber_of_weighted_predecessor_test {n m : ℕ} (hn : n ≠ 0)
    (hodd : ¬ 2 ∣ n) (he : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p)
    (strict : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ n.primeFactors → q-1 ∣ n.totient →
      (∑ p ∈ n.primeFactors, omissionWeight n p * ((q-1).factorization p : ℚ)) <
        ((q-1).factorization 2 : ℚ)) :
    m.totient = n.totient ↔ m = n ∨ m = 2 * n := by
  apply totient_fiber_of_omission_weights hn hodd he (omissionWeight n) _ _ strict
  · intro p _
    unfold omissionWeight
    positivity
  · intro p hp
    have bound := he p hp
    have nz : ((n.factorization p - 1 : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : n.factorization p - 1 ≠ 0)
    exact div_mul_cancel₀ _ nz


/-- An explicitly finite hypothesis, suitable for a divisor certificate. For each
even predecessor where the strict inequality fails, check compositeness. -/
theorem exact_fiber_of_composite_predecessors {n m : ℕ} (hn : n ≠ 0) (hodd : ¬ 2 ∣ n)
    (he : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p)
    (cert : ∀ d ∈ n.totient.divisors, Even d → d + 1 ∉ n.primeFactors →
      (d.factorization 2 : ℚ) ≤ ∑ p ∈ n.primeFactors,
        omissionWeight n p * (d.factorization p : ℚ) → ¬ (d+1).Prime) :
    m.totient = n.totient ↔ m = n ∨ m = 2 * n := by
  apply exact_fiber_of_weighted_predecessor_test hn hodd he
  intro q hq h2 hs hd
  by_contra! hbad
  have qeq : q - 1 + 1 = q := Nat.sub_add_cancel hq.pos
  have hpos := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  exact (cert (q-1) (Nat.mem_divisors.mpr ⟨hd, hpos.ne'⟩) (hq.even_sub_one h2)
    (qeq ▸ hs) hbad) (qeq ▸ hq)

/-- A kernel-checked instance of the finite divisor certificate. -/
theorem exact_fiber_fifty_four_by_weights (m : ℕ) : m.totient = 54 ↔ m = 81 ∨ m = 162 := by
  have h : m.totient = (81 : ℕ).totient ↔ m = 81 ∨ m = 2 * 81 := by
    apply exact_fiber_of_composite_predecessors (by decide) (by decide)
    all_goals decide +kernel
  exact h

/-! ## Conditional criteria for an affirmative answer -/

/-- Least preimages beating every integer multiple give a single infinite set
on which the least ratio tends to infinity. -/
theorem erdos_51_of_unbounded_least_preimages
    (seeds : ∀ k : ℕ, ∃ n : ℕ, n ≠ 0 ∧
      IsLeast (Nat.totient ⁻¹' {n.totient}) n ∧ k * n.totient ≤ n) :
    Erdos51Statement := by
  classical
  choose n hn least growth using seeds
  let value (k : ℕ) := (n k).totient
  let A := Set.range value
  let minimum (a : ℕ) := sInf (Nat.totient ⁻¹' {a})
  have selected (k : ℕ) : minimum (value k) = n k := (least k).csInf_eq
  have pos (k : ℕ) : 0 < value k := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hn k))
  have large (k : ℕ) : k ≤ n k :=
    (Nat.le_mul_of_pos_right k (pos k)).trans (growth k)
  have inf : A.Infinite := by
    intro finite
    obtain ⟨b, bound⟩ := (finite.image minimum).bddAbove
    have hb : minimum (value (b+1)) ≤ b :=
      bound ⟨value (b+1), ⟨b+1, rfl⟩, rfl⟩
    rw [selected] at hb
    exact (Nat.not_succ_le_self b) ((large (b+1)).trans hb)
  let index (a : A) : ℕ := a.property.choose
  have repr (a : A) : value (index a) = (a : ℕ) := a.property.choose_spec
  refine ⟨A, fun a => n (index a), inf, ?_, ?_⟩
  · intro a
    rw [← repr a]
    exact least (index a)
  · have index_top : Tendsto index atTop atTop := by
      refine tendsto_atTop.mpr fun k => ?_
      let bound := (Finset.range k).sup value
      obtain ⟨u, hu, hlt⟩ := not_bddAbove_iff.mp inf.not_bddAbove bound
      have : Nonempty A := ⟨⟨u, hu⟩⟩
      refine eventually_atTop.mpr ⟨⟨u, hu⟩, ?_⟩
      intro a ha
      change u ≤ (a : ℕ) at ha
      by_contra! hk
      have hle : value (index a) ≤ bound := Finset.le_sup (Finset.mem_range.mpr hk)
      rw [repr] at hle
      omega
    refine tendsto_atTop_mono (f := fun a : A => (index a : ℝ)) ?_
      (tendsto_natCast_atTop_atTop.comp index_top)
    intro a
    have hv : 0 < (a : ℕ) := repr a ▸ pos (index a)
    apply (le_div_iff₀ (by exact_mod_cast hv : (0 : ℝ) < (a : ℕ))).mpr
    have h := growth (index a)
    change index a * value (index a) ≤ n (index a) at h
    rw [repr] at h
    exact_mod_cast h

/-- Pointwise unbounded minima and divergence along one infinite set of targets
are equivalent, even when a sequence of witnesses repeats target values. -/
theorem erdos51_iff_unbounded_least_preimages :
    Erdos51Statement ↔ ∀ k : ℕ, ∃ n : ℕ, n ≠ 0 ∧
      IsLeast (Nat.totient ⁻¹' {n.totient}) n ∧ k * n.totient ≤ n := by
  refine ⟨?_, erdos_51_of_unbounded_least_preimages⟩
  rintro ⟨A,f,hA,least,limit⟩ k
  have : Nonempty A := hA.nonempty.to_subtype
  obtain ⟨a,ha⟩ := ((tendsto_atTop.mp limit) ((k : ℝ)+1)).exists
  have hv : (f a).totient = (a : ℕ) := (least a).1
  have hpos : (a : ℕ) ≠ 0 := by
    intro hz
    simp only [hz, Nat.cast_zero, div_zero] at ha
    have hk : 0 ≤ (k : ℝ) := by positivity
    linarith
  have hne : f a ≠ 0 := by
    intro hzero
    apply hpos
    simpa only [hzero, Nat.totient_zero] using hv.symm
  refine ⟨f a, hne, by simpa only [hv] using least a, ?_⟩
  have pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hpos
  have large : (k : ℝ) ≤ (f a : ℝ) / (a : ℝ) := by linarith
  rw [hv]
  exact_mod_cast (le_div_iff₀ pos).mp large

/-- The precise negative statement. The uniform constant may be an integer
and one inexpensive witness suffices for every attained positive target. -/
theorem not_erdos51_iff_universal_cap :
    ¬ Erdos51Statement ↔ ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 →
      ∃ m : ℕ, m.totient = n.totient ∧ m ≤ C * m.totient := by
  constructor
  · intro neg
    have h := mt erdos_51_of_unbounded_least_preimages neg
    push Not at h
    obtain ⟨C,bound⟩ := h
    refine ⟨C, fun n hn => ?_⟩
    let ex : ∃ m : ℕ, m.totient = n.totient := ⟨n,rfl⟩
    let m := Nat.find ex
    have hv : m.totient = n.totient := Nat.find_spec ex
    have hm : m ≠ 0 := by
      intro hz
      exact hn (Nat.totient_eq_zero.mp (by simpa only [hz, Nat.totient_zero] using hv.symm))
    have least : IsLeast (Nat.totient ⁻¹' {m.totient}) m := by
      refine ⟨rfl, fun x hx => ?_⟩
      exact Nat.find_min' ex ((show x.totient = m.totient from hx).trans hv)
    exact ⟨m, hv, (bound m hm least).le⟩
  · rintro ⟨C,cap⟩ yes
    obtain ⟨n,hn,least,large⟩ := erdos51_iff_unbounded_least_preimages.mp yes (C+1)
    obtain ⟨m,hm,small⟩ := cap n hn
    have hle : n ≤ m := least.2 hm
    have pos := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [hm] at small
    rw [Nat.add_mul, Nat.one_mul] at large
    omega

/-- The outstanding existence condition is sufficient for the exact target.
Each candidate is odd and has exponents at least two. -/
theorem erdos_51_of_unbounded_weighted_certificates
    (seeds : ∀ k : ℕ, ∃ n : ℕ, n ≠ 0 ∧ ¬ 2 ∣ n ∧
      (∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ n.primeFactors → q-1 ∣ n.totient →
        (∑ p ∈ n.primeFactors, omissionWeight n p * ((q-1).factorization p : ℚ)) <
          ((q-1).factorization 2 : ℚ)) ∧ k * n.totient ≤ n) :
    Erdos51Statement := by
  apply erdos_51_of_unbounded_least_preimages
  intro k
  obtain ⟨n, hn, ho, he, hs, hk⟩ := seeds k
  refine ⟨n, hn, ⟨rfl, ?_⟩, hk⟩
  intro m hm
  change m.totient = n.totient at hm
  rcases (exact_fiber_of_weighted_predecessor_test hn ho he hs).mp hm with h | h <;> omega

/-- A lower estimate that can be checked directly from the candidate support. -/
theorem reciprocal_mass_le_totient_ratio {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, (1 : ℚ) / p) ≤ (n : ℚ) / n.totient := by
  have lower (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
      1 + (∑ p ∈ s, (1 : ℚ) / p) ≤ ∏ p ∈ s, primeRatio p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have aPrime := hs a (Finset.mem_insert_self a s)
      have hOne : (1 : ℚ) < a := by exact_mod_cast aPrime.one_lt
      have hPos : (0 : ℚ) < a - 1 := by linarith
      have hSum : 0 ≤ ∑ p ∈ s, (1 : ℚ) / p := Finset.sum_nonneg fun _ _ => by positivity
      have factor : primeRatio a = 1 + 1 / (a - 1 : ℚ) := by
        unfold primeRatio
        field_simp
        ring
      have inv : 1 / (a : ℚ) ≤ 1 / (a - 1 : ℚ) := by
        apply one_div_le_one_div_of_le hPos
        linarith
      have small := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
      rw [Finset.sum_insert ha, Finset.prod_insert ha, factor]
      calc
        _ ≤ (1 + 1 / (a - 1 : ℚ)) * (1 + ∑ p ∈ s, (1 : ℚ) / p) := by
          have cross := mul_nonneg (show 0 ≤ 1 / (a - 1 : ℚ) by positivity) hSum
          nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left small (by positivity)
  rw [totient_ratio_eq_product hn]
  have h := lower n.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  linarith

/-- Arbitrarily large reciprocal sums on passing supports suffice for the full question. -/
theorem erdos_51_of_unbounded_weighted_prime_mass
    (seeds : ∀ k : ℕ, ∃ n : ℕ, n ≠ 0 ∧ ¬ 2 ∣ n ∧
      (∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ n.primeFactors → q-1 ∣ n.totient →
        (∑ p ∈ n.primeFactors, omissionWeight n p * ((q-1).factorization p : ℚ)) <
          ((q-1).factorization 2 : ℚ)) ∧
      (k : ℚ) ≤ ∑ p ∈ n.primeFactors, (1 : ℚ) / p) :
    Erdos51Statement := by
  apply erdos_51_of_unbounded_weighted_certificates
  intro k
  obtain ⟨n, hn, ho, he, hs, hk⟩ := seeds k
  refine ⟨n, hn, ho, he, hs, ?_⟩
  have h := hk.trans (reciprocal_mass_le_totient_ratio hn)
  have pos : 0 < n.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hmul := (le_div_iff₀ (by exact_mod_cast pos : (0 : ℚ) < n.totient)).mp h
  exact_mod_cast hmul

/-- A half gain in the minimum increases its ratio by at least half of `1/(p-1)`.
This estimate holds for any positive preimages satisfying the same inequalities. -/
theorem half_gain_ratio_step {n m p : ℕ} (hn : n ≠ 0) (hp : 1 < p)
    (hφ : m.totient = n.totient * (p-1)) (hg : (2*p-1)*n ≤ 2*m) :
    (n : ℚ) / n.totient + ((1 : ℚ) / ((p-1 : ℕ) : ℚ))/2 ≤ (m : ℚ) / m.totient := by
  have ht : (0 : ℚ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hd : (0 : ℚ) < ((p-1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < p-1 by omega)
  have he : 2*p-1 = 2*(p-1)+1 := by omega
  rw [he] at hg
  have gain : (2*((p-1 : ℕ) : ℚ)+1)*n ≤ 2*m := by exact_mod_cast hg
  have base : (n.totient : ℚ) ≤ n := by exact_mod_cast Nat.totient_le n
  rw [hφ, Nat.cast_mul, le_div_iff₀ (mul_pos ht hd)]
  calc
    _ = (n : ℚ)*((p-1 : ℕ) : ℚ) + n.totient/2 := by
      field_simp [ne_of_gt ht, ne_of_gt hd]
    _ ≤ (m : ℚ) := by linarith

/-- A finite prefix bounds the preimage ratio below by one plus half
the reciprocal mass of the labels' predecessors. -/
theorem half_gain_prefix_bound (n p : ℕ → ℕ) (hn : ∀ i, n i ≠ 0)
    (hp : ∀ i, 1 < p i)
    (hφ : ∀ i, (n (i+1)).totient = (n i).totient * (p i-1))
    (hg : ∀ i, (2*p i-1)*n i ≤ 2*n (i+1)) (j : ℕ) :
    1 + (∑ i ∈ Finset.range j, (1 : ℚ) / ((p i-1 : ℕ) : ℚ))/2 ≤
      (n j : ℚ)/(n j).totient := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_div, add_zero]
    have ht : (0 : ℚ) < (n 0).totient := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hn 0))
    apply (le_div_iff₀ ht).mpr
    rw [one_mul]
    exact_mod_cast Nat.totient_le (n 0)
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith [half_gain_ratio_step (hn j) (hp j) (hφ j) (hg j)]

/-- Unbounded reciprocal mass on one chain of least preimages with half gains
implies the exact statement of Erdős problem 51. -/
theorem erdos_51_of_unbounded_half_gain_chain (n p : ℕ → ℕ)
    (hn : ∀ i, n i ≠ 0) (hp : ∀ i, (p i).Prime)
    (least : ∀ i, IsLeast (Nat.totient ⁻¹' {(n i).totient}) (n i))
    (hφ : ∀ i, (n (i+1)).totient = (n i).totient * (p i-1))
    (hg : ∀ i, (2*p i-1)*n i ≤ 2*n (i+1))
    (mass : ∀ K : ℕ, ∃ j, (K : ℚ) ≤ ∑ i ∈ Finset.range j, (1 : ℚ) / ((p i-1 : ℕ) : ℚ)) :
    Erdos51Statement := by
  apply erdos_51_of_unbounded_least_preimages
  intro k
  obtain ⟨j, hj⟩ := mass (2*k)
  refine ⟨n j, hn j, least j, ?_⟩
  push_cast at hj
  have bound := half_gain_prefix_bound n p hn (fun i => (hp i).one_lt) hφ hg j
  have ratio : (k : ℚ) ≤ (n j : ℚ)/(n j).totient := by linarith
  have ht : (0 : ℚ) < (n j).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hn j))
  exact_mod_cast (le_div_iff₀ ht).mp ratio

/-! ## An exact repeated-prime family and the sharp bound at height one -/

private def PrimePowerShape (n : ℕ) : Prop :=
  ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ (n = q ^ e ∨ n = 2 * q ^ e)

private theorem double_shape {a : ℕ} (hcop : Nat.Coprime 2 a) (h : PrimePowerShape a) :
    PrimePowerShape (2 * a) := by
  obtain ⟨q, e, hq, he, h | h⟩ := h
  · exact ⟨q, e, hq, he, Or.inr (by rw [h])⟩
  · exfalso
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hcop) ⟨_, h⟩

private theorem shape_of_totient_mod_four (n : ℕ) :
    n.totient % 4 = 2 → PrimePowerShape n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he => exact fun _ => ⟨p, e, hp, he, Or.inl rfl⟩
  | zero => simp
  | one => simp
  | coprime a b ha hb hcop iha ihb =>
    intro h
    rw [Nat.totient_mul hcop] at h
    by_cases ha2 : a = 2
    · subst a
      exact double_shape hcop (ihb (by simpa using h))
    by_cases hb2 : b = 2
    · subst b
      rw [Nat.mul_comm]
      exact double_shape hcop.symm (iha (by simpa using h))
    obtain ⟨u, hu⟩ := Nat.totient_even (show 2 < a by omega)
    obtain ⟨v, hv⟩ := Nat.totient_even (show 2 < b by omega)
    rw [hu, hv] at h
    have hid : (u+u)*(v+v) = 4*(u*v) := by ring
    rw [hid] at h
    omega


/-- A totient with exactly one factor of two comes from a prime power or twice a prime power. -/
theorem prime_power_or_twice_of_totient_mod_four {n : ℕ} (h : n.totient % 4 = 2) :
    ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ (n = q ^ e ∨ n = 2 * q ^ e) :=
  shape_of_totient_mod_four n h

private theorem shifted_composite {p t : ℕ} (hp : 2 ≤ p) (ht : 0 < t) :
    ¬ (p ^ (6 * t + 1) * (p - 1) + 1).Prime := by
  let d := p * (p - 1) + 1
  have hsub : (p : ZMod d) - 1 = ((p - 1 : ℕ) : ZMod d) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hbase : (p : ZMod d) * (p - 1) + 1 = 0 := by
    rw [hsub]
    exact_mod_cast (CharP.cast_eq_zero (ZMod d) d)
  have hcube : (p : ZMod d) ^ 3 = -1 := by linear_combination (p + 1 : ZMod d) * hbase
  have hsix : (p : ZMod d) ^ 6 = 1 := by rw [show 6 = 3 * 2 by decide, pow_mul, hcube]; norm_num
  apply Nat.not_prime_of_dvd_of_lt (m := d)
  · apply (CharP.cast_eq_zero_iff (ZMod d) d _).mp
    push_cast
    rw [pow_add, pow_mul, hsix, one_pow, pow_one, one_mul, ← hsub]
    exact hbase
  · dsimp [d]; nlinarith [show 0 < p - 1 by omega]
  · have hlt : p < p ^ (6 * t + 1) := by
      simpa only [pow_one] using (Nat.pow_lt_pow_right (show 1 < p by omega) (show 1 < 6 * t + 1 by omega))
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hlt (by omega)) 1

private theorem identify_prime_power {p q k j : ℕ} (hp : p.Prime) (hq : q.Prime) (hk : 0 < k)
    (hcomp : ¬ (p ^ k * (p - 1) + 1).Prime)
    (h : (q ^ (j + 1)).totient = p ^ k * (p - 1)) : q = p ∧ j = k := by
  rw [Nat.totient_prime_pow_succ hq] at h
  have heq : q = p := by
    by_contra hne
    have hpd : p ∣ q ^ j * (q - 1) := by
      rw [h]; exact dvd_mul_of_dvd_left (dvd_pow_self p hk.ne') _
    have hps : p ∣ q - 1 := (hp.dvd_mul.mp hpd).resolve_left fun hf =>
      hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hf)).symm
    have hlt : p < q := by have := Nat.le_of_dvd (show 0 < q - 1 by have := hq.two_le; omega) hps; omega
    cases j with
    | zero =>
      simp at h
      exact hcomp (by have := hq.two_le; rwa [← h, Nat.sub_add_cancel (by omega : 1 ≤ q)])
    | succ j =>
      have hqd : q ∣ p ^ k * (p - 1) := by
        rw [← h]; exact dvd_mul_of_dvd_left (dvd_pow_self q (Nat.succ_ne_zero _)) _
      have hqs : q ∣ p - 1 := (hq.dvd_mul.mp hqd).resolve_left fun hf =>
        hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hf))
      have := Nat.le_of_dvd (show 0 < p - 1 by have := hp.two_le; omega) hqs
      omega
  subst q
  exact ⟨rfl, Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_right (by have := hp.two_le; omega) h)⟩

theorem preimages_of_prime_power_totient {p k n : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hmod : (p ^ k * (p - 1)) % 4 = 2) (hcomp : ¬ (p ^ k * (p - 1) + 1).Prime)
    (h : n.totient = p ^ k * (p - 1)) : n = p ^ (k + 1) ∨ n = 2 * p ^ (k + 1) := by
  obtain ⟨q, e, hq, he, hshape⟩ := shape_of_totient_mod_four n (h ▸ hmod)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rcases hshape with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := identify_prime_power hp hq hk hcomp h
    exact Or.inl rfl
  · rcases hq.eq_two_or_odd with rfl | hodd
    · rw [← pow_succ'] at h ⊢
      obtain ⟨rfl, rfl⟩ := identify_prime_power hp Nat.prime_two hk hcomp h
      exact Or.inl rfl
    · rw [Nat.totient_two_mul_of_odd (Nat.odd_iff.mpr hodd).pow] at h
      obtain ⟨rfl, rfl⟩ := identify_prime_power hp hq hk hcomp h
      exact Or.inr rfl

/-- For primes 3 mod 4, all these totients force the prime `p` into every preimage. -/
theorem single_prime_family {p t n : ℕ} (hp : p.Prime) (hpm : p % 4 = 3) (ht : 0 < t) :
    n.totient = p ^ (6*t+1) * (p-1) ↔ n = p ^ (6*t+2) ∨ n = 2 * p ^ (6*t+2) := by
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  constructor
  · intro h
    apply preimages_of_prime_power_totient hp (by omega) _ (shifted_composite hp.two_le ht) h
    have h1 : p-1 = 4*(p/4)+2 := by omega
    obtain ⟨r, hr⟩ := (show Odd (p ^ (6*t+1)) from hodd.pow)
    rw [h1, hr]
    have hid : (2*r+1)*(4*(p/4)+2) = 4*(2*r*(p/4)+p/4+r)+2 := by ring
    rw [hid]; omega
  · rintro (rfl | rfl)
    · exact Nat.totient_prime_pow_succ hp _
    · rw [Nat.totient_two_mul_of_odd hodd.pow]
      exact Nat.totient_prime_pow_succ hp _

private theorem two_power_of_mod_four {j : ℕ} (h : 2 ^ j % 4 = 2) : 2 ^ j = 2 := by
  rcases j with _ | (_ | j)
  · norm_num at h
  · rfl
  · rw [pow_succ', pow_succ', ← mul_assoc] at h
    omega

/-- On the entire congruence class `a = 2 (mod 4)`, the least-preimage ratio is at most 3/2. -/
theorem least_preimage_bound_mod_four {a n : ℕ} (hla : IsLeast {m : ℕ | m.totient = a} n)
    (hmod : a % 4 = 2) : 2*n ≤ 3*a := by
  have ha : n.totient = a := hla.1
  have hclass := shape_of_totient_mod_four n (ha ▸ hmod)
  obtain ⟨q, e, hq, he, hshape⟩ := hclass
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  by_cases hqt : q = 2
  · subst q
    have hpow : ∃ i : ℕ, a = 2^i := by
      rcases hshape with hn | hn
      · refine ⟨j, ?_⟩; simpa [hn, Nat.totient_prime_pow_succ Nat.prime_two] using ha.symm
      · refine ⟨j+1, ?_⟩; rw [hn, ← pow_succ', Nat.totient_prime_pow_succ Nat.prime_two] at ha
        simpa using ha.symm
    obtain ⟨i,rfl⟩ := hpow
    have htwo := two_power_of_mod_four hmod
    have hn3 : n ≤ 3 := hla.2 (by change Nat.totient 3 = 2^i; rw [htwo]; decide)
    omega
  · have hodd : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hqt)
    have hv : (q ^ (j+1)).totient = a := by
      rcases hshape with hn | hn
      · simpa [hn] using ha
      · simpa [hn, Nat.totient_two_mul_of_odd hodd.pow] using ha
    have hn : n ≤ q ^ (j+1) := hla.2 hv
    rw [Nat.totient_prime_pow_succ hq] at hv
    have hqs : 2*q ≤ 3*(q-1) := by have := hq.two_le; omega
    calc
      2*n ≤ 2*(q ^ (j+1)) := by omega
      _ = (2*q)*q^j := by ring
      _ ≤ (3*(q-1))*q^j := Nat.mul_le_mul_right _ hqs
      _ = 3*a := by rw [← hv]; ring

/-- Equality in the modulo-four bound occurs along an explicit infinite family. -/
theorem sharp_three_halves {t : ℕ} (ht : 0 < t) :
    IsLeast {n : ℕ | n.totient = 3 ^ (6*t+1) * 2} (3 ^ (6*t+2)) ∧
      (3 ^ (6*t+1) * 2) % 4 = 2 ∧ 2 * 3 ^ (6*t+2) = 3 * (3 ^ (6*t+1)*2) := by
  have hf : ∀ n, n.totient = 3 ^ (6*t+1) * 2 ↔ n = 3 ^ (6*t+2) ∨ n = 2*3 ^ (6*t+2) :=
    fun n : ℕ => single_prime_family (n := n) (by decide : Nat.Prime 3) (by decide) ht
  refine ⟨⟨(hf _).mpr (Or.inl rfl), ?_⟩, ?_, ?_⟩
  · intro m hm
    rcases (hf m).mp hm with rfl | rfl <;> omega
  · obtain ⟨r, hr⟩ := (show Odd (3 ^ (6*t+1) : ℕ) from (show Odd (3 : ℕ) by decide).pow)
    rw [hr]; omega
  · rw [show 6*t+2 = (6*t+1)+1 by omega, pow_succ]; ring

/-! ## The first attained dyadic row -/

/-- No strictly lower power of two times the same odd part is attained. -/
def IsFirstHeight (n : ℕ) : Prop :=
  ∀ (k s : ℕ), 0 < k → n.totient ≠ 2^k * s.totient

/-- A least witness on the first attained row of an odd-part column is odd. -/
theorem first_height_least_odd {d h w : ℕ} (hd : Odd d)
    (hfirst : ∀ j < h, ¬ ∃ n : ℕ, n.totient = 2^j * d)
    (hmin : IsLeast {n : ℕ | n.totient = 2^h * d} w) : Odd w := by
  by_contra hodd
  obtain ⟨r, rfl⟩ := (Nat.not_odd_iff_even.mp hodd).two_dvd
  have hw : (2*r).totient = 2^h * d := hmin.1
  rcases Nat.even_or_odd r with he | ho
  · rw [Nat.totient_two_mul_of_even he] at hw
    cases h with
    | zero =>
      simp only [pow_zero, one_mul] at hw
      obtain ⟨t, ht⟩ := hd
      omega
    | succ k =>
      apply hfirst k (by omega)
      refine ⟨r, ?_⟩
      rw [pow_succ', mul_assoc] at hw
      omega
  · rw [Nat.totient_two_mul_of_odd ho] at hw
    have hle : 2*r ≤ r := hmin.2 hw
    obtain ⟨t, ht⟩ := ho
    omega

/-- The lift at every higher row has exactly twice the original ratio. -/
theorem totient_lift_odd_height {d h w : ℕ} (ho : Odd w)
    (hw : w.totient = 2^h * d) (t : ℕ) :
    (2^(t+1) * w).totient = 2^(h+t) * d := by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr ho |>.pow_left _),
    Nat.totient_prime_pow_succ Nat.prime_two, hw, pow_add]
  simp [mul_comm, mul_assoc]

theorem least_later_height_bound {d h w : ℕ} (ho : Odd w)
    (hw : w.totient = 2^h * d) (t n : ℕ)
    (hmin : IsLeast {s : ℕ | s.totient = 2^(h+t) * d} n) :
    n * (2^h*d) ≤ 2*w * (2^(h+t)*d) := by
  calc
    n * (2^h*d) ≤ (2^(t+1)*w) * (2^h*d) :=
      Nat.mul_le_mul_right _ (hmin.2 (totient_lift_odd_height ho hw t))
    _ = 2*w * (2^(h+t)*d) := by rw [pow_add, pow_succ]; ring

/-- Select the first attained height and its least witness in the column of φ(n). -/
theorem exists_first_height_least {n : ℕ} (hn0 : n ≠ 0)
    (hn : IsLeast {s : ℕ | s.totient = n.totient} n) :
    ∃ d h w : ℕ, Odd d ∧ Odd w ∧ IsLeast {s : ℕ | s.totient = 2^h*d} w ∧
      (∀ j < h, ¬ ∃ s : ℕ, s.totient = 2^j*d) ∧
      w.totient ∣ n.totient ∧ n * w.totient ≤ 2*w * n.totient := by
  classical
  obtain ⟨k, d, hd, hk⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.totient_eq_zero.not.mpr hn0)
  have hex : ∃ h : ℕ, ∃ s : ℕ, s.totient = 2^h*d := ⟨k, n, hk⟩
  let h := Nat.find hex
  have hwit : ∃ s : ℕ, s.totient = 2^h*d := Nat.find_spec hex
  let w := Nat.find hwit
  have hh : h ≤ k := Nat.find_min' hex ⟨n, hk⟩
  have hfirst : ∀ j < h, ¬ ∃ s : ℕ, s.totient = 2^j*d :=
    fun _ hj => Nat.find_min hex hj
  have hw : IsLeast {s : ℕ | s.totient = 2^h*d} w :=
    ⟨Nat.find_spec hwit, fun _ hs => Nat.find_min' hwit hs⟩
  have ho := first_height_least_odd hd hfirst hw
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hh
  rw [ht] at hk
  have hw' : w.totient = 2^h*d := hw.1
  refine ⟨d, h, w, hd, ho, hw, hfirst, ?_, ?_⟩
  · rw [hw', hk]
    exact mul_dvd_mul_right (pow_dvd_pow 2 (Nat.le_add_right h t)) d
  · rw [hw', hk]
    rw [hk] at hn
    exact least_later_height_bound ho hw' t n hn

theorem isFirstHeight_iff_no_lower_row {w d h : ℕ} (hd : Odd d)
    (hw : w.totient = 2^h * d) :
    IsFirstHeight w ↔ ∀ j < h, ¬ ∃ s : ℕ, s.totient = 2^j * d := by
  constructor
  · rintro hfirst j hj ⟨s, hs⟩
    apply hfirst (h-j) s (by omega)
    rw [hw, hs, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj.le]
  · intro hrows k s hk heq
    rw [hw] at heq
    by_cases hkh : k ≤ h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkh
      rw [pow_add, mul_assoc] at heq
      exact hrows j (by omega) ⟨s, (Nat.mul_left_cancel (by positivity) heq).symm⟩
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show h + 1 ≤ k by omega)
      have hkj : k = h + (j + 1) := by omega
      rw [hkj, pow_add, mul_assoc] at heq
      have hd' := Nat.mul_left_cancel (by positivity) heq
      apply hd.not_two_dvd_nat
      refine ⟨2^j * s.totient, ?_⟩
      simpa only [pow_succ', mul_assoc] using hd'

/-- A cap on least witnesses at the first attained height yields twice that cap
on every attained positive target. -/
theorem bound_of_first_height_bound {C : ℕ}
    (cap : ∀ w : ℕ, Odd w → IsFirstHeight w →
      IsLeast {s : ℕ | s.totient = w.totient} w → w ≤ C * w.totient)
    {n : ℕ} (hn : n ≠ 0) (least : IsLeast {s : ℕ | s.totient = n.totient} n) :
    n ≤ 2 * C * n.totient := by
  obtain ⟨d,h,w,hd,ho,hw,hr,_,hcomp⟩ := exists_first_height_least hn least
  have hval : w.totient = 2^h*d := hw.1
  have hc := cap w ho ((isFirstHeight_iff_no_lower_row hd hval).2 hr) (by
    simpa only [hval] using hw)
  have hpos : 0 < w.totient := Nat.totient_pos.mpr ho.pos
  apply Nat.le_of_mul_le_mul_right ?_ hpos
  calc
    n * w.totient ≤ 2 * w * n.totient := hcomp
    _ ≤ 2 * (C * w.totient) * n.totient :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
    _ = 2 * C * n.totient * w.totient := by ring

/-- A removed block is coprime to every preimage of every divisor of the
remaining totient if none of its prime predecessors divides that totient. -/
theorem coprime_block_of_totient_dvd {d m s : ℕ}
    (hmiss : ∀ p : ℕ, p.Prime → p ∣ d → ¬ (p - 1) ∣ m.totient)
    (hs : s.totient ∣ m.totient) : d.Coprime s := by
  by_contra h
  obtain ⟨p, hp, hpd, hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact hmiss p hp hpd <| dvd_trans (by
    simpa only [Nat.totient_prime hp] using Nat.totient_dvd_of_dvd hps) hs

/-- Restoring an entire block lifts both a lower-height witness and a
smaller equal-totient witness, so removing the block preserves both properties. -/
theorem firstHeight_least_after_removing_block {d m : ℕ}
    (hmiss : ∀ p : ℕ, p.Prime → p ∣ d → ¬ (p - 1) ∣ m.totient)
    (hfirst : IsFirstHeight (d * m))
    (hmin : IsLeast {s : ℕ | s.totient = (d * m).totient} (d * m)) :
    IsFirstHeight m ∧ IsLeast {s : ℕ | s.totient = m.totient} m := by
  have hdm := coprime_block_of_totient_dvd hmiss (dvd_refl m.totient)
  constructor
  · intro k s hk heq
    have hs : s.totient ∣ m.totient := heq ▸ dvd_mul_left _ _
    apply hfirst k (d * s) hk
    rw [Nat.totient_mul hdm, Nat.totient_mul (coprime_block_of_totient_dvd hmiss hs), heq]
    ac_rfl
  · refine ⟨rfl, ?_⟩
    intro s hs
    have heq : s.totient = m.totient := hs
    have hds := coprime_block_of_totient_dvd hmiss (dvd_of_eq heq)
    have heq' : (d * s).totient = (d * m).totient := by
      rw [Nat.totient_mul hds, Nat.totient_mul hdm, heq]
    have hd : 0 < d := by
      by_contra! h
      have hz : d = 0 := by omega
      have htwo := hmiss 2 Nat.prime_two (hz ▸ dvd_zero _)
      simp at htwo
    exact Nat.le_of_mul_le_mul_left (hmin.2 heq') hd

/-! ## Inverse-totient descent and repeated factors -/

/-- A prime factor of the totient which is absent from the preimage occurs
in the predecessor of a prime divisor of the preimage. -/
theorem exists_prime_predecessor_of_dvd_totient {n r : ℕ} (hr : r.Prime)
    (ht : r ∣ n.totient) (hn : ¬ r ∣ n) :
    ∃ q, q.Prime ∧ q ∣ n ∧ r ∣ q-1 := by
  have hd : r ∣ n * ∏ q ∈ n.primeFactors, (q-1) := by
    rw [← Nat.totient_mul_prod_primeFactors]
    exact dvd_mul_of_dvd_left ht _
  obtain ⟨q, hq, hpred⟩ := (hr.prime.dvd_finsetProd_iff _).mp ((hr.dvd_mul.mp hd).resolve_left hn)
  exact ⟨q, Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq, hpred⟩

/-- Check divisors of the target to force a single prime into every preimage. -/
theorem forced_prime_of_unique_predecessor {a n r p : ℕ} (ha : a ≠ 0)
    (hval : n.totient = a) (hr : r.Prime) (hra : r ∣ a) (habs : ¬ r-1 ∣ a)
    (unique : ∀ d ∈ a.divisors, r ∣ d → (d+1).Prime → d+1 = p) : p ∣ n := by
  have hrn : ¬ r ∣ n := fun hd => habs (by
    simpa only [Nat.totient_prime hr, hval] using Nat.totient_dvd_of_dvd hd)
  obtain ⟨q,hq,hqn,hrq⟩ := exists_prime_predecessor_of_dvd_totient hr (hval ▸ hra) hrn
  have hqa : q-1 ∣ a := by
    simpa only [Nat.totient_prime hq, hval] using Nat.totient_dvd_of_dvd hqn
  have hsucc : q-1+1 = q := by have := hq.pos; omega
  have heq := unique (q-1) (Nat.mem_divisors.mpr ⟨hqa,ha⟩) hrq (hsucc ▸ hq)
  rw [← heq, hsucc]
  exact hqn

/-- A forced prime outside the target appears exactly once. Removing it
leaves an ordinary inverse totient problem with a smaller target. -/
theorem remove_forced_prime {a n p : ℕ} (hp : p.Prime) (hval : n.totient = a)
    (hd : p ∣ n) (habs : ¬ p ∣ a) :
    ∃ s, n = p*s ∧ a = (p-1)*s.totient := by
  obtain ⟨s,rfl⟩ := hd
  refine ⟨s,rfl,?_⟩
  have hcop : ¬ p ∣ s := by
    intro hs
    rw [Nat.totient_mul_of_prime_of_dvd hp hs] at hval
    exact habs (hval ▸ dvd_mul_right p _)
  exact hval.symm.trans (Nat.totient_mul_of_prime_of_not_dvd hp hcop)

/-- No prime larger than every positive entry of a list divides its product. -/
theorem large_not_dvd_prod {r : ℕ} {l : List ℕ}
    (hl : ∀ p ∈ l, 0 < p ∧ p ≤ r) :
    ∀ q : ℕ, q.Prime → r < q → ¬ q ∣ l.prod := by
  intro q hq hrq
  induction l with
  | nil => exact hq.not_dvd_one
  | cons p l ih =>
    have hp := hl p (by simp)
    have ht : ∀ x ∈ l, 0 < x ∧ x ≤ r := fun x hx => hl x (by simp [hx])
    intro hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have := Nat.le_of_dvd hp.1 hd
      omega
    · exact ih ht hd

/-- Each preimage of a marked totient factors through one of the divisors
of its cofactor, leaving a preimage of the complementary divisor. -/
theorem marker_decompose {r D m : ℕ} (hr : r.Prime) (hmiss : ¬ (r-1) ∣ r*D)
    (hlarge : ∀ q : ℕ, q.Prime → r < q → ¬ q ∣ D) (h : m.totient = r*D) :
    ∃ c u : ℕ, c ∣ D ∧ (r*c+1).Prime ∧ m = (r*c+1)*u ∧ u.totient = D/c := by
  have habs : ¬ r ∣ m := fun hd => hmiss (by
    simpa only [Nat.totient_prime hr, h] using Nat.totient_dvd_of_dvd hd)
  have hd : r ∣ m.totient := h ▸ dvd_mul_right r D
  obtain ⟨q, hq, hqm, hrpred⟩ := exists_prime_predecessor_of_dvd_totient hr hd habs
  have hq1 : 0 < q-1 := by have := hq.two_le; omega
  have hrq : r < q := by have := Nat.le_of_dvd hq1 hrpred; omega
  have hnq : ¬ q ∣ r*D := by
    intro hd'
    rcases hq.dvd_mul.mp hd' with ha | hb
    · exact (Nat.not_le_of_lt hrq) (Nat.le_of_dvd hr.pos ha)
    · exact hlarge q hq hrq hb
  obtain ⟨u, hm, hu⟩ := remove_forced_prime hq h hqm hnq
  obtain ⟨c, hc⟩ := hrpred
  have hcpos : 0 < c := by
    by_contra! hn
    have : c = 0 := by omega
    simp [this] at hc
    omega
  have hqe : q = r*c+1 := by omega
  have hD : D = c*u.totient := Nat.eq_of_mul_eq_mul_left hr.pos (by
    simpa only [hc, Nat.mul_assoc] using hu)
  refine ⟨c, u, ⟨u.totient, hD⟩, hqe ▸ hq, hm.trans (by rw [hqe]), ?_⟩
  rw [hD, Nat.mul_div_cancel_left _ hcpos]

/-- When the marked prime occurs once in the target and its predecessor is
absent, an ordinary supplier can be removed while preserving first height and
leastness. Its coefficient divides the cofactor. -/
theorem ordinary_supplier_descent {r D m : ℕ} (hr : r.Prime) (hsimple : ¬ r ∣ D)
    (hmiss : ¬ (r-1) ∣ r*D) (hlarge : ∀ q : ℕ, q.Prime → r < q → ¬ q ∣ D)
    (hm : m.totient = r*D) (hfirst : IsFirstHeight m)
    (hmin : IsLeast {s : ℕ | s.totient = m.totient} m) :
    ∃ c u : ℕ, c ∣ D ∧ (r*c+1).Prime ∧ m = (r*c+1)*u ∧ u.totient = D/c ∧
      IsFirstHeight u ∧ IsLeast {s : ℕ | s.totient = u.totient} u := by
  obtain ⟨c,u,hc,hq,hmu,hu⟩ := marker_decompose hr hmiss hlarge hm
  have guard : ∀ q : ℕ, q.Prime → q ∣ r*c+1 → ¬ (q-1) ∣ u.totient := by
    intro q hp hd
    have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
    subst q
    simp only [Nat.add_sub_cancel, hu]
    intro hdiv
    exact hsimple (dvd_trans (dvd_mul_right r c) (dvd_trans hdiv (Nat.div_dvd_of_dvd hc)))
  rw [hmu] at hfirst hmin
  exact ⟨c,u,hc,hq,hmu,hu,firstHeight_least_after_removing_block guard hfirst hmin⟩

/-- Adding copies of primes already present multiplies the totient by the
same factor, regardless of the multiplicities in that factor. -/
theorem totient_mul_of_supported {R U : ℕ} (hsupport : U.primeFactors ⊆ R.primeFactors) :
    (R * U).totient = R.totient * U := by
  by_cases hR : R = 0
  · simp [hR]
  by_cases hU : U = 0
  · simp [hU]
  have hs : (R * U).primeFactors = R.primeFactors := by
    rw [Nat.primeFactors_mul hR hU, Finset.union_eq_left.mpr hsupport]
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_mul, Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors, hs,
    Nat.cast_mul]
  ring

/-- Removing one copy of the entire factor `d` from `d²` costs exactly `d` in the totient. -/
theorem totient_square (d : ℕ) : (d^2).totient = d.totient * d := by
  rw [pow_two]
  exact totient_mul_of_supported (by rfl)

/-- Replace the prescribed block by one shifted prime and consume one copy of `d`. -/
theorem square_extension_exchange {n d q : ℕ} (hnd : n.Coprime d) (hq : q.Prime)
    (hform : q = 1 + n.totient * d) :
    (n * d^2).totient = (q * d).totient := by
  have hqd : q.Coprime d := by
    rw [hform, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left d
  rw [Nat.totient_mul (hnd.pow_right 2), totient_square, Nat.totient_mul hqd,
    Nat.totient_prime hq, hform, Nat.add_comm 1, Nat.add_sub_cancel]
  ring

/-- A disjoint factor can be retained on both sides of an equal-totient exchange. -/
theorem extend_equal_totients {n m r : ℕ} (h : n.totient = m.totient)
    (hn : n.Coprime r) (hm : m.Coprime r) : (n*r).totient = (m*r).totient := by
  rw [Nat.totient_mul hn, Nat.totient_mul hm, h]

/-- The factor 661 can replace the complete squares of 3 and 11
whenever the retained portion is disjoint from both blocks. -/
theorem three_eleven_square_exchange {r : ℕ}
    (hold : (3^2 * 11^2).Coprime r) (hnew : (661 : ℕ).Coprime r) :
    ((3^2 * 11^2) * r).totient = (661 * r).totient := by
  apply extend_equal_totients _ hold hnew
  rw [Nat.totient_mul (by decide +kernel),
    Nat.totient_prime_pow (p := 3) (by decide) (by decide),
    Nat.totient_prime_pow (p := 11) (by decide) (by decide), Nat.totient_prime (by norm_num1 : Nat.Prime 661)]
  decide

/-! ## Prime supply on powers of a fixed base -/

private theorem valuation_with_all_predecessors {n : ℕ} (hn : n ≠ 0) (r : ℕ) :
    n.totient.factorization r =
      n.factorization r - 1 + ∑ p ∈ n.primeFactors, (p-1).factorization r := by
  rw [valuation_totient_odd_predecessors hn]
  by_cases h : 2 ∈ n.primeFactors
  · have split := n.primeFactors.sum_erase_add (fun p => (p-1).factorization r) h
    simpa using congrArg (n.factorization r - 1 + ·) split
  · rw [Finset.erase_eq_of_notMem h]

private theorem add_common_predecessors (s t : Finset ℕ) (f : ℕ → ℕ) :
    (∑ p ∈ s \ t, f p) + ∑ p ∈ s ∩ t, f p = ∑ p ∈ s, f p := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun p h₁ h₂ =>
    (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).2), Finset.sdiff_union_inter]

/-- The new predecessors account for the full missing valuation, after
cancelling the predecessors of all primes common to the two preimages. -/
theorem missing_prime_predecessor_balance {n m r : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hsame : n.totient = m.totient) (habs : ¬ r ∣ m) :
    ∑ q ∈ m.primeFactors \ n.primeFactors, (q-1).factorization r =
      n.factorization r - 1 + ∑ p ∈ n.primeFactors \ m.primeFactors, (p-1).factorization r := by
  have h := congrArg (fun a : ℕ => a.factorization r) hsame
  change n.totient.factorization r = m.totient.factorization r at h
  rw [valuation_with_all_predecessors hn, valuation_with_all_predecessors hm,
    Nat.factorization_eq_zero_of_not_dvd habs] at h
  have left := add_common_predecessors n.primeFactors m.primeFactors (fun p => (p-1).factorization r)
  have right := add_common_predecessors m.primeFactors n.primeFactors (fun p => (p-1).factorization r)
  rw [Finset.inter_comm m.primeFactors n.primeFactors] at right
  omega


/-- Including every prime of a given base cannot decrease its Euler ratio. -/
theorem ratio_mono_of_support {P m : ℕ} (hP : P ≠ 0) (hm : m ≠ 0)
    (hs : P.primeFactors ⊆ m.primeFactors) :
    (P : ℚ) / P.totient ≤ (m : ℚ) / m.totient := by
  have gain {p : ℕ} (hp : p.Prime) : (1 : ℚ) ≤ primeRatio p := by
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    unfold primeRatio
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  rw [totient_ratio_eq_product hP, totient_ratio_eq_product hm]
  exact Finset.prod_le_prod_of_subset_of_one_le hs
    (fun _ h => le_trans zero_le_one (gain (Nat.prime_of_mem_primeFactors h)))
    (fun _ h _ => gain (Nat.prime_of_mem_primeFactors h))

private theorem power_support (P D : ℕ) : (P^D).primeFactors ⊆ P.primeFactors := by
  rcases D with _ | D
  · simp
  · rw [Nat.primeFactors_pow_succ]

/-- Any positive base P whose totient is supported on the primes of P may
be used here. No squarefreeness assumption on P is needed. -/
theorem unbounded_smooth_primes_of_cheap_diagonal {P C : ℕ} (hP : P ≠ 0)
    (closed : P.totient.primeFactors ⊆ P.primeFactors) (cost : C * P.totient < P)
    (cheap : ∀ K : ℕ, ∃ D m : ℕ, K < D ∧ m.totient = (P^(D+1)).totient ∧
      m ≤ C*m.totient) (B : ℕ) :
    ∃ q : ℕ, B ≤ q ∧ q.Prime ∧ (q-1).primeFactors ⊆ P.primeFactors := by
  by_contra none
  let budget := ∑ p ∈ P.primeFactors, ∑ q ∈ Finset.range B, (q-1).factorization p
  obtain ⟨D, m, hD, hφ, small⟩ := cheap budget
  have hn : P^(D+1) ≠ 0 := pow_ne_zero _ hP
  have hpos := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hφ
    omega
  have htarget : (P^(D+1)).totient.primeFactors ⊆ P.primeFactors := by
    rw [pow_succ', totient_mul_of_supported (power_support P D),
      Nat.primeFactors_mul (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hP)).ne' (pow_ne_zero _ hP)]
    exact Finset.union_subset closed (power_support P D)
  have eligible : m.primeFactors ⊆ Finset.range B := by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have hd : q-1 ∣ (P^(D+1)).totient := by
      simpa only [Nat.totient_prime hp, hφ] using
        Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
    have hs := (Nat.primeFactors_mono hd hpos.ne').trans htarget
    exact Finset.mem_range.mpr <| lt_of_not_ge fun h => none ⟨q, h, hp, hs⟩
  have all : P.primeFactors ⊆ m.primeFactors := by
    intro p hp
    by_contra miss
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpd : ¬ p ∣ m := fun hd => miss (Nat.mem_primeFactors.mpr ⟨hprime, hd, hm⟩)
    have hbase := hprime.factorization_pos_of_dvd hP (Nat.dvd_of_mem_primeFactors hp)
    have hpower : D+1 ≤ (P^(D+1)).factorization p := by
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      simpa using Nat.mul_le_mul_left (D+1) hbase
    have balance := missing_prime_predecessor_balance hn hm hφ.symm hpd
    have upper := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q-1).factorization p)
      ((show m.primeFactors \ (P^(D+1)).primeFactors ⊆ m.primeFactors from Finset.sdiff_subset).trans eligible) (by intros; omega)
    have total : ∑ q ∈ Finset.range B, (q-1).factorization p ≤ budget :=
      Finset.single_le_sum (f := fun r : ℕ => ∑ q ∈ Finset.range B, (q-1).factorization r)
        (fun _ _ => Nat.zero_le _) hp
    omega
  have comp := ratio_mono_of_support hP hm all
  have phiP : (0 : ℚ) < P.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hP)
  have phim : (0 : ℚ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)
  have lhs : (C : ℚ) < (P : ℚ) / P.totient := (lt_div_iff₀ phiP).mpr (by exact_mod_cast cost)
  have rhs : (m : ℚ) / m.totient ≤ C := (div_le_iff₀ phim).mpr (by exact_mod_cast small)
  exact (not_lt_of_ge rhs) (lhs.trans_le comp)

/-- The totient of a primorial has no prime divisor above its cutoff. -/
theorem primorial_totient_support (y : ℕ) :
    (primorial y).totient.primeFactors ⊆ (primorial y).primeFactors := by
  intro r hr
  have hprime := Nat.prime_of_mem_primeFactors hr
  have hd := Nat.dvd_of_mem_primeFactors hr
  have val : (primorial y).totient = ∏ p ∈ y.primesLE, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, primeFactors_primorial, ← primorial_eq_prod_primesLE,
      Nat.div_self (primorial_pos y), one_mul]
  rw [val] at hd
  obtain ⟨p, hp, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨hpy, hpp⟩ := Nat.mem_primesLE.mp hp
  have hp2 := hpp.two_le
  have hrle := Nat.le_of_dvd (show 0 < p-1 by omega) hdiv
  rw [primeFactors_primorial]
  exact Nat.mem_primesLE.mpr ⟨by omega, hprime⟩

/-- Divergence of the prime reciprocal sum guarantees a primorial of
Euler ratio above any prescribed finite constant. -/
theorem exists_expensive_primorial (C : ℕ) :
    ∃ y : ℕ, C * (primorial y).totient < primorial y := by
  by_contra! bounded
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c := (C : ℝ)) (Set.indicator_nonneg (fun _ _ => by positivity))
  intro y
  have hsize : ((primorial y : ℕ) : ℚ) / (primorial y).totient ≤ C := by
    apply (div_le_iff₀ (show (0 : ℚ) < (primorial y).totient by
      exact_mod_cast Nat.totient_pos.mpr (primorial_pos y))).mpr
    exact_mod_cast bounded y
  have hsum := (reciprocal_mass_le_totient_ratio (primorial_ne_zero y)).trans hsize
  rw [primeFactors_primorial] at hsum
  have incl : (Finset.range y).filter Nat.Prime ⊆ y.primesLE := by
    intro p hp
    obtain ⟨hpy, hpp⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_range.mp hpy).le, hpp⟩
  have small := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1:ℚ)/p)
    incl (by intros; positivity)
  have total := small.trans hsum
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter]
  have hr := (Rat.cast_le (K := ℝ)).mpr total
  push_cast at hr
  exact hr

/-- A universal finite cap on least preimages already implies an unbounded
set of primes with predecessors supported below one fixed cutoff. -/
theorem fixed_smoothness_of_universal_cap {C : ℕ}
    (cap : ∀ n : ℕ, n ≠ 0 → ∃ m : ℕ, m.totient = n.totient ∧ m ≤ C*m.totient) :
    ∃ y : ℕ, ∀ B : ℕ, ∃ q : ℕ, B ≤ q ∧ q.Prime ∧
      (q-1).primeFactors ⊆ y.primesLE := by
  obtain ⟨y, high⟩ := exists_expensive_primorial C
  refine ⟨y, ?_⟩
  rw [← primeFactors_primorial]
  apply unbounded_smooth_primes_of_cheap_diagonal (primorial_ne_zero y) (primorial_totient_support y) high
  intro K
  obtain ⟨m, hm, small⟩ := cap _ (pow_ne_zero (K+1+1) (primorial_ne_zero y))
  exact ⟨K+1, m, by omega, hm, small⟩


/-- If every fixed smoothness cutoff allows only bounded prime successors,
the least-preimage ratios diverge on some infinite set of attained targets. -/
theorem erdos51_of_bounded_smooth_successors
    (finite : ∀ y : ℕ, ∃ B : ℕ, ∀ q : ℕ, B ≤ q → q.Prime →
      ¬ (q-1).primeFactors ⊆ y.primesLE) : Erdos51Statement := by
  by_contra no
  obtain ⟨C,cap⟩ := not_erdos51_iff_universal_cap.mp no
  obtain ⟨y,many⟩ := fixed_smoothness_of_universal_cap cap
  obtain ⟨B,bound⟩ := finite y
  obtain ⟨q,hq,prime,smooth⟩ := many B
  exact bound q hq prime smooth

/-- Replace the base p by q and absorb all remaining factors into R. -/
theorem replacement_for_omitted_base {P p R q Y D C : ℕ} (hq : q.Prime)
    (hp : p.Prime) (hPR : P = p * R) (hcop : p.Coprime R)
    (hqR : ¬ q ∣ R) (hY : 0 < Y) (balance : P^D = (q - 1) * Y)
    (pred : (p - 1).primeFactors ⊆ R.primeFactors)
    (rest : Y.primeFactors ⊆ R.primeFactors) (gain : q * R < C * ((q - 1) * R.totient)) :
    ∃ m : ℕ, m.totient = (P^(D + 1)).totient ∧ m < C * m.totient := by
  let T := (p - 1) * Y
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hT : 0 < T := Nat.mul_pos hp1 hY
  have hTs : T.primeFactors ⊆ R.primeFactors := by
    rw [show T = (p - 1) * Y from rfl, Nat.primeFactors_mul hp1.ne' hY.ne']
    exact Finset.union_subset pred rest
  have hqT : ¬ q ∣ T := fun h => hqR <| Nat.dvd_of_mem_primeFactors <|
    hTs <| Nat.mem_primeFactors.mpr ⟨hq, h, hT.ne'⟩
  have newval : (q * (R * T)).totient = (q - 1) * (R.totient * T) := by
    rw [Nat.totient_mul_of_prime_of_not_dvd hq (fun h => (hq.dvd_mul.mp h).elim hqR hqT),
      totient_mul_of_supported hTs]
  have power_support : (P ^ D).primeFactors ⊆ P.primeFactors := by
    rcases D with _ | d
    · simp
    · rw [Nat.primeFactors_pow_succ]
  have oldval : (P ^ (D + 1)).totient = ((p - 1) * R.totient) * P^D := by
    rw [pow_succ', totient_mul_of_supported power_support]
    congr 1
    rw [hPR, Nat.totient_mul hcop, Nat.totient_prime hp]
  refine ⟨q * (R * T), ?_, ?_⟩
  · rw [newval, oldval, balance]
    dsimp only [T]
    ac_rfl
  · rw [newval]
    simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right gain hT


/-- For squarefree P, an arbitrarily large prime q with P-smooth predecessor
supplies a preimage below C on a diagonal whose exponent is bounded below
by the size of q. -/
theorem below_cap_of_smooth_predecessor {P C q : ℕ} (hP : Squarefree P)
    (closed : ∀ p ∈ P.primeFactors, (p - 1).primeFactors ⊆ P.primeFactors)
    (after_deletion : ∀ p ∈ P.primeFactors, P / p < C * (P / p).totient)
    (hq : q.Prime) (large : P + 2 ≤ q)
    (smooth : (q - 1).primeFactors ⊆ P.primeFactors) :
    ∃ D m : ℕ, q - 1 ≤ P^D ∧ m.totient = (P^(D+1)).totient ∧ m < C * m.totient := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have hPpos := Nat.pos_of_ne_zero hP0
  have hqpos : 0 < q - 1 := by omega
  let hex := (Nat.exists_dvd_pow_iff hqpos.ne' hP0).mpr smooth
  let D := Nat.find hex
  have hdvd : q - 1 ∣ P^D := Nat.find_spec hex
  have hbound := Nat.le_of_dvd (pow_pos hPpos D) hdvd
  have hD : 0 < D := by
    by_contra! hz
    have : D = 0 := by omega
    simp [this] at hbound
    omega
  obtain ⟨Y, hY⟩ := hdvd
  have hYpos : 0 < Y := by
    by_contra! hz
    have : Y = 0 := by omega
    have hn := pow_pos hPpos D
    simp [hY, this] at hn
  have hnot : ¬ P ∣ Y := by
    rintro ⟨t, ht⟩
    obtain ⟨d, hDd⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
    apply Nat.find_min hex (m := d) (by change d < D; omega)
    refine ⟨t, Nat.eq_of_mul_eq_mul_left hPpos ?_⟩
    calc
      P * P^d = P^D := by rw [hDd, pow_succ']
      _ = P * ((q - 1) * t) := by rw [hY, ht]; ac_rfl
  have hyS : Y.primeFactors ⊆ P.primeFactors := by
    have hd : Y ∣ P^D := hY ▸ dvd_mul_left _ _
    simpa only [Nat.primeFactors_pow P hD.ne'] using
      Nat.primeFactors_mono hd (pow_ne_zero D hP0)
  have missing : ¬ P.primeFactors ⊆ Y.primeFactors := by
    intro hs
    apply hnot
    have := (Nat.prod_primeFactors_dvd_iff hYpos.ne').mpr hs
    rwa [Nat.prod_primeFactors_of_squarefree hP] at this
  obtain ⟨p, hp, hpY⟩ := Finset.not_subset.mp missing
  have hprime := Nat.prime_of_mem_primeFactors hp
  let R := P / p
  have hPR : P = p * R := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)).symm
  have hcop : p.Coprime R := Nat.coprime_of_squarefree_mul (hPR ▸ hP)
  have hR : 0 < R := Nat.div_pos (Nat.le_of_mem_primeFactors hp) hprime.pos
  have subs {r : ℕ} (hr : r ∈ P.primeFactors) (hne : r ≠ p) : r ∈ R.primeFactors := by
    rw [hPR, Nat.primeFactors_mul hprime.ne_zero hR.ne', hprime.primeFactors] at hr
    simpa [hne] using hr
  have pred : (p - 1).primeFactors ⊆ R.primeFactors := by
    intro r hr
    apply subs (closed p hp hr)
    exact ne_of_lt ((Nat.le_of_mem_primeFactors hr).trans_lt (Nat.sub_lt hprime.pos (by decide)))
  have rest : Y.primeFactors ⊆ R.primeFactors := fun r hr =>
    subs (hyS hr) (fun he => hpY (he ▸ hr))
  have hRle : R ≤ P := Nat.div_le_self ..
  have hqR : ¬ q ∣ R := fun h => by have := Nat.le_of_dvd hR h; omega
  have hnext : R + 1 ≤ C * R.totient := after_deletion p hp
  have gain : q * R < C * ((q - 1) * R.totient) := by
    have h₁ := Nat.mul_le_mul_left (q - 1) hnext
    have h₂ : q = (q - 1) + 1 := by omega
    have h₃ : q * R = (q - 1) * R + R := by
      conv_lhs => rw [h₂, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_add, Nat.mul_one] at h₁
    rw [h₃, show C * ((q-1) * R.totient) = (q-1) * (C * R.totient) by ring]
    omega
  obtain ⟨m, hm, hlt⟩ := replacement_for_omitted_base hq hprime hPR hcop hqR hYpos
    hY pred rest gain
  exact ⟨D, m, hbound, hm, hlt⟩

/-- On this one diagonal, an infinite supply of smooth predecessors is both
necessary and sufficient for staying below the cap at arbitrarily large exponents. -/
theorem below_cap_iff_unbounded_smooth_primes {P C : ℕ} (hP : Squarefree P)
    (closed : ∀ p ∈ P.primeFactors, (p - 1).primeFactors ⊆ P.primeFactors)
    (closedφ : P.totient.primeFactors ⊆ P.primeFactors)
    (above : C * P.totient < P)
    (after_deletion : ∀ p ∈ P.primeFactors, P / p < C * (P / p).totient) :
    (∀ K : ℕ, ∃ D m : ℕ, K < D ∧ m.totient = (P^(D+1)).totient ∧ m ≤ C * m.totient) ↔
    (∀ B : ℕ, ∃ q : ℕ, B ≤ q ∧ q.Prime ∧ (q-1).primeFactors ⊆ P.primeFactors) := by
  constructor
  · exact unbounded_smooth_primes_of_cheap_diagonal
      hP.ne_zero closedφ above
  · intro many K
    obtain ⟨q, hq, hprime, hs⟩ := many (max (P+2) (P^K+2))
    obtain ⟨D, m, hsize, hm, hlt⟩ := below_cap_of_smooth_predecessor hP closed after_deletion
      hprime ((le_max_left ..).trans hq) hs
    refine ⟨D, m, ?_, hm, hlt.le⟩
    by_contra! h
    have := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hP.ne_zero) h
    have := (le_max_right (P+2) (P^K+2)).trans hq
    omega

/-- The powers of 210 give an exact prime-supply criterion for the ratio cap four. -/
theorem four_on_powers_of_210_iff :
    (∀ K : ℕ, ∃ D m : ℕ, K < D ∧ m.totient = ((210 : ℕ)^(D+1)).totient ∧
      m ≤ 4 * m.totient) ↔
    (∀ B : ℕ, ∃ q : ℕ, B ≤ q ∧ q.Prime ∧ (q-1).primeFactors ⊆ (210 : ℕ).primeFactors) := by
  apply below_cap_iff_unbounded_smooth_primes
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-! ## A complete nine-element fibre

For the final target, an exact sequence of marked-prime removals brings each
branch either to an odd unattained target greater than one or to the fibre of
128. In each finite divisor test a survivor is listed explicitly, and a rejected
candidate has an explicit proper factor. The last two theorems give the forward
and reverse fibre calculation and its minimum.
-/

/-- All subset products of a specified list of prime factors, with repetitions. -/
def divisorCandidates : List ℕ → List ℕ
  | [] => [1]
  | p :: rest => let ds := divisorCandidates rest; ds ++ ds.map (p * ·)

/-- A given prime factorization makes the subset-product list exhaustive. -/
theorem mem_divisorCandidates_of_dvd {l : List ℕ} (hs : ∀ p ∈ l, Nat.Prime p)
    {d : ℕ} (hd : d ∣ l.prod) : d ∈ divisorCandidates l := by
  induction l generalizing d with
  | nil => simpa [divisorCandidates] using hd
  | cons p l ih =>
    have hp := hs p (by simp)
    have htail : ∀ r ∈ l, Nat.Prime r := fun r h => hs r (by simp [h])
    change d ∣ p * l.prod at hd
    simp only [divisorCandidates, List.mem_append, List.mem_map]
    by_cases h : p ∣ d
    · obtain ⟨u, rfl⟩ := h
      exact Or.inr ⟨u, ih htail (Nat.dvd_of_mul_dvd_mul_left hp.pos hd), rfl⟩
    · exact Or.inl (ih htail ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd))


set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Enumerate a marked prime predecessor using a factored cofactor and proper divisors. -/
theorem certified_marker_cases {r A b m : ℕ} {oddPrimes allowed witnesses : List ℕ}
    (rprime : r.Prime) (fs : ∀ p ∈ oddPrimes, p.Prime)
    (fl : ∀ p ∈ List.replicate b 2 ++ oddPrimes, 0 < p ∧ p ≤ r)
    (val : A = r * (2^b * oddPrimes.prod))
    (absent : ¬ r-1 ∣ A)
    (tests : ∀ j ∈ List.range (b+1), ∀ v ∈ divisorCandidates oddPrimes,
      let c := 2^j * v
      c ∈ allowed ∨ ∃ k ∈ witnesses, 1 < k ∧ k < r*c+1 ∧ k ∣ r*c+1)
    (hm : m.totient = A) :
    ∃ c ∈ allowed, ∃ u, m = (r*c+1)*u ∧ u.totient = (2^b * oddPrimes.prod)/c := by
  have prodEq : (List.replicate b 2 ++ oddPrimes).prod = 2^b * oddPrimes.prod := by simp
  obtain ⟨c,u,hc,prime,eqn,ht⟩ := marker_decompose rprime (val ▸ absent)
    (prodEq ▸ large_not_dvd_prod fl) (hm.trans val)
  obtain ⟨w,v,hw,hv,he⟩ := Nat.dvd_mul.mp hc
  obtain ⟨j,hj,hpw⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hw
  subst w
  have cert := tests j (List.mem_range.mpr (by omega)) v
    (mem_divisorCandidates_of_dvd fs hv)
  dsimp only at cert
  rw [he] at cert
  rcases cert with h | ⟨k,_,hlo,hhi,hd⟩
  · exact ⟨c,h,u,eqn,ht⟩
  · exact (Nat.not_prime_of_dvd_of_lt hd hlo hhi prime).elim

/-- All odd natural numbers larger than one have empty totient fiber. -/
theorem no_odd_totient_above_one {a m : ℕ} (odd : Odd a) (big : 1 < a) (h : m.totient = a) : False := by
  have hm : 2 < m := by
    by_contra! hn
    interval_cases m <;> simp_all
    all_goals omega
  obtain ⟨x,hx⟩ := Nat.totient_even hm
  obtain ⟨z,hz⟩ := odd
  omega

private theorem base {m : ℕ} (hm : m.totient = 128) :
    ∃ u, u.totient = 128 ∧ m = 1*u := ⟨m,hm,by simp⟩

private theorem base_min {m : ℕ} (hm : m.totient = 128) : 255 ≤ m := by
  have cert : ∀ k ∈ List.range 255, k.totient ≠ 128 := by decide +kernel
  by_contra! h
  exact cert m (List.mem_range.mpr h) hm

/-- The nine residual possibilities on every surviving branch. -/
def baseFiber : List ℕ := [255,256,272,320,340,384,408,480,510]

theorem totient_eq_128_iff {m : ℕ} : m.totient = 128 ↔ m ∈ baseFiber := by
  constructor
  · intro h
    let primes : Finset ℕ := {2,3,5,17}
    have sub : m.primeFactors ⊆ primes := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
      rw [Nat.totient_prime hpr, h] at hd
      have hsmall := Nat.le_of_dvd (by decide : 0 < 128) hd
      have chk : ∀ j ∈ List.range 130, Nat.Prime j → j-1 ∣ 128 → j ∈ primes := by decide +kernel
      exact chk p (List.mem_range.mpr (by omega)) hpr hd
    have chk : ∀ t ∈ primes.powerset, 128*(∏ p ∈ t, p) ≤ 510*(∏ p ∈ t, (p-1)) := by decide +kernel
    have bound := chk m.primeFactors (Finset.mem_powerset.mpr sub)
    have eqn := Nat.totient_mul_prod_primeFactors m
    rw [h] at eqn
    rw [eqn] at bound
    have pos : 0 < ∏ p ∈ m.primeFactors, (p-1) := Finset.prod_pos (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega)
    have le : m ≤ 510 := Nat.le_of_mul_le_mul_right bound pos
    have cert : ∀ k ∈ List.range 511, k.totient = 128 → k ∈ baseFiber := by decide +kernel
    exact cert m (List.mem_range.mpr (by omega)) h
  · exact (by decide +kernel : ∀ k ∈ baseFiber, k.totient = 128) m
private theorem isPrime2 : Nat.Prime 2 := by norm_num
private theorem isPrime23 : Nat.Prime 23 := by norm_num
private theorem isPrime47 : Nat.Prime 47 := by norm_num
private theorem isPrime173 : Nat.Prime 173 := by norm_num
private theorem isPrime347 : Nat.Prime 347 := by norm_num
private theorem isPrime593 : Nat.Prime 593 := by norm_num
private theorem isPrime683 : Nat.Prime 683 := by norm_num
private theorem isPrime1187 : Nat.Prime 1187 := by norm_num
private theorem isPrime1367 : Nat.Prime 1367 := by norm_num
private theorem isPrime2693 : Nat.Prime 2693 := by norm_num
private theorem isPrime5387 : Nat.Prime 5387 := by norm_num
private theorem isPrime6329483 : Nat.Prime 6329483 := by norm_num
private theorem isPrime12658967 : Nat.Prime 12658967 := by norm_num
private theorem isPrime343915433 : Nat.Prime 343915433 := by norm_num
private theorem isPrime687830867 : Nat.Prime 687830867 := by norm_num

private theorem fiber5888 {m : ℕ} (hm : m.totient = 5888) :
    ∃ u, u.totient = 128 ∧ m = 47*u := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 23) (b := 8)
    (oddPrimes := []) (allowed := [2])
    (witnesses := [2, 3, 5, 11])
    isPrime23 (by
      intro p hp
      simp at hp
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 128 at hu
    obtain ⟨z,hz,heq⟩ := base hu
    refine ⟨z,hz,?_⟩
    rw [hm', heq]
    ring

private theorem fiber7958 {m : ℕ} (hm : m.totient = 7958) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 173) (b := 1)
    (oddPrimes := [23]) (allowed := [2])
    (witnesses := [2, 3])
    isPrime173 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      · exact isPrime23
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 23 at hu
    exact no_odd_totient_above_one (by decide : Odd 23) (by decide) hu

private theorem fiber27278 {m : ℕ} (hm : m.totient = 27278) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 593) (b := 1)
    (oddPrimes := [23]) (allowed := [2])
    (witnesses := [2, 3])
    isPrime593 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      · exact isPrime23
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 23 at hu
    exact no_odd_totient_above_one (by decide : Odd 23) (by decide) hu

private theorem fiber205178 {m : ℕ} (hm : m.totient = 205178) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 593) (b := 1)
    (oddPrimes := [173]) (allowed := [2])
    (witnesses := [2, 3])
    isPrime593 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      · exact isPrime173
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 173 at hu
    exact no_odd_totient_above_one (by decide : Odd 173) (by decide) hu

private theorem fiber810038 {m : ℕ} (hm : m.totient = 810038) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 683) (b := 1)
    (oddPrimes := [593]) (allowed := [2])
    (witnesses := [2, 3])
    isPrime683 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      · exact isPrime593
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 593 at hu
    exact no_odd_totient_above_one (by decide : Odd 593) (by decide) hu

private theorem fiber931778 {m : ℕ} (hm : m.totient = 931778) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 2693) (b := 1)
    (oddPrimes := [173]) (allowed := [2])
    (witnesses := [2, 3])
    isPrime2693 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      · exact isPrime173
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 173 at hu
    exact no_odd_totient_above_one (by decide : Odd 173) (by decide) hu

private theorem fiber2037248 {m : ℕ} (hm : m.totient = 2037248) :
    ∃ u, u.totient = 128 ∧ m = 16309*u := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 173) (b := 9)
    (oddPrimes := [23]) (allowed := [2])
    (witnesses := [2, 3, 5, 7, 11, 13, 101])
    isPrime173 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      · exact isPrime23
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 5888 at hu
    obtain ⟨z,hz,heq⟩ := fiber5888 hu
    refine ⟨z,hz,?_⟩
    rw [hm', heq]
    ring

private theorem fiber3678638 {m : ℕ} (hm : m.totient = 3678638) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 2693) (b := 1)
    (oddPrimes := [683]) (allowed := [2])
    (witnesses := [2, 3])
    isPrime2693 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      · exact isPrime683
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 683 at hu
    exact no_odd_totient_above_one (by decide : Odd 683) (by decide) hu

private theorem fiber9438188 {m : ℕ} (hm : m.totient = 9438188) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 593) (b := 2)
    (oddPrimes := [23, 173]) (allowed := [2])
    (witnesses := [2, 3, 5, 47, 89])
    isPrime593 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact isPrime23
      · exact isPrime173
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 7958 at hu
    exact fiber7958 hu

private theorem fiber10870628 {m : ℕ} (hm : m.totient = 10870628) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 683) (b := 2)
    (oddPrimes := [23, 173]) (allowed := [2])
    (witnesses := [2, 3, 5, 11, 31])
    isPrime683 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact isPrime23
      · exact isPrime173
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 7958 at hu
    exact fiber7958 hu

private theorem fiber37261748 {m : ℕ} (hm : m.totient = 37261748) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 683) (b := 2)
    (oddPrimes := [23, 593]) (allowed := [2])
    (witnesses := [2, 3, 5, 31, 83])
    isPrime683 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact isPrime23
      · exact isPrime593
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 27278 at hu
    exact fiber27278 hu

private theorem fiber280273148 {m : ℕ} (hm : m.totient = 280273148) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 683) (b := 2)
    (oddPrimes := [173, 593]) (allowed := [2])
    (witnesses := [2, 3, 5, 11, 83])
    isPrime683 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact isPrime173
      · exact isPrime593
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 205178 at hu
    exact fiber205178 hu

private theorem fiber2416176128 {m : ℕ} (hm : m.totient = 2416176128) :
    ∃ u, u.totient = 128 ∧ m = 19358783*u := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 593) (b := 10)
    (oddPrimes := [23, 173]) (allowed := [2, 512])
    (witnesses := [2, 3, 5, 7, 11, 13, 19, 29, 47, 89, 263])
    isPrime593 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact isPrime23
      · exact isPrime173
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · change u.totient = 2037248 at hu
    obtain ⟨z,hz,heq⟩ := fiber2037248 hu
    refine ⟨z,hz,?_⟩
    rw [hm', heq]
    ring
  · change u.totient = 7958 at hu
    exact False.elim (fiber7958 hu)

private theorem fiber4362864668 {m : ℕ} (hm : m.totient = 4362864668) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 2693) (b := 2)
    (oddPrimes := [593, 683]) (allowed := [2])
    (witnesses := [2, 3, 5, 13, 17])
    isPrime2693 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact isPrime593
      · exact isPrime683
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 810038 at hu
    exact fiber810038 hu

private theorem fiber12892564808 {m : ℕ} (hm : m.totient = 12892564808) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 683) (b := 3)
    (oddPrimes := [23, 173, 593]) (allowed := [2])
    (witnesses := [2, 3, 5, 11, 31, 67, 83, 89, 127])
    isPrime683 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact isPrime23
      · exact isPrime173
      · exact isPrime593
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 9438188 at hu
    exact fiber9438188 hu

private theorem fiber1509551175128 {m : ℕ} (hm : m.totient = 1509551175128) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 2693) (b := 3)
    (oddPrimes := [173, 593, 683]) (allowed := [2])
    (witnesses := [2, 3, 5, 7, 13, 17, 67])
    isPrime2693 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact isPrime173
      · exact isPrime593
      · exact isPrime683
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 280273148 at hu
    exact fiber280273148 hu

private theorem fiber3300496590848 {m : ℕ} (hm : m.totient = 3300496590848) :
    ∃ u, u.totient = 128 ∧ m = 26463456361*u := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 683) (b := 11)
    (oddPrimes := [23, 173, 593]) (allowed := [2, 512, 23552, 177152])
    (witnesses := [2, 3, 5, 7, 11, 13, 17, 31, 47, 59, 67, 83, 89, 127, 1117])
    isPrime683 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact isPrime23
      · exact isPrime173
      · exact isPrime593
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · change u.totient = 2416176128 at hu
    obtain ⟨z,hz,heq⟩ := fiber2416176128 hu
    refine ⟨z,hz,?_⟩
    rw [hm', heq]
    ring
  · change u.totient = 9438188 at hu
    exact False.elim (fiber9438188 hu)
  · change u.totient = 205178 at hu
    exact False.elim (fiber205178 hu)
  · change u.totient = 27278 at hu
    exact False.elim (fiber27278 hu)

private theorem fiber46567753368308 {m : ℕ} (hm : m.totient = 46567753368308) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 6329483) (b := 2)
    (oddPrimes := [683, 2693]) (allowed := [2])
    (witnesses := [2, 3, 5, 1861, 2833])
    isPrime6329483 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact isPrime683
      · exact isPrime2693
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 3678638 at hu
    exact fiber3678638 hu

private theorem fiber69439354055888 {m : ℕ} (hm : m.totient = 69439354055888) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 2693) (b := 4)
    (oddPrimes := [23, 173, 593, 683]) (allowed := [2])
    (witnesses := [2, 3, 5, 7, 11, 13, 17, 67, 109, 2029, 5351, 7369, 241511])
    isPrime2693 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact isPrime23
      · exact isPrime173
      · exact isPrime593
      · exact isPrime683
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 12892564808 at hu
    exact fiber12892564808 hu

private theorem fiber119477700993608 {m : ℕ} (hm : m.totient = 119477700993608) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 6329483) (b := 3)
    (oddPrimes := [23, 173, 593]) (allowed := [2])
    (witnesses := [2, 3, 5, 7, 11, 13, 19, 97])
    isPrime6329483 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact isPrime23
      · exact isPrime173
      · exact isPrime593
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 9438188 at hu
    exact fiber9438188 hu

private theorem fiber137610910250648 {m : ℕ} (hm : m.totient = 137610910250648) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 6329483) (b := 3)
    (oddPrimes := [23, 173, 683]) (allowed := [2])
    (witnesses := [2, 3, 5, 7, 11, 13, 2833])
    isPrime6329483 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact isPrime23
      · exact isPrime173
      · exact isPrime683
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 10870628 at hu
    exact fiber10870628 hu

private theorem fiber3547968251244968 {m : ℕ} (hm : m.totient = 3547968251244968) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 6329483) (b := 3)
    (oddPrimes := [173, 593, 683]) (allowed := [2])
    (witnesses := [2, 3, 5, 13, 19, 97, 163, 2833])
    isPrime6329483 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact isPrime173
      · exact isPrime593
      · exact isPrime683
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 280273148 at hu
    exact fiber280273148 hu

private theorem fiber17776474638307328 {m : ℕ} (hm : m.totient = 17776474638307328) :
    ∃ u, u.totient = 128 ∧ m = 142558639416707*u := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 2693) (b := 12)
    (oddPrimes := [23, 173, 593, 683]) (allowed := [2, 8148992, 9664704512])
    (witnesses := [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 43, 67, 71, 73, 109, 389, 991, 2029, 2621, 5351, 6173, 7193, 7369, 8263, 8893, 12073, 27091, 241511])
    isPrime2693 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact isPrime23
      · exact isPrime173
      · exact isPrime593
      · exact isPrime683
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · change u.totient = 3300496590848 at hu
    obtain ⟨z,hz,heq⟩ := fiber3300496590848 hu
    refine ⟨z,hz,?_⟩
    rw [hm', heq]
    ring
  · change u.totient = 810038 at hu
    exact False.elim (fiber810038 hu)
  · change u.totient = 683 at hu
    exact False.elim (no_odd_totient_above_one (by decide : Odd 683) (by decide) hu)

private theorem fiber19109357001205397648 {m : ℕ} (hm : m.totient = 19109357001205397648) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 6329483) (b := 4)
    (oddPrimes := [173, 593, 683, 2693]) (allowed := [2])
    (witnesses := [2, 3, 5, 13, 17, 19, 23, 97, 163, 1861, 2833, 3889, 6079, 10433])
    isPrime6329483 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact isPrime173
      · exact isPrime593
      · exact isPrime683
      · exact isPrime2693
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 1509551175128 at hu
    exact fiber1509551175128 hu

private theorem fiber879030422055448291808 {m : ℕ} (hm : m.totient = 879030422055448291808) :
    False := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 6329483) (b := 5)
    (oddPrimes := [23, 173, 593, 683, 2693]) (allowed := [2])
    (witnesses := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 61, 67, 97, 163, 919, 1861, 2833, 3889, 4787, 4957, 6079, 10433, 47857, 194569])
    isPrime6329483 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact isPrime23
      · exact isPrime173
      · exact isPrime593
      · exact isPrime683
      · exact isPrime2693
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · change u.totient = 69439354055888 at hu
    exact fiber69439354055888 hu

private theorem fiber225031788046194762702848 {m : ℕ} (hm : m.totient = 225031788046194762702848) :
    ∃ u, u.totient = 128 ∧ m = 1804645111940993161669*u := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 6329483) (b := 13)
    (oddPrimes := [23, 173, 593, 683, 2693]) (allowed := [2, 8148992, 38156029952, 52054098501632])
    (witnesses := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 73, 97, 101, 113, 139, 163, 179, 191, 193, 223, 241, 313, 397, 919, 1201, 1861, 2833, 3767, 3889, 4787, 4957, 6079, 8329, 10433, 16487, 18919, 47857, 64217, 194569, 207269, 296801, 735883, 1338618733])
    isPrime6329483 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact isPrime23
      · exact isPrime173
      · exact isPrime593
      · exact isPrime683
      · exact isPrime2693
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · change u.totient = 17776474638307328 at hu
    obtain ⟨z,hz,heq⟩ := fiber17776474638307328 hu
    refine ⟨z,hz,?_⟩
    rw [hm', heq]
    ring
  · change u.totient = 4362864668 at hu
    exact False.elim (fiber4362864668 hu)
  · change u.totient = 931778 at hu
    exact False.elim (fiber931778 hu)
  · change u.totient = 683 at hu
    exact False.elim (no_odd_totient_above_one (by decide : Odd 683) (by decide) hu)

private theorem fiber154783809649342591634564440506368 {m : ℕ} (hm : m.totient = 154783809649342591634564440506368) :
    ∃ u, u.totient = 128 ∧ m = 1241290611973685379231859437023*u := by
  obtain ⟨c, hc, u, hm', hu⟩ := certified_marker_cases (r := 343915433) (b := 14)
    (oddPrimes := [23, 173, 593, 683, 2693, 6329483]) (allowed := [2, 512, 23552, 126851072, 3270551552, 3766925312, 9664704512, 12078434326065152])
    (witnesses := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 53, 59, 61, 73, 79, 83, 97, 103, 107, 109, 113, 127, 131, 137, 139, 157, 163, 179, 191, 199, 223, 229, 251, 257, 269, 271, 277, 331, 401, 439, 443, 499, 577, 727, 761, 769, 977, 1061, 1223, 1297, 1373, 1487, 1607, 1741, 5737, 8363, 11443, 12907, 13669, 17491, 18089, 22877, 23059, 25931, 32189, 32573, 34871, 53309, 54581, 54713, 99431, 108769, 150193, 223667, 326881, 407401, 560293, 838583, 847157, 941251, 1662119, 2645861, 3070601, 5370941, 9009839, 20223517, 40930511, 53752411, 74052541, 90318329, 96814021, 184464547, 194346959, 291877207, 625940597, 755870387, 23135629603, 23217824429, 23307950899, 464574367619, 7304968431701])
    isPrime343915433 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact isPrime23
      · exact isPrime173
      · exact isPrime593
      · exact isPrime683
      · exact isPrime2693
      · exact isPrime6329483
    ) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change u.totient = 225031788046194762702848 at hu
    obtain ⟨z,hz,heq⟩ := fiber225031788046194762702848 hu
    refine ⟨z,hz,?_⟩
    rw [hm', heq]
    ring
  · change u.totient = 879030422055448291808 at hu
    exact False.elim (fiber879030422055448291808 hu)
  · change u.totient = 19109357001205397648 at hu
    exact False.elim (fiber19109357001205397648 hu)
  · change u.totient = 3547968251244968 at hu
    exact False.elim (fiber3547968251244968 hu)
  · change u.totient = 137610910250648 at hu
    exact False.elim (fiber137610910250648 hu)
  · change u.totient = 119477700993608 at hu
    exact False.elim (fiber119477700993608 hu)
  · change u.totient = 46567753368308 at hu
    exact False.elim (fiber46567753368308 hu)
  · change u.totient = 37261748 at hu
    exact False.elim (fiber37261748 hu)

private theorem base_expand {u : ℕ} (h : u.totient = 128) : (1*u).totient = 128 := by simpa
private theorem expand5888 {u : ℕ} (hu : u.totient = 128) :
    (47*u).totient = 5888 := by
  have hx := base_expand hu
  have hcop : ¬ 47 ∣ 1*u := by
    intro h
    have hz := Nat.totient_dvd_of_dvd h
    rw [Nat.totient_prime isPrime47, hx] at hz
    exact (by decide : ¬ 47-1 ∣ 128) hz
  rw [show (47 : ℕ) = 47*1 by decide, Nat.mul_assoc,
    Nat.totient_mul_of_prime_of_not_dvd isPrime47 hcop, hx]
private theorem expand2037248 {u : ℕ} (hu : u.totient = 128) :
    (16309*u).totient = 2037248 := by
  have hx := expand5888 hu
  have hcop : ¬ 347 ∣ 47*u := by
    intro h
    have hz := Nat.totient_dvd_of_dvd h
    rw [Nat.totient_prime isPrime347, hx] at hz
    exact (by decide : ¬ 347-1 ∣ 5888) hz
  rw [show (16309 : ℕ) = 347*47 by decide, Nat.mul_assoc,
    Nat.totient_mul_of_prime_of_not_dvd isPrime347 hcop, hx]
private theorem expand2416176128 {u : ℕ} (hu : u.totient = 128) :
    (19358783*u).totient = 2416176128 := by
  have hx := expand2037248 hu
  have hcop : ¬ 1187 ∣ 16309*u := by
    intro h
    have hz := Nat.totient_dvd_of_dvd h
    rw [Nat.totient_prime isPrime1187, hx] at hz
    exact (by decide : ¬ 1187-1 ∣ 2037248) hz
  rw [show (19358783 : ℕ) = 1187*16309 by decide, Nat.mul_assoc,
    Nat.totient_mul_of_prime_of_not_dvd isPrime1187 hcop, hx]
private theorem expand3300496590848 {u : ℕ} (hu : u.totient = 128) :
    (26463456361*u).totient = 3300496590848 := by
  have hx := expand2416176128 hu
  have hcop : ¬ 1367 ∣ 19358783*u := by
    intro h
    have hz := Nat.totient_dvd_of_dvd h
    rw [Nat.totient_prime isPrime1367, hx] at hz
    exact (by decide : ¬ 1367-1 ∣ 2416176128) hz
  rw [show (26463456361 : ℕ) = 1367*19358783 by decide, Nat.mul_assoc,
    Nat.totient_mul_of_prime_of_not_dvd isPrime1367 hcop, hx]
private theorem expand17776474638307328 {u : ℕ} (hu : u.totient = 128) :
    (142558639416707*u).totient = 17776474638307328 := by
  have hx := expand3300496590848 hu
  have hcop : ¬ 5387 ∣ 26463456361*u := by
    intro h
    have hz := Nat.totient_dvd_of_dvd h
    rw [Nat.totient_prime isPrime5387, hx] at hz
    exact (by decide : ¬ 5387-1 ∣ 3300496590848) hz
  rw [show (142558639416707 : ℕ) = 5387*26463456361 by decide, Nat.mul_assoc,
    Nat.totient_mul_of_prime_of_not_dvd isPrime5387 hcop, hx]
private theorem expand225031788046194762702848 {u : ℕ} (hu : u.totient = 128) :
    (1804645111940993161669*u).totient = 225031788046194762702848 := by
  have hx := expand17776474638307328 hu
  have hcop : ¬ 12658967 ∣ 142558639416707*u := by
    intro h
    have hz := Nat.totient_dvd_of_dvd h
    rw [Nat.totient_prime isPrime12658967, hx] at hz
    exact (by decide : ¬ 12658967-1 ∣ 17776474638307328) hz
  rw [show (1804645111940993161669 : ℕ) = 12658967*142558639416707 by decide, Nat.mul_assoc,
    Nat.totient_mul_of_prime_of_not_dvd isPrime12658967 hcop, hx]
private theorem expand154783809649342591634564440506368 {u : ℕ} (hu : u.totient = 128) :
    (1241290611973685379231859437023*u).totient = 154783809649342591634564440506368 := by
  have hx := expand225031788046194762702848 hu
  have hcop : ¬ 687830867 ∣ 1804645111940993161669*u := by
    intro h
    have hz := Nat.totient_dvd_of_dvd h
    rw [Nat.totient_prime isPrime687830867, hx] at hz
    exact (by decide : ¬ 687830867-1 ∣ 225031788046194762702848) hz
  rw [show (1241290611973685379231859437023 : ℕ) = 687830867*1804645111940993161669 by decide, Nat.mul_assoc,
    Nat.totient_mul_of_prime_of_not_dvd isPrime687830867 hcop, hx]
/-- Least preimage of the starting value used by the disjoint two-choice block. -/
theorem least5888 : IsLeast {n : ℕ | n.totient = 5888} 11985 := by
  refine ⟨expand5888 (u := 255) (by decide +kernel), ?_⟩
  intro n hn
  obtain ⟨u,hu,h⟩ := fiber5888 hn
  rw [h]
  exact Nat.mul_le_mul_left 47 (base_min hu)

/-- The complete fiber consists of one common multiple of each preimage of 128. -/
theorem two_block_fiber {n : ℕ} : n.totient = 154783809649342591634564440506368 ↔
    ∃ u, u.totient = 128 ∧ n = 1241290611973685379231859437023*u := by
  refine ⟨fiber154783809649342591634564440506368, ?_⟩
  rintro ⟨u,hu,rfl⟩
  exact expand154783809649342591634564440506368 hu

/-- Exact least preimage after two consecutive increases above the cited example. -/
theorem two_block_least : IsLeast {n : ℕ | n.totient = 154783809649342591634564440506368} 316529106053289771704124156440865 := by
  refine ⟨two_block_fiber.mpr ⟨255, by decide +kernel, by decide⟩, ?_⟩
  intro n hn
  obtain ⟨u,hu,h⟩ := two_block_fiber.mp hn
  rw [h]
  exact Nat.mul_le_mul_left 1241290611973685379231859437023 (base_min hu)

end Erdos51Progress
