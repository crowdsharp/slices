import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Divisor Function Sandwich: 2^{ω(n)} ≤ c₁ d(n) & d(n) ≤ c₂ √n -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧ ∀ n : ℕ, 1 ≤ n →
    ((2 : ℝ) ^ n.primeFactors.card) ≤ c1 * ((Nat.divisors n).card : ℝ) ∧
    ((Nat.divisors n).card : ℝ) ≤ c2 * Real.sqrt (n : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private noncomputable def weight (p : ℕ) : ℝ :=
  if p = 2 then 9/4 else if p = 3 then 4/3 else 1

private theorem weight_ge_one (p : ℕ) : 1 ≤ weight p := by
  unfold weight
  split_ifs <;> norm_num

private theorem primePowerFactor (p e : ℕ) (hp : 2 ≤ p) :
    ((e:ℝ)+1)^2 ≤ weight p * (p:ℝ)^e := by
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp
  induction e with
  | zero => simpa using weight_ge_one p
  | succ e ih =>
    by_cases he : 2 ≤ e
    · have heR : (2:ℝ) ≤ e := by exact_mod_cast he
      have hnext : ((e:ℝ)+2)^2 ≤ 2*((e:ℝ)+1)^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr heR)
          (show (0:ℝ) ≤ e+2 by positivity)]
      push_cast
      rw [show (e:ℝ)+1+1 = e+2 by ring, pow_succ]
      calc
        _ ≤ 2*((e:ℝ)+1)^2 := hnext
        _ ≤ 2*(weight p*(p:ℝ)^e) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ (p:ℝ)*(weight p*(p:ℝ)^e) := mul_le_mul_of_nonneg_right hpR
          (mul_nonneg ((by norm_num : (0:ℝ)≤1).trans (weight_ge_one p)) (by positivity))
        _ = _ := by ring
    · have he' : e=0 ∨ e=1 := by omega
      rcases he' with rfl | rfl
      · by_cases h2 : p=2
        · subst p
          norm_num [weight]
        by_cases h3 : p=3
        · subst p
          norm_num [weight]
        have hp4 : (4:ℝ) ≤ p := by exact_mod_cast (show 4≤p by omega)
        norm_num [weight,h2,h3] at *
        exact hp4
      · by_cases h2 : p=2
        · subst p
          norm_num [weight]
        by_cases h3 : p=3
        · subst p
          norm_num [weight]
        have hp3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3≤p by omega)
        have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hp3 2
        norm_num [weight,h2,h3] at hsq ⊢
        exact hsq

private theorem weight_product (s : Finset ℕ) : (∏ p ∈ s, weight p) ≤ 3 := by
  let t : Finset ℕ := {2,3}
  have ht : (∏ p ∈ s∩t, weight p) = ∏ p ∈ s, weight p := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hnp
    have hpt : p ∉ t := fun h => hnp (Finset.mem_inter.mpr ⟨hp,h⟩)
    have h2 : p ≠ 2 := fun h => hpt (by simp [t,h])
    have h3 : p ≠ 3 := fun h => hpt (by simp [t,h])
    simp [weight,h2,h3]
  rw [← ht]
  calc
    _ ≤ ∏ p ∈ t, weight p :=
      Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
        (fun p _ => zero_le_one.trans (weight_ge_one p))
        (fun p _ _ => weight_ge_one p)
    _ = 3 := by norm_num [t,weight,Finset.prod_insert]

theorem divisorSquareUpper {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.card:ℝ)^2 ≤ 3*(n:ℝ) := by
  have hfac : (∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p)) = n := by
    exact_mod_cast (Nat.prod_factorization_pow_eq_self hn)
  rw [Nat.card_divisors hn, Nat.cast_prod, ← Finset.prod_pow]
  push_cast
  calc
    _ ≤ ∏ p ∈ n.primeFactors, weight p*(p:ℝ)^(n.factorization p) :=
      Finset.prod_le_prod₀ (fun p _ => sq_nonneg _) (fun p hp =>
        primePowerFactor p _ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = (∏ p ∈ n.primeFactors, weight p)*(n:ℝ) := by rw [Finset.prod_mul_distrib,hfac]
    _ ≤ _ := mul_le_mul_of_nonneg_right (weight_product _) (Nat.cast_nonneg _)

theorem target_point : pareto_pred (1:ℝ) (17320508075688773/10000000000000000) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  constructor
  · rw [one_mul, Nat.card_divisors hn0,Nat.cast_prod,← Finset.prod_const]
    push_cast
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
    have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (by simpa using hp))
    exact_mod_cast (show 2≤n.factorization p+1 by omega)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (divisorSquareUpper hn0).trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n))

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
