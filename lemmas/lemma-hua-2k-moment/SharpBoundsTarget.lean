import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped ComplexConjugate
namespace CrowdSharp.Lemmas

/-- Parseval base case (k = 1) of Hua's lemma: ∫₀¹ |∑_{n=1}^N e(α n)|² dα = N. -/
def hua_parseval_base_spec : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
    (∫ α in Set.Icc (0 : ℝ) 1,
      ‖∑ n ∈ Finset.Icc 1 N, Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (n : ℂ))‖ ^ 2) = (N : ℝ)

theorem target_lemma : hua_parseval_base_spec := by
  classical
  intro N hN
  let F := fun (n : ℕ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ))
  let I := Finset.Icc 1 N
  have orth (n m : ℕ) :
      (∫ x in Set.Icc (0:ℝ) 1, F n x * conj (F m x)) = if n=m then 1 else 0 := by
    let c : ℂ := ((n:ℂ)-(m:ℂ))*(2*Real.pi*Complex.I)
    have prod (x : ℝ) : F n x * conj (F m x) = Complex.exp (c*x) := by
      dsimp [F,c]
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp [show conj (2 : ℂ) = 2 by exact map_ofNat _ _]
      ring
    simp_rw [prod]
    by_cases eq : n=m
    · subst m
      simp [c]
    · have hn : (n:ℂ) ≠ (m:ℂ) := by exact_mod_cast eq
      have hc : c ≠ 0 := by
        dsimp [c]
        exact mul_ne_zero (sub_ne_zero.mpr hn) (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      have ec : Complex.exp c = 1 := by
        convert Complex.exp_int_mul_two_pi_mul_I ((n:ℤ)-m) using 1 <;> push_cast <;> dsimp [c] <;> ring
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_exp_mul_complex hc]
      simp [eq,ec]
  have cont (n m : ℕ) : Continuous (fun x => F n x * conj (F m x)) := by dsimp [F]; fun_prop
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  change (∫ x in Set.Icc (0:ℝ) 1, ((‖∑ n ∈ I, F n x‖ ^ 2 : ℝ) : ℂ)) = _
  have expand (x : ℝ) : ((‖∑ n ∈ I, F n x‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ I, ∑ m ∈ I, F n x * conj (F m x) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [expand]
  rw [MeasureTheory.integral_finsetSum]
  · have inner (n : ℕ) : (∫ x in Set.Icc (0:ℝ) 1, ∑ m ∈ I, F n x * conj (F m x)) = ∑ m ∈ I, if n=m then (1:ℂ) else 0 := by
      rw [MeasureTheory.integral_finsetSum]
      · simp_rw [orth]
      · exact fun i _ => (cont n i).integrableOn_Icc
    simp_rw [inner]
    calc
      (∑ n ∈ I, ∑ m ∈ I, if n=m then (1:ℂ) else 0) = ∑ _n ∈ I, (1:ℂ) := by
        apply Finset.sum_congr rfl
        intro n hn
        simp [Finset.sum_ite_eq,hn]
      _ = _ := by simp [I]
  · intro n _
    exact (continuous_finsetSum _ (fun m _ => cont n m)).integrableOn_Icc

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
