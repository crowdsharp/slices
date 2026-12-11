import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Legendre Polynomial L²-Norm Decay: Degree n vs. 2/(2n + 1) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧ ∃ (n : ℕ), 1 ≤ n ∧ x ≤ (n : ℝ) ∧ (∫ t in (-1 : ℝ)..1, ((1 / ((2 ^ n * Nat.factorial n : ℕ) : ℝ)) * (deriv^[n] (fun u : ℝ => (u ^ 2 - 1) ^ n) t)) ^ 2) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private noncomputable def polynomial (coeff : ℕ → ℝ) (size : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range size, coeff i * t^i

private theorem smooth_polynomial (coeff : ℕ → ℝ) (size : ℕ) :
    ContDiff ℝ ⊤ (polynomial coeff size) := by
  induction size with
  | zero =>
    have he : polynomial coeff 0 = fun _ => 0 := by funext x; simp [polynomial]
    rw [he]
    exact contDiff_const
  | succ size ih =>
    have he : polynomial coeff (size+1) =
        fun t => polynomial coeff size t + coeff size * t^size := by
      funext t
      exact Finset.sum_range_succ _ _
    rw [he]
    exact ih.add (contDiff_const.mul (contDiff_id.pow _))

private theorem derivative_polynomial (coeff : ℕ → ℝ) (size steps : ℕ) (t : ℝ) :
    iteratedDeriv steps (polynomial coeff size) t =
      ∑ i ∈ Finset.range size, coeff i * (i.descFactorial steps : ℝ) * t^(i-steps) := by
  induction size with
  | zero =>
    have he : polynomial coeff 0 = fun _ => 0 := by funext x; simp [polynomial]
    rw [he]
    simp
  | succ size ih =>
    have he : polynomial coeff (size+1) =
        fun t => polynomial coeff size t + coeff size * t^size := by
      funext x
      exact Finset.sum_range_succ _ _
    have hs : ContDiff ℝ ⊤ (fun x : ℝ => coeff size * x^size) :=
      contDiff_const.mul (contDiff_id.pow size)
    rw [he, iteratedDeriv_fun_add ((smooth_polynomial coeff size).of_le le_top).contDiffAt
      (hs.of_le le_top).contDiffAt,
      ih, iteratedDeriv_const_mul_field, iteratedDeriv_pow, Finset.sum_range_succ]
    ring

private theorem integrate_polynomial (coeff : ℕ → ℝ) (size : ℕ) :
    (∫ t in (-1:ℝ)..1, polynomial coeff size t) =
      ∑ i ∈ Finset.range size, coeff i * ((1:ℝ)^ (i+1) - (-1:ℝ)^(i+1)) / (i+1:ℕ) := by
  unfold polynomial
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    ring
  · intro i hi
    exact (continuous_const.mul (continuous_id.pow i)).intervalIntegrable _ _
private noncomputable def originalCoeff : ℕ → ℝ
  | 0 => (1/1:ℝ)
  | 2 => (-20/1:ℝ)
  | 4 => (190/1:ℝ)
  | 6 => (-1140/1:ℝ)
  | 8 => (4845/1:ℝ)
  | 10 => (-15504/1:ℝ)
  | 12 => (38760/1:ℝ)
  | 14 => (-77520/1:ℝ)
  | 16 => (125970/1:ℝ)
  | 18 => (-167960/1:ℝ)
  | 20 => (184756/1:ℝ)
  | 22 => (-167960/1:ℝ)
  | 24 => (125970/1:ℝ)
  | 26 => (-77520/1:ℝ)
  | 28 => (38760/1:ℝ)
  | 30 => (-15504/1:ℝ)
  | 32 => (4845/1:ℝ)
  | 34 => (-1140/1:ℝ)
  | 36 => (190/1:ℝ)
  | 38 => (-20/1:ℝ)
  | 40 => (1/1:ℝ)
  | _ => 0
private noncomputable def squaredCoeff : ℕ → ℝ
  | 0 => (2133423721/68719476736:ℝ)
  | 2 => (-224009490705/17179869184:ℝ)
  | 4 => (62498647906695/34359738368:ℝ)
  | 6 => (-1725993125882025/17179869184:ℝ)
  | 8 => (201322929533851125/68719476736:ℝ)
  | 10 => (-223827819008038245/4294967296:ℝ)
  | 12 => (5293700542271866725/8589934592:ℝ)
  | 14 => (-22002688783531395225/4294967296:ℝ)
  | 16 => (1068521364462109583025/34359738368:ℝ)
  | 18 => (-1215933264058747409175/8589934592:ℝ)
  | 20 => (8452792019097407066085/17179869184:ℝ)
  | 22 => (-11350668401585559221175/8589934592:ℝ)
  | 24 => (94812984825785388551025/34359738368:ℝ)
  | 26 => (-19266501471041637437625/4294967296:ℝ)
  | 28 => (48553884256220478865125/8589934592:ℝ)
  | 30 => (-23454788354901804579525/4294967296:ℝ)
  | 32 => (272553264603827384995125/68719476736:ℝ)
  | 34 => (-35975008169896537751625/17179869184:ℝ)
  | 36 => (26055983602724376522375/34359738368:ℝ)
  | 38 => (-2892881768002714112625/17179869184:ℝ)
  | 40 => (1187604094232693162025/68719476736:ℝ)
  | _ => 0

private theorem original_polynomial :
    (fun t : ℝ => (t^2-1)^20) = polynomial originalCoeff 41 := by
  funext t
  norm_num [polynomial, originalCoeff, Finset.sum_range_succ]
  ring

set_option maxHeartbeats 2200000 in
private theorem squared_polynomial (t : ℝ) :
    ((1 / (((2 ^ 20 * Nat.factorial 20):ℕ):ℝ)) *
      (deriv^[20] (fun u : ℝ => (u^2-1)^20) t))^2 = polynomial squaredCoeff 41 t := by
  rw [← iteratedDeriv_eq_iterate, original_polynomial, derivative_polynomial]
  norm_num [polynomial, originalCoeff, squaredCoeff, Finset.sum_range_succ,
    Nat.factorial_succ, Nat.descFactorial_succ]
  ring

theorem target_point : pareto_pred (20) (2/41) := by
  refine ⟨by norm_num, by norm_num, 20, by decide, by norm_num,?_⟩
  calc
    _ = ∫ t in (-1:ℝ)..1, polynomial squaredCoeff 41 t := by
      apply intervalIntegral.integral_congr
      exact fun t _ => squared_polynomial t
    _ ≤ _ := by
      rw [integrate_polynomial]
      norm_num [squaredCoeff,Finset.sum_range_succ]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
