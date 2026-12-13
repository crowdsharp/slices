import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/- @donor: central-binomial-square-envelope | The central binomial square is at most 16^n divided by 3n+1. -/
namespace CrowdSharp.Pareto

theorem centralBinom_square_bound (n : ℕ) :
    (3 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ)^2 ≤ (16 : ℝ)^n := by
  induction n with
  | zero => norm_num [Nat.centralBinom_zero]
  | succ n ih =>
    let a : ℝ := n
    let v : ℝ := Nat.centralBinom n
    let w : ℝ := Nat.centralBinom (n+1)
    have ha : 0 ≤ a := Nat.cast_nonneg _
    have hpos : 0 < (a+1)^2 := sq_pos_of_pos (by linarith)
    have hstep : (a+1)*w = 2*(2*a+1)*v := by
      dsimp only [a,v,w]
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hcoef : (3*a+4)*(2*(2*a+1))^2 ≤ 16*(3*a+1)*(a+1)^2 := by
      nlinarith only [ha]
    have hscaled : (a+1)^2 * ((3*(a+1)+1)*w^2) ≤ (a+1)^2 * (16 : ℝ)^(n+1) := calc
      _ = (3*a+4)*((a+1)*w)^2 := by ring
      _ = ((3*a+4)*(2*(2*a+1))^2)*v^2 := by rw [hstep]; ring
      _ ≤ (16*(3*a+1)*(a+1)^2)*v^2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = (a+1)^2 * (16*((3*a+1)*v^2)) := by ring
      _ ≤ _ := by
        rw [pow_succ (16 : ℝ) n, mul_comm ((16 : ℝ)^n) 16]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (by norm_num)) (sq_nonneg _)
    simpa only [a,w,Nat.cast_succ] using le_of_mul_le_mul_left hscaled hpos

example : (3 * (1 : ℝ) + 1) * (Nat.centralBinom 1 : ℝ)^2 ≤ (16 : ℝ)^1 :=
  centralBinom_square_bound 1

end CrowdSharp.Pareto
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b61-central-binom-squeeze`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Chebyshev Central Binomial Lower vs. Upper Squeeze Frontier (c₁, c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c2 ∧ ∀ n : ℕ, 1 ≤ n →
    c1 * ((4 : ℝ) ^ n / (2 * (n : ℝ) + 1)) ≤ (Nat.choose (2 * n) n : ℝ) ∧
    (Nat.choose (2 * n) n : ℝ) ≤ c2 * ((4 : ℝ) ^ n / Real.sqrt (3 * (n : ℝ) + 1))

theorem target_point : pareto_pred (3/2) (1) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn
  rw [← Nat.centralBinom_eq_two_mul_choose]
  constructor
  · rw [show (3/2 : ℝ) * ((4 : ℝ)^n / (2*(n : ℝ)+1)) =
      ((3/2 : ℝ)*(4 : ℝ)^n) / (2*(n : ℝ)+1) by ring]
    apply (div_le_iff₀ (by positivity : 0 < (2*(n : ℝ)+1))).2
    by_cases h4 : 4 ≤ n
    · have hp : (4 : ℝ)^n ≤ (n : ℝ) * Nat.centralBinom n := by
        exact_mod_cast (Nat.four_pow_lt_mul_centralBinom n h4).le
      have hnonneg : 0 ≤ (n : ℝ) * (Nat.centralBinom n : ℝ) := by positivity
      have hv : 0 ≤ (Nat.centralBinom n : ℝ) := Nat.cast_nonneg _
      nlinarith only [hp, hnonneg,hv]
    · interval_cases n <;> norm_num [Nat.centralBinom, Nat.choose]
  · rw [one_mul]
    have hr : 0 < Real.sqrt (3 * (n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    apply (le_div_iff₀ hr).2
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity),
      show ((4 : ℝ)^n)^2 = (16 : ℝ)^n by rw [← pow_mul, mul_comm n, pow_mul]; norm_num]
    simpa only [mul_comm] using centralBinom_square_bound n

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
