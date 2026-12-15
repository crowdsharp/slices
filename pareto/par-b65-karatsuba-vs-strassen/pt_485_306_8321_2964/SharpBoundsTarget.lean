import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

set_option maxRecDepth 4096
set_option exponentiation.threshold 10000

private def leftWeights : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![
    ![![1, 0], ![0, 1]],
    ![![0, 0], ![1, 1]],
    ![![1, 0], ![0, 0]],
    ![![0, 0], ![0, 1]],
    ![![1, 1], ![0, 0]],
    ![![-1, 0], ![1, 0]],
    ![![0, 1], ![0, -1]]
  ]

private def rightWeights : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![
    ![![1, 0], ![0, 1]],
    ![![1, 0], ![0, 0]],
    ![![0, 1], ![0, -1]],
    ![![-1, 0], ![1, 0]],
    ![![0, 0], ![0, 1]],
    ![![1, 1], ![0, 0]],
    ![![0, 0], ![1, 1]]
  ]

private def outputWeights : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![
    ![![1, 0], ![0, 1]],
    ![![0, 0], ![1, -1]],
    ![![0, 1], ![0, 1]],
    ![![1, 0], ![1, 0]],
    ![![-1, 1], ![0, 0]],
    ![![0, 0], ![0, 1]],
    ![![1, 0], ![0, 0]]
  ]

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b65-karatsuba-vs-strassen`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Divide-and-Conquer Multiplication Exponent Frontier: Karatsuba c₁ vs. Strassen c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧ (3 : ℝ) ≤ (2 : ℝ) ^ c1 ∧ ∃ (U V W : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ), (7 : ℝ) ≤ (2 : ℝ) ^ c2 ∧ ∀ (A B : Matrix (Fin 2) (Fin 2) ℤ) (i k : Fin 2), (A * B) i k = ∑ t : Fin 7, (∑ a, ∑ b, U t a b * A a b) * (∑ b, ∑ c, V t b c * B b c) * W t i k

private theorem boundOfPowers (m p q : ℕ) (hq : 0 < q)
    (h : m^q ≤ 2^p) : (m : ℝ) ≤ (2 : ℝ)^((p : ℝ)/(q : ℝ)) := by
  have hr : (m : ℝ)^q ≤ (2 : ℝ)^p := by exact_mod_cast h
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have he : ((2 : ℝ)^((p : ℝ)/(q : ℝ)))^q = (2 : ℝ)^p := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      div_mul_cancel₀ _ hqR, Real.rpow_natCast]
  by_contra! hbad
  have hpow := pow_lt_pow_left₀ hbad (Real.rpow_nonneg (by norm_num) _) hq.ne'
  rw [he] at hpow
  exact (not_lt_of_ge hr) hpow

theorem target_point : pareto_pred (485/306) (8321/2964) := by
  refine ⟨by norm_num, by norm_num, ?_, leftWeights, rightWeights, outputWeights, ?_, ?_⟩
  · exact boundOfPowers 3 485 306 (by decide) (of_decide_eq_true rfl)
  · exact boundOfPowers 7 8321 2964 (by decide) (of_decide_eq_true rfl)
  · intro A B i k
    fin_cases i <;> fin_cases k <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, leftWeights, rightWeights, outputWeights] <;>
      ring

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
