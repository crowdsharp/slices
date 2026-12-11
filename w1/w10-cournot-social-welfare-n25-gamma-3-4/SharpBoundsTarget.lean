/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-cournot-social-welfare-n25-gamma-3-4/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- @donor: quadratic-social-surplus-cap | Sharp finite-firm surplus under positive linear cost slope.
-/
private theorem surplus_le {n : ℕ} (q : Fin n → ℝ) (γ : ℝ)
    (hn : 0 < n) (hγ : 0 ≤ γ) :
    (∑ i, q i) - (1/2 : ℝ) * (∑ i, q i)^2 - (γ/2) * (∑ i, (q i)^2) ≤
      (n : ℝ) / (2 * ((n : ℝ) + γ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) + γ := add_pos_of_pos_of_nonneg hn' hγ
  have hcs : (∑ i, q i)^2 ≤ (n : ℝ) * ∑ i, (q i)^2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := q)
  let Q : ℝ := ∑ i, q i
  let S : ℝ := ∑ i, (q i)^2
  change Q - (1/2 : ℝ) * Q^2 - (γ/2) * S ≤ _
  have hscale : 0 < 2 * (n : ℝ) * (n + γ) := by positivity
  have hprod := mul_nonneg (mul_nonneg hγ hd.le) (sub_nonneg.mpr hcs)
  change 0 ≤ γ * (n + γ) * ((n : ℝ) * S - Q^2) at hprod
  have h := add_nonneg (sq_nonneg (((n : ℝ) + γ)*Q - n)) hprod
  have heq :
      2 * (n : ℝ) * (n + γ) * ((n : ℝ) / (2 * ((n : ℝ) + γ)) -
          (Q - (1/2 : ℝ) * Q^2 - (γ/2) * S)) =
        ((n + γ)*Q - n)^2 + γ * (n + γ) * ((n : ℝ) * S - Q^2) := by
    field_simp [hd.ne']
    ring
  rw [← heq] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hscale)

example (q : Fin 3 → ℝ) :
    (∑ i, q i) - (1/2 : ℝ) * (∑ i, q i)^2 - (2 : ℝ) * (∑ i, (q i)^2) ≤ 3/14 := by
  have h := surplus_le q 4 (by decide) (by norm_num)
  norm_num at h ⊢
  exact h
/- @end_donor -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-cournot-social-welfare-n25-gamma-3-4` — Mathematical Economics · Oligopoly Welfare Benchmarks):
    Cournot 25-Firm Quadratic-Cost Market Maximum Social Surplus (Cost Slope γ = 3/4).
    Exact Marshallian first-best social surplus n/(2(n+γ)) = 50/103 in an 25-firm industry with linear demand 1 − Q and convex cost (γ/2)q_i² at γ = 3/4. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ q : Fin 25 → ℝ,
    (∑ i : Fin 25, q i) - ((1 : ℝ) / 2) * (∑ i : Fin 25, q i) ^ 2 - ((3 : ℝ) / (8 : ℝ)) * (∑ i : Fin 25, (q i) ^ 2) ≤ C

theorem target_bound : target_pred (50/103) := by
  refine ⟨by norm_num, ?_⟩
  intro q
  have h := surplus_le q (3/4) (by decide) (by norm_num)
  norm_num at h ⊢
  exact h

end SharpBounds

#print axioms SharpBounds.target_bound
