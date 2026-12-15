import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-cournot-social-welfare-n26-gamma-3-4/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-cournot-social-welfare-n26-gamma-3-4` — Mathematical Economics · Oligopoly Welfare Benchmarks):
    Cournot 26-Firm Quadratic-Cost Market Maximum Social Surplus (Cost Slope γ = 3/4).
    Exact Marshallian first-best social surplus n/(2(n+γ)) = 52/107 in an 26-firm industry with linear demand 1 − Q and convex cost (γ/2)q_i² at γ = 3/4. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ q : Fin 26 → ℝ,
    (∑ i : Fin 26, q i) - ((1 : ℝ) / 2) * (∑ i : Fin 26, q i) ^ 2 - ((3 : ℝ) / (8 : ℝ)) * (∑ i : Fin 26, (q i) ^ 2) ≤ C

theorem target_bound : target_pred (52/107) := by
  refine ⟨by norm_num, ?_⟩
  intro q
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 26 => (1 : ℝ)) q
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_ofNat] at h
  nlinarith only [h, sq_nonneg ((∑ i : Fin 26, q i) - (104/107 : ℝ))]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
