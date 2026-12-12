import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lp/b68-lp-prob-l1-l2/ (exclude .lake/) -/


namespace SharpBounds

/-- Probability-space `L¹ ≤ L²` monotonicity on uniform `Fin n` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (x : Fin n → ℝ), 0 < n →
    (∑ i : Fin n, |x i|) / (n : ℝ) ≤ C * Real.sqrt ((∑ i : Fin n, (x i) ^ 2) / (n : ℝ))

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro n x hn
  rw [one_mul]
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (∑ i : Fin n, |x i|) ^ 2 ≤ (∑ i : Fin n, x i ^ 2) * (n : ℝ) := by
    simpa only [mul_one, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => |x i|) (fun _ => (1 : ℝ)))
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos hp 2)).2
  calc
    _ ≤ (∑ i : Fin n, x i ^ 2) * (n : ℝ) := he
    _ = _ := by field_simp [hp.ne'] <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
