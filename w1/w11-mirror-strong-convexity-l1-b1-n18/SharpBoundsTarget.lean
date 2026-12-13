import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-mirror-strong-convexity-l1-b1-n18/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-mirror-strong-convexity-l1-b1-n18` — Convex Optimization · Non-Euclidean Strong Convexity):
    Weighted Mirror-Descent ℓ₁ Strong-Convexity Modulus in ℝ^18 (Diagonal Slope b = 1).
    Exact ‖·‖₁-strong-convexity modulus (∑_{k=0}^{17} 1/(1+1k))⁻¹ = 4084080/14274301 of the diagonally preconditioned quadratic potential ∑ (1+1k)z_k², strictly larger than unweighted 1/18. -/
def target_pred (C : ℝ) : Prop :=
  ∀ z : Fin 18 → ℝ,
    C * (∑ k : Fin 18, |z k|) ^ 2 ≤ (∑ k : Fin 18, ((1 : ℝ) + (1 : ℝ) * ((k : ℕ) : ℝ)) * (z k) ^ 2)

theorem target_bound : target_pred (4084080/14274301) := by
  unfold target_pred
  intro z
  let g (i : Fin 18) : ℝ := 1 / (1 + ((i : ℕ) : ℝ))
  have hg (i : Fin 18) (_ : i ∈ Finset.univ) : 0 < g i := by
    exact div_pos (by norm_num) (add_pos_of_pos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun i : Fin 18 => |z i|) hg
  have hsum : (∑ i, g i) = (14274301/4084080 : ℝ) := by
    norm_num [g, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
  have hform : (∑ i, |z i|^2 / g i) =
      ∑ i : Fin 18, (1 + ((i : ℕ) : ℝ)) * (z i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [g]
    rw [div_div_eq_mul_div, div_one, sq_abs, mul_comm]
  rw [hform, hsum, div_eq_mul_inv,
    show (14274301/4084080 : ℝ)⁻¹ = (4084080/14274301 : ℝ) by norm_num,
    mul_comm _ (4084080/14274301 : ℝ)] at h
  simpa only [one_mul] using h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
