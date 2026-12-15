import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-sbm-fiedler-poincare-a11-b14-g13-19/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-sbm-fiedler-poincare-a11-b14-g13-19` — Spectral Graph Theory · Planted Block Models):
    Planted Two-Cluster Block Graph (11, 14) Fiedler–Poincaré Constant at Conductance γ = 13/19.
    Exact inverse Fiedler eigenvalue C* = p/(q(a+b)) = 19/325 for a two-cluster block graph of sizes (11, 14) with cross conductance 13/19, sharpening the unpooled single-side bound p/(qa) = 19/143. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (u : Fin 11 → ℝ) (v : Fin 14 → ℝ),
    (∑ i : Fin 11, u i) + (∑ j : Fin 14, v j) = 0 →
    (∑ i : Fin 11, (u i) ^ 2) + (∑ j : Fin 14, (v j) ^ 2) ≤
      C * ((∑ i₁ : Fin 11, ∑ i₂ : Fin 11, (u i₁ - u i₂) ^ 2) +
        (∑ j₁ : Fin 14, ∑ j₂ : Fin 14, (v j₁ - v j₂) ^ 2) +
        ((13 : ℝ) / (19 : ℝ)) * (∑ i : Fin 11, ∑ j : Fin 14, (u i - v j) ^ 2))

private theorem blockDifferenceSum {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (∑ i, ∑ j, (u i - v j)^2) =
    (n : ℝ)*(∑ i, (u i)^2) + (m : ℝ)*(∑ j, (v j)^2) -
      2*(∑ i, u i)*(∑ j, v j) := by
  have hj (i : Fin m) :
      (∑ j, (u i-v j)^2) =
        (n : ℝ)*(u i)^2 - (2*u i)*(∑ j, v j) + ∑ j, (v j)^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  simp_rw [hj, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem target_bound : target_pred (19/325) := by
  refine ⟨by norm_num, ?_⟩
  intro u v hm
  have hu : 0 ≤ ∑ i : Fin 11, ∑ j : Fin 11, (u i - u j)^2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hv : 0 ≤ ∑ i : Fin 14, ∑ j : Fin 14, (v i - v j)^2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hsum :
      (∑ i : Fin 11, ∑ j : Fin 11, (u i - u j)^2) +
      (∑ i : Fin 14, ∑ j : Fin 14, (v i - v j)^2) +
      2*(∑ i : Fin 11, ∑ j : Fin 14, (u i - v j)^2) =
        (2 * (25 : ℝ)) * ((∑ i : Fin 11, (u i)^2) + (∑ j : Fin 14, (v j)^2)) := by
    rw [blockDifferenceSum u u, blockDifferenceSum v v, blockDifferenceSum u v]
    norm_num only [Nat.cast_ofNat]
    have hmean := congrArg (fun z : ℝ => z^2) hm
    nlinarith only [hmean]
  nlinarith only [hu, hv, hsum]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
