import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/- @donor: two-block-fiedler-poincare | Sharp Poincaré bound for two complete blocks with uniform cross conductance. -/
private theorem block_cross_energy {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) :
    (∑ i, ∑ j, (u i - v j)^2) =
      (b : ℝ)*(∑ i, (u i)^2) + (a : ℝ)*(∑ j, (v j)^2) -
        2*(∑ i, u i)*(∑ j, v j) := by
  have hs (i : Fin a) (j : Fin b) :
      (u i - v j)^2 = (u i)^2 + (v j)^2 - 2*u i*v j := by ring1
  simp only [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]

theorem two_block_poincare {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) (γ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ ≤ 2) (hab : 0 < (a : ℝ) + b)
    (hmean : (∑ i, u i) + (∑ j, v j) = 0) :
    (∑ i, (u i)^2) + (∑ j, (v j)^2) ≤
      (1 / (γ * ((a : ℝ) + b))) * ((∑ i, ∑ j, (u i - u j)^2) +
        (∑ i, ∑ j, (v i - v j)^2) + γ*(∑ i, ∑ j, (u i - v j)^2)) := by
  have hmeanSq : ((∑ i, u i) + (∑ j, v j))^2 = 0 := by rw [hmean]; norm_num
  have henergy : ((∑ i, ∑ j, (u i - u j)^2) + (∑ i, ∑ j, (v i - v j)^2))/2 +
      (∑ i, ∑ j, (u i - v j)^2) =
      ((a : ℝ)+b)*((∑ i, (u i)^2)+(∑ j, (v j)^2)) := by
    rw [block_cross_energy u u, block_cross_energy v v, block_cross_energy u v]
    nlinarith only [hmeanSq]
  have huu : 0 ≤ ∑ i, ∑ j, (u i - u j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hvv : 0 ≤ ∑ i, ∑ j, (v i - v j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hextra := mul_nonneg (sub_nonneg.mpr hγ₂) (add_nonneg huu hvv)
  have hscaled := congrArg (γ * ·) henergy
  rw [div_mul_eq_mul_div, one_mul]
  apply (le_div_iff₀ (mul_pos hγ hab)).2
  nlinarith only [hscaled, hextra]

example (u v : Fin 1 → ℝ) (hmean : (∑ i, u i) + (∑ i, v i) = 0) :
    (∑ i, (u i)^2) + (∑ j, (v j)^2) ≤
      (1 / (1 * ((1 : ℝ) + 1))) * ((∑ i, ∑ j, (u i - u j)^2) +
        (∑ i, ∑ j, (v i - v j)^2) + 1*(∑ i, ∑ j, (u i - v j)^2)) :=
  two_block_poincare u v 1 (by norm_num) (by norm_num) (by norm_num) hmean
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-sbm-fiedler-poincare-a10-b11-g15-19` — Spectral Graph Theory · Planted Block Models):
    Planted Two-Cluster Block Graph (10, 11) Fiedler–Poincaré Constant at Conductance γ = 15/19.
    Exact inverse Fiedler eigenvalue C* = p/(q(a+b)) = 19/315 for a two-cluster block graph of sizes (10, 11) with cross conductance 15/19, sharpening the unpooled single-side bound p/(qa) = 19/150. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (u : Fin 10 → ℝ) (v : Fin 11 → ℝ),
    (∑ i : Fin 10, u i) + (∑ j : Fin 11, v j) = 0 →
    (∑ i : Fin 10, (u i) ^ 2) + (∑ j : Fin 11, (v j) ^ 2) ≤
      C * ((∑ i₁ : Fin 10, ∑ i₂ : Fin 10, (u i₁ - u i₂) ^ 2) +
        (∑ j₁ : Fin 11, ∑ j₂ : Fin 11, (v j₁ - v j₂) ^ 2) +
        ((15 : ℝ) / (19 : ℝ)) * (∑ i : Fin 10, ∑ j : Fin 11, (u i - v j) ^ 2))

theorem target_bound : target_pred (19/315 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro u v hmean
  have h := two_block_poincare u v (15/19 : ℝ) (by norm_num) (by norm_num) (by norm_num) hmean
  norm_num at h ⊢
  exact h

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : (19/315 : ℝ) ≤ C := by
  have h := hc.2 (fun _ => (11 : ℝ)) (fun _ => (-10 : ℝ))
    (by norm_num [Finset.sum_const, Fintype.card_fin])
  norm_num [Finset.sum_const, Fintype.card_fin] at h
  linarith only [h]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
