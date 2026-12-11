import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Unweighted Star Graph S_{m+1} Exact Laplacian Spectral Gap (λ₁ = 1 for All m ≥ 2) (`aldous-star-graph-spectral-gap`):
    Exact Rayleigh-quotient spectral gap of unweighted star graphs S_{m+1} (m ≥ 2), serving as the hub-reduction anchor of CLR. -/
def target_prop (C : ℝ) : Prop :=
  (∀ {m : ℕ}, 2 ≤ m → ∀ f : Fin (m + 1) → ℝ,
    (∑ v : Fin (m + 1), f v = 0) →
    C * (∑ v : Fin (m + 1), (f v) ^ 2) ≤ ∑ i : Fin m, (f 0 - f i.succ) ^ 2) ∧
  C ≤ 1

end SharpBounds

namespace SharpBounds
private theorem starEnergy {m : ℕ} (f : Fin (m + 1) → ℝ)
    (hf : ∑ v : Fin (m + 1), f v = 0) :
    ∑ i : Fin m, (f 0 - f i.succ) ^ 2 =
      ((m + 1 : ℕ) : ℝ) * (f 0) ^ 2 + ∑ v : Fin (m + 1), (f v) ^ 2 := by
  rw [Fin.sum_univ_succ] at hf ⊢
  have htail : (∑ i : Fin m, f i.succ) = - f 0 := by linarith
  calc
    _ = ∑ i : Fin m, ((f 0) ^ 2 - (2 * f 0) * f i.succ + (f i.succ)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, htail, Nat.cast_add, Nat.cast_one]
      ring

theorem target_bound : target_prop (1) := by
  refine ⟨?_, le_rfl⟩
  intro m hm f hf
  rw [one_mul, starEnergy f hf]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) (sq_nonneg _))
end SharpBounds

#print axioms SharpBounds.target_bound
