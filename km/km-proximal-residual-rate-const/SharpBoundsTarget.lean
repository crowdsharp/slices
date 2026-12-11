import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Krasnosel'skii–Mann / Proximal Point Squared Residual Rate (min_{t<T} ‖x_t − x_{t+1}‖₂² ≤ C · R² / T) (`km-proximal-residual-rate-const`):
    Exact sharp O(1/T) squared fixed-point residual constant C = 1 for firmly nonexpansive / proximal-point iterations. -/
def KmProximalResidualRateConstBound (C : ℝ) : Prop :=
  ∀ (T d : ℕ) (x : Fin (T + 1) → Fin d → ℝ) (x_star : Fin d → ℝ),
    1 ≤ T →
    (∀ t : Fin T,
      (∑ j : Fin d, (x t.succ j - x_star j) ^ 2) +
      (∑ j : Fin d, (x t.castSucc j - x t.succ j) ^ 2) ≤
      (∑ j : Fin d, (x t.castSucc j - x_star j) ^ 2)) →
    ∃ t : Fin T,
      (∑ j : Fin d, (x t.castSucc j - x t.succ j) ^ 2) ≤
        (C * ∑ j : Fin d, (x 0 j - x_star j) ^ 2) / (T : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : KmProximalResidualRateConstBound (1) := by
  intro T d x z hT step
  let E (t : Fin (T+1)) := ∑ j, (x t j-z j)^2
  let R (t : Fin T) := ∑ j, (x t.castSucc j-x t.succ j)^2
  have drop := Finset.sum_le_sum (s:=Finset.univ) (fun (t : Fin T) _ =>
    (show E t.succ + R t ≤ E t.castSucc from step t))
  rw [Finset.sum_add_distrib] at drop
  have tel := (Fin.sum_univ_succ E).symm.trans (Fin.sum_univ_castSucc E)
  have last : 0 ≤ E (Fin.last T) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have total : ∑ t, R t ≤ E 0 := by linarith
  simp only [one_mul]
  change ∃ t, R t ≤ E 0 / (T : ℝ)
  by_contra! bad
  letI : Nonempty (Fin T) := ⟨⟨0,by omega⟩⟩
  have gt := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun t _ => bad t)
  have ht : (0:ℝ)<T := by exact_mod_cast (show 0<T by omega)
  simp [ht.ne',mul_div_cancel₀] at gt
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
