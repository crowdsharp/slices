import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-proximal-resolvent-contraction-11-1` — Monotone Operators · Proximal-Point Resolvent Theory):
    Rockafellar Proximal-Point Resolvent Squared Contraction Constant at Gain γμ = 11/1.
    R. T. Rockafellar's (1976) exact squared resolvent contraction factor 1/(1+γμ)² = 1/144 at step gain γμ = 11/1, strictly improving the linear firm-nonexpansiveness bound 1/(1+2γμ) = 1/23. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (d : ℕ) (u v gu gv : Fin d → ℝ),
    ((11 : ℝ) / (1 : ℝ)) * (∑ i : Fin d, (u i - v i) ^ 2) ≤ (∑ i : Fin d, (gu i - gv i) * (u i - v i)) →
    (∑ i : Fin d, (u i - v i) ^ 2) ≤ C * (∑ i : Fin d, ((u i + gu i) - (v i + gv i)) ^ 2)

end SharpBounds

namespace SharpBounds
theorem squared_resolvent {d : ℕ} {g : ℝ} (hg : 0 ≤ g) (u v gu gv : Fin d → ℝ)
    (h : g * (∑ i, (u i - v i)^2) ≤ ∑ i, (gu i - gv i) * (u i - v i)) :
    (∑ i, (u i - v i)^2) ≤ 1 / (1+g)^2 * (∑ i, ((u i + gu i) - (v i + gv i))^2) := by
  let a (i : Fin d) := u i - v i
  let b (i : Fin d) := gu i - gv i
  change g * (∑ i, a i^2) ≤ ∑ i, b i * a i at h
  have he :
      (∑ i : Fin d, ((u i + gu i) - (v i + gv i))^2) =
        (1+g)^2 * (∑ i, a i^2) +
        (2*(1+g)) * ((∑ i, b i * a i) - g * (∑ i, a i^2)) +
        (∑ i, (b i - g*a i)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a, b]
    ring
  have hcross := mul_nonneg (show 0 ≤ 2*(1+g) by positivity) (sub_nonneg.mpr h)
  have hrest : 0 ≤ ∑ i : Fin d, (b i - g*a i)^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have ht : (1+g)^2 * (∑ i, a i^2) ≤
      (∑ i : Fin d, ((u i + gu i) - (v i + gv i))^2) := by
    rw [he]
    linarith only [hcross,hrest]
  have hp : 0 < (1+g)^2 := by positivity
  change (∑ i, a i^2) ≤ 1 / (1+g)^2 * _
  rw [div_mul_eq_mul_div, one_mul]
  exact (le_div_iff₀ hp).2 (by simpa only [mul_comm] using ht)

theorem target_bound : target_pred (1/144 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro d u v gu gv h
  have hc := squared_resolvent (g := (11 / 1 : ℝ)) (by norm_num) u v gu gv h
  norm_num at hc ⊢
  exact hc

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (1/144 : ℝ) ≤ C := by
  have hv := h.2 1 (fun _ => 1) (fun _ => 0) (fun _ => (11 / 1 : ℝ)) (fun _ => 0) (by norm_num [Fin.sum_univ_one])
  norm_num [Fin.sum_univ_one] at hv
  linarith only [hv]
end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
