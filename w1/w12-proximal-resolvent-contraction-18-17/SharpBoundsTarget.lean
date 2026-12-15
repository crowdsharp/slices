import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-proximal-resolvent-contraction-18-17` — Monotone Operators · Proximal-Point Resolvent Theory):
    Rockafellar Proximal-Point Resolvent Squared Contraction Constant at Gain γμ = 18/17.
    R. T. Rockafellar's (1976) exact squared resolvent contraction factor 1/(1+γμ)² = 289/1225 at step gain γμ = 18/17, strictly improving the linear firm-nonexpansiveness bound 1/(1+2γμ) = 17/53. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (d : ℕ) (u v gu gv : Fin d → ℝ),
    ((18 : ℝ) / (17 : ℝ)) * (∑ i : Fin d, (u i - v i) ^ 2) ≤ (∑ i : Fin d, (gu i - gv i) * (u i - v i)) →
    (∑ i : Fin d, (u i - v i) ^ 2) ≤ C * (∑ i : Fin d, ((u i + gu i) - (v i + gv i)) ^ 2)

end SharpBounds

namespace SharpBounds
/- @donor: squared-resolvent-sum-of-squares | Sharp squared contraction from a finite strong monotonicity inequality -/
theorem squared_resolvent_contraction {d : ℕ} (t : ℝ) (ht : 0 ≤ t)
    (a b : Fin d → ℝ)
    (hmono : t * (∑ i, (a i)^2) ≤ ∑ i, b i * a i) :
    (∑ i, (a i)^2) ≤ (1 / (1 + t)^2) * (∑ i, (a i + b i)^2) := by
  have hterm (i : Fin d) :
      (1 - t^2) * (a i)^2 + (2 * (1 + t)) * (b i * a i) ≤ (a i + b i)^2 := by
    nlinarith only [sq_nonneg (b i - t * a i)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hscaled := mul_le_mul_of_nonneg_left hmono (by linarith : 0 ≤ 2 * (1 + t))
  have hfactor : 0 < (1 + t)^2 := pow_pos (by linarith) _
  calc
    _ ≤ (∑ i, (a i + b i)^2) / (1 + t)^2 :=
      (le_div_iff₀ hfactor).2 (by nlinarith only [hsum, hscaled])
    _ = _ := by rw [div_eq_mul_inv, one_div, mul_comm]

example (a b : Fin 1 → ℝ)
    (h : (1 : ℝ) * (∑ i, (a i)^2) ≤ ∑ i, b i * a i) :
    (∑ i, (a i)^2) ≤ (1 / 4 : ℝ) * (∑ i, (a i + b i)^2) := by
  have hbound := squared_resolvent_contraction 1 (by norm_num) a b h
  norm_num at hbound ⊢
  exact hbound
/- @end_donor -/

theorem target_bound : target_pred (289/1225 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro d u v gu gv h
  have hcontract := squared_resolvent_contraction (18/17 : ℝ) (by norm_num)
    (fun i => u i - v i) (fun i => gu i - gv i) (by
      simpa only [show (18 : ℝ) / 17 = (18/17 : ℝ) by norm_num] using h)
  have heq (i : Fin d) : (u i - v i) + (gu i - gv i) =
      (u i + gu i) - (v i + gv i) := by ring
  simpa only [heq, show (1 / (1 + (18/17 : ℝ))^2) = (289/1225 : ℝ) by norm_num]
    using hcontract

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) :
    (289/1225 : ℝ) ≤ C := by
  have hw := h.2 1 (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ))
    (fun _ => (18/17 : ℝ)) (fun _ => (0 : ℝ)) (by norm_num [Fin.sum_univ_one])
  norm_num [Fin.sum_univ_one] at hw
  linarith only [hw]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
