import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b60-chernoff-upper-lower-tails`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Multiplicative Chernoff Upper vs. Lower Tail Exponent Frontier (c₁, c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  (∀ δ : ℝ, 0 ≤ δ → c1 * δ ^ 2 / (2 + δ) ≤ (1 + δ) * Real.log (1 + δ) - δ) ∧
  (∀ δ : ℝ, 0 ≤ δ → δ < 1 → c2 * δ ^ 2 ≤ (1 - δ) * Real.log (1 - δ) + δ)

private theorem chernoff_upper (d : ℝ) (hd : 0 ≤ d) :
    1 * d^2/(2+d) ≤ (1+d)*Real.log (1+d)-d := by
  calc
    _ = (1+d)*(2*d/(d+2))-d := by field_simp; ring
    _ ≤ _ := sub_le_sub_right
      (mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg hd) (by linarith)) _

private theorem chernoff_lower (d : ℝ) (hd : 0 ≤ d) (h1 : d < 1) :
    (1/2)*d^2 ≤ (1-d)*Real.log (1-d)+d := by
  let F := fun t : ℝ => (1-t)*Real.log (1-t)+t-(1/2)*t^2
  have hder (t : ℝ) (ht : t < 1) : HasDerivAt F (-Real.log (1-t)-t) t := by
    have ha : HasDerivAt (fun x : ℝ => 1-x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1:ℝ)
    have hb := (Real.hasDerivAt_log (show 1-t≠0 by linarith)).comp t ha
    convert ((ha.mul hb).add (hasDerivAt_id t)).sub (((hasDerivAt_id t).pow 2).const_mul (1/2)) using 1
    · rfl
    · dsimp
      field_simp
      ring
  have hmono : MonotoneOn F (Set.Icc 0 d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 d)
    · intro t ht
      exact (hder t (ht.2.trans_lt h1)).continuousAt.continuousWithinAt
    · intro t ht
      exact (hder t ((interior_subset ht : t ∈ Set.Icc 0 d).2.trans_lt h1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht1 : t < 1 := (interior_subset ht : t ∈ Set.Icc 0 d).2.trans_lt h1
      rw [(hder t ht1).deriv]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1-t by linarith)]
  have h := hmono (show (0:ℝ) ∈ Set.Icc 0 d from ⟨le_rfl,hd⟩)
    (show d ∈ Set.Icc 0 d from ⟨hd,le_rfl⟩) hd
  simp only [F] at h
  norm_num at h
  linarith

theorem target_point : pareto_pred (1) (1/2) := by
  exact ⟨chernoff_upper,chernoff_lower⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
