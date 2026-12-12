/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1247_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1247_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1247-approximate-caratheodory-yao`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1247-approximate-caratheodory-yao/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- @donor: finite-quadratic-completion | Nonnegative quadratic form with its exact square-completion coefficient. -/
section CrowdSharpDonor

theorem crowdsharp_finite_square {ι : Type*} (s : Finset ι) (u v : ι → ℝ) (a b : ℝ) (ha : 0 < a) :
    0 ≤ a * (∑ i ∈ s, u i ^ 2) + b * (∑ i ∈ s, u i * v i) +
      (b^2/(4*a)) * (∑ i ∈ s, v i ^ 2) := by
  have hs : 0 ≤ ∑ i ∈ s, a * (u i + b/(2*a)*v i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg ha.le (sq_nonneg _))
  convert hs using 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  field_simp [ha.ne']
  ring

example (x y : ℝ) : 0 ≤ 2*x^2 + 4*(x*y) + 2*y^2 := by
  have h := crowdsharp_finite_square ({0} : Finset ℕ) (fun _ => x) (fun _ => y)
    2 4 (by norm_num)
  norm_num at h
  exact h

end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1247-approximate-caratheodory-yao`) feeding `summit-approximate-caratheodory-yao` (Maurey's Approximate Carathéodory Dimension-Free O(R²/k) Sparsification):
    Parametric Fenchel Quadratic Completion-of-Square Lower Envelope (Curvature 44, Coupling 30) -/
def w11_s0c_1247_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    0 ≤ (44 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (30 : ℝ) * (∑ i : Fin d, u i * v i) +
      ((900 : ℝ) / (176 : ℝ)) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w11_s0c_1247_spec := by
  intro d u v
  have h := crowdsharp_finite_square Finset.univ u v 44 30 (by norm_num)
  norm_num at h ⊢
  exact h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
