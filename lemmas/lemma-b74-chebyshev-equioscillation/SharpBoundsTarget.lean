import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Order.Interval.Set.Defs

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b74_chebyshev_equioscillation_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b74_chebyshev_equioscillation_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b74-chebyshev-equioscillation`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b74-chebyshev-equioscillation/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Chebyshev Minimax Equioscillation Theorem: Uniquely characterizes optimal uniform polynomial approximation. -/
noncomputable def lemma_b74_chebyshev_equioscillation_spec : Prop :=
  ∀ (a b : ℝ), ∃ x ∈ Set.Icc (-1 : ℝ) 1, (1 : ℝ) / 2 ≤ |x ^ 2 + a * x + b|

theorem target_lemma : lemma_b74_chebyshev_equioscillation_spec := by
  intro a b
  let p : ℝ → ℝ := fun x => x^2+a*x+b
  change ∃ x ∈ Set.Icc (-1:ℝ) 1, 1/2 ≤ |p x|
  by_cases h0 : (1:ℝ)/2 ≤ |p 0|
  · exact ⟨0,⟨by norm_num,by norm_num⟩,h0⟩
  by_cases h1 : (1:ℝ)/2 ≤ |p 1|
  · exact ⟨1,⟨by norm_num,by norm_num⟩,h1⟩
  by_cases hm : (1:ℝ)/2 ≤ |p (-1)|
  · exact ⟨-1,⟨by norm_num,by norm_num⟩,hm⟩
  have h0' := (abs_lt.mp (lt_of_not_ge h0)).1
  have h1' := (abs_lt.mp (lt_of_not_ge h1)).2
  have hm' := (abs_lt.mp (lt_of_not_ge hm)).2
  dsimp only [p] at h0' h1' hm'
  norm_num1 at h0' h1' hm'
  linarith only [h0',h1',hm']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
