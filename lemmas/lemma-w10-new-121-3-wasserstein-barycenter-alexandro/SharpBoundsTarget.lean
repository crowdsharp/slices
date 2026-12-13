import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_121_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_121_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-121-3-wasserstein-barycenter-alexandro`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-121-3-wasserstein-barycenter-alexandro/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-121-3-wasserstein-barycenter-alexandro`) feeding `summit-w10-wasserstein-barycenter-alexandrov-curvature-frontier` (Alexandrov-Curved Metric-Measure Wasserstein Variance & Barycenter Contraction Frontier):
    Firm Non-Expansiveness & Proximal Resolvent Energy Identity (Step Ratio 19/24) -/
def w10_new_121_3_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (u i + ((19 : ℝ) / (24 : ℝ)) * v i) ^ 2) - (∑ i : Fin d, (u i) ^ 2) -
      (((19 : ℝ) / (24 : ℝ)) ^ 2) * (∑ i : Fin d, (v i) ^ 2) =
      ((38 : ℝ) / (24 : ℝ)) * (∑ i : Fin d, u i * v i)

theorem target_lemma : w10_new_121_3_spec := by
  intro d u v
  let a : ℝ := 19 / 24
  have hsum :
    (∑ i : Fin d, (u i + a*v i)^2) =
      (∑ i : Fin d, ((u i)^2 + a^2*(v i)^2 + (2*a)*(u i*v i))) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  change (∑ i : Fin d, (u i + a*v i)^2) - (∑ i : Fin d, (u i)^2) -
      a^2 * (∑ i : Fin d, (v i)^2) = _ 
  rw [hsum]
  dsimp only [a]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
