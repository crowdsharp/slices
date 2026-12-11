import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0760_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0760_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0760-coding-bounds-singleton-plotkin-shan`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0760-coding-bounds-singleton-plotkin-shan/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0760-coding-bounds-singleton-plotkin-shan`) feeding `summit-coding-bounds-singleton-plotkin-shannon` (Singleton, Plotkin, Griesmer, Gilbert–Varshamov & Shannon Capacity Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (23/43, 20/43)) -/
def w12_s0d_0760_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((23 : ℝ) / (43 : ℝ)) * (u i) ^ 2 + ((20 : ℝ) / (43 : ℝ)) * (v i) ^ 2 -
      (((23 : ℝ) / (43 : ℝ)) * u i + ((20 : ℝ) / (43 : ℝ)) * v i) ^ 2)) =
      ((460 : ℝ) / (1849 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0760_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
