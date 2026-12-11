import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0528_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0528_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0528-sierpinski-riesel`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0528-sierpinski-riesel/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0528-sierpinski-riesel`) feeding `summit-sierpinski-riesel` (Complete Resolution of Sierpinski & Riesel Problems):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (37, 14)) -/
def w12_s0d_0528_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((37 : ℝ) * u i + (14 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((37 : ℝ) * u i - (14 : ℝ) * v i) ^ 2) =
      (2738 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (392 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0528_spec := by
  intro d u v
  have h : ∀ i : Fin d, ((37 : ℝ) * u i + 14 * v i) ^ 2 + (37 * u i - 14 * v i) ^ 2 =
      2738 * (u i)^2 + 392 * (v i)^2 := by
    intro i
    ring
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
