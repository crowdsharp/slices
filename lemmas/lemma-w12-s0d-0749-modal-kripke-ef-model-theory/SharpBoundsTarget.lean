import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0749_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0749_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0749-modal-kripke-ef-model-theory`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0749-modal-kripke-ef-model-theory/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0749-modal-kripke-ef-model-theory`) feeding `summit-modal-kripke-ef-model-theory` (Kripke Modal Frames, Ehrenfeucht–Fraïssé & Vaught Model Theory Summit):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (12, 20)) -/
def w12_s0d_0749_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((12 : ℝ) * u i + (20 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((12 : ℝ) * u i - (20 : ℝ) * v i) ^ 2) =
      (288 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (800 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0749_spec := by
  intro d u v
  have h : ∀ i : Fin d, ((12 : ℝ) * u i + 20 * v i) ^ 2 + (12 * u i - 20 * v i) ^ 2 =
      288 * (u i)^2 + 800 * (v i)^2 := by
    intro i
    ring
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
