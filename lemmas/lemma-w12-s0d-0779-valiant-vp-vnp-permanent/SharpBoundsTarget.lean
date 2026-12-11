import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0779_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0779_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0779-valiant-vp-vnp-permanent`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0779-valiant-vp-vnp-permanent/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0779-valiant-vp-vnp-permanent`) feeding `summit-valiant-vp-vnp-permanent` (Valiant's VP vs. VNP: Permanent vs. Determinant, Matrix Multiplication ω & Depth Chasms Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (42/62, 20/62)) -/
def w12_s0d_0779_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((42 : ℝ) / (62 : ℝ)) * (u i) ^ 2 + ((20 : ℝ) / (62 : ℝ)) * (v i) ^ 2 -
      (((42 : ℝ) / (62 : ℝ)) * u i + ((20 : ℝ) / (62 : ℝ)) * v i) ^ 2)) =
      ((840 : ℝ) / (3844 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0779_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
