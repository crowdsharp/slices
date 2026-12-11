import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0657_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0657_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0657-basel-apery-catalan-machin`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0657-basel-apery-catalan-machin/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0657-basel-apery-catalan-machin`) feeding `summit-basel-apery-catalan-machin` (Basel ζ(2), Apéry ζ(3), Catalan G, Machin & Fourier's e):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (2, 18)) -/
def w12_s0d_0657_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((2 : ℝ) * u i + (18 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((2 : ℝ) * u i - (18 : ℝ) * v i) ^ 2) =
      (8 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (648 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0657_spec := by
  intro d u v
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
