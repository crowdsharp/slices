import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0703_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0703_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0703-statistical-mechanics-ising-gibbs`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0703-statistical-mechanics-ising-gibbs/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0703-statistical-mechanics-ising-gibbs`) feeding `summit-statistical-mechanics-ising-gibbs` (Statistical Mechanics Summit (Onsager 2D Ising, Kramers–Wannier & Gibbs Free Energy)):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (7, 19)) -/
def w12_s0d_0703_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((7 : ℝ) * u i + (19 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((7 : ℝ) * u i - (19 : ℝ) * v i) ^ 2) =
      (98 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (722 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0703_spec := by
  intro d u v
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
