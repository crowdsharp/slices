import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0710_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0710_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0710-classical-hardy-carleman-hilbert`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0710-classical-hardy-carleman-hilbert/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0710-classical-hardy-carleman-hilbert`) feeding `summit-classical-hardy-carleman-hilbert` (Classical Analytic Operator Bounds Summit (Hardy, Carleman, Jensen & Power Means)):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (14, 19)) -/
def w12_s0d_0710_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((14 : ℝ) * u i + (19 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((14 : ℝ) * u i - (19 : ℝ) * v i) ^ 2) =
      (392 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (722 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0710_spec := by
  intro d u v
  rw [Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
