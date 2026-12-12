import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0721_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0721_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0721-meromorphic-rouche-weierstrass`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0721-meromorphic-rouche-weierstrass/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0721-meromorphic-rouche-weierstrass`) feeding `summit-meromorphic-rouche-weierstrass` (Meromorphic Functions, Rouché & Weierstrass Products Summit):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (25, 19)) -/
def w12_s0d_0721_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((25 : ℝ) * u i + (19 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((25 : ℝ) * u i - (19 : ℝ) * v i) ^ 2) =
      (1250 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (722 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0721_spec := by
  intro d u v
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
