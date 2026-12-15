import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0941_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0941_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0941-w6-chernoff-kl-exponents`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0941-w6-chernoff-kl-exponents/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0941-w6-chernoff-kl-exponents`) feeding `summit-w6-chernoff-kl-exponents` (Chernoff Large-Deviation Binary KL Divergence D_KL(p ‖ q) Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (40/64, 24/64)) -/
def w12_s0d_0941_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((40 : ℝ) / (64 : ℝ)) * (u i) ^ 2 + ((24 : ℝ) / (64 : ℝ)) * (v i) ^ 2 -
      (((40 : ℝ) / (64 : ℝ)) * u i + ((24 : ℝ) / (64 : ℝ)) * v i) ^ 2)) =
      ((960 : ℝ) / (4096 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0941_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
