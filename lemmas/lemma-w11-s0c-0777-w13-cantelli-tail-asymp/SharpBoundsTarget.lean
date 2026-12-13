import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0777_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0777_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0777-w13-cantelli-tail-asymp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0777-w13-cantelli-tail-asymp/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0777-w13-cantelli-tail-asymp`) feeding `summit-w13-cantelli-tail-asymp` (Cantelli Tail Bounds Asymptotic Horizon Summit):
    Weighted Empirical Bias–Variance L² Decomposition Identity (Precision 4/20) -/
def w11_s0c_0777_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ),
    (∑ i : Fin n, w i) = 1 →
    ((4 : ℝ) / (20 : ℝ)) * (∑ i : Fin n, w i * (x i - θ) ^ 2) =
      ((4 : ℝ) / (20 : ℝ)) * (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) +
      ((4 : ℝ) / (20 : ℝ)) * ((∑ j : Fin n, w j * x j) - θ) ^ 2

theorem target_lemma : w11_s0c_0777_spec := by
  intro n w x θ hw
  let m := ∑ i : Fin n, w i * x i
  change (4/20 : ℝ) * (∑ i : Fin n, w i * (x i - θ)^2) =
    (4/20 : ℝ) * (∑ i : Fin n, w i * (x i - m)^2) + (4/20 : ℝ) * (m-θ)^2
  have hexpand (z : ℝ) : (∑ i : Fin n, w i * (x i - z)^2) =
      (∑ i : Fin n, w i * (x i)^2) - 2*z*m + z^2 := by
    calc
      _ = ∑ i : Fin n, (w i * (x i)^2 - (2*z)*(w i*x i) + z^2*w i) := by
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, mul_one]
  rw [hexpand θ, hexpand m]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
