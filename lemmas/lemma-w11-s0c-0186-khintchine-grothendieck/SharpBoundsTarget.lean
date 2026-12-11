import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0186_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0186_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0186-khintchine-grothendieck`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0186-khintchine-grothendieck/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0186-khintchine-grothendieck`) feeding `summit-khintchine-grothendieck` (Khintchine Moments, Hypercontractivity & Grothendieck Constant):
    Weighted Empirical Bias–Variance L² Decomposition Identity (Precision 15/6) -/
def w11_s0c_0186_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ),
    (∑ i : Fin n, w i) = 1 →
    ((15 : ℝ) / (6 : ℝ)) * (∑ i : Fin n, w i * (x i - θ) ^ 2) =
      ((15 : ℝ) / (6 : ℝ)) * (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) +
      ((15 : ℝ) / (6 : ℝ)) * ((∑ j : Fin n, w j * x j) - θ) ^ 2

theorem target_lemma : w11_s0c_0186_spec := by
  intro n w x θ hw
  let m := ∑ i : Fin n, w i * x i
  change (15 / 6 : ℝ) * (∑ i, w i * (x i - θ)^2) =
    (15 / 6 : ℝ) * (∑ i, w i * (x i - m)^2) + (15 / 6 : ℝ) * (m - θ)^2
  have center : (∑ i : Fin n, w i * (x i - m)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, m, sub_self]
  have variance : (∑ i : Fin n, w i * (x i - θ)^2) =
      (∑ i : Fin n, w i * (x i - m)^2) + (m - θ)^2 := calc
    _ = ∑ i : Fin n, (w i * (x i - m)^2 +
        w i * (x i - m) * (2 * (m - θ)) + w i * (m - θ)^2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, center,
        zero_mul, add_zero, hw, one_mul]
  rw [variance, mul_add]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
