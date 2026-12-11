/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-dobrushin-markov-mixing`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-dobrushin-markov-mixing/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Grand Problem Specification — Dobrushin Markov Ergodicity TV Contraction & Doeblin Minorization Mixing (`summit-dobrushin-markov-mixing`):
    Decomposed into zero-sum signed-measure contraction + Doeblin minorization bound: ‖μ P^t − ν P^t‖_TV ≤ (1 − ε)^t ‖μ − ν‖_TV.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-dobrushin-markov-mixing/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (P : Fin n → Fin n → ℝ) (π₀ μ ν : Fin n → ℝ) (ε : ℝ),
    1 ≤ n → 0 ≤ ε → ε ≤ 1 →
    (∀ i j : Fin n, 0 ≤ P i j ∧ ε * π₀ j ≤ P i j) →
    (∀ i : Fin n, ∑ j : Fin n, P i j = 1) →
    (∀ j : Fin n, 0 ≤ π₀ j) → (∑ j : Fin n, π₀ j = 1) →
    (∀ i : Fin n, 0 ≤ μ i ∧ 0 ≤ ν i) →
    (∑ i : Fin n, μ i = 1) → (∑ i : Fin n, ν i = 1) →
    ((1 / 2 : ℝ) * ∑ j : Fin n, |(∑ i : Fin n, μ i * P i j) - (∑ i : Fin n, ν i * P i j)|) ≤
      (1 - ε) * ((1 / 2 : ℝ) * ∑ i : Fin n, |μ i - ν i|)

theorem target_theorem : target_conjecture := by
  intro n P π₀ μ ν ε hn hε hε₁ hP hsum hπ hπsum hμ hμsum hνsum
  let Q := fun i j => P i j - ε*π₀ j
  have hQ (i j : Fin n) : 0 ≤ Q i j := sub_nonneg.mpr (hP i j).2
  have hQs (i : Fin n) : (∑ j, Q i j) = 1-ε := by simp [Q, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hπsum]
  have heq (j : Fin n) : (∑ i, μ i*P i j)-(∑ i, ν i*P i j) =
      ∑ i, (μ i-ν i)*Q i j := by
    have he (i : Fin n) : (μ i-ν i)*Q i j =
        μ i*P i j - ν i*P i j - (μ i-ν i)*(ε*π₀ j) := by unfold Q; ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      hμsum,hνsum,sub_self,zero_mul,sub_zero]
  have htotal :
      (∑ j, |(∑ i, μ i*P i j)-(∑ i, ν i*P i j)|) ≤ (∑ i, |μ i-ν i|)*(1-ε) := by
    simp_rw [heq]
    calc
      _ ≤ ∑ j : Fin n, ∑ i : Fin n, |(μ i-ν i)*Q i j| :=
        Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, |μ i-ν i| * Q i j := by
        rw [Finset.sum_comm]
        simp only [abs_mul, abs_of_nonneg (hQ _ _)]
      _ = _ := by simp only [← Finset.mul_sum, hQs, ← Finset.sum_mul]
  have h := mul_le_mul_of_nonneg_left htotal (by norm_num : 0 ≤ (1/2:ℝ))
  simpa only [mul_left_comm, mul_comm, mul_assoc] using h

#print axioms target_theorem

end SharpBounds
