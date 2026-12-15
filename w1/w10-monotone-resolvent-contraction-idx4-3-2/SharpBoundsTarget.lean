import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-monotone-resolvent-contraction-idx4-3-2/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-monotone-resolvent-contraction-idx4-3-2` — Convex Analysis · Monotone Operator Resolvents):
    Minty–Rockafellar Strongly Monotone Resolvent Squared Contraction at γμ = 3/2.
    Exact squared contraction factor 1/(1+γμ)² = 4/25 of the proximal resolvent J_{γA} = (I+γA)⁻¹ at γμ = 3/2, strictly improving the naive 1/(1+2γμ) = 1/4 drop-the-square bound via Cauchy–Schwarz. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (d : ℕ) (a b : Fin d → ℝ),
    ((3 : ℝ) / (2 : ℝ)) * (∑ i : Fin d, (a i) ^ 2) ≤ (∑ i : Fin d, a i * b i) →
    (∑ i : Fin d, (a i) ^ 2) ≤ C * (∑ i : Fin d, (a i + b i) ^ 2)

theorem target_bound : target_pred (4/25) := by
  refine ⟨by norm_num, ?_⟩
  intro d u v h
  have hs : (-5/4 : ℝ) * (∑ i : Fin d, (u i)^2) +
      (5 : ℝ) * (∑ i : Fin d, u i*v i) ≤
      ∑ i : Fin d, (u i+v i)^2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (v i - (3/2 : ℝ)*u i)]
  nlinarith only [h, hs]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
