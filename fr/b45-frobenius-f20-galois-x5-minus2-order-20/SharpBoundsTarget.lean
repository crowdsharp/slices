import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fr/b45-frobenius-f20-galois-x5-minus2-order-20/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Frobenius Galois Group Order |Gal(x⁵ − 2 / ℚ)| = |𝔽₅ ⋊ 𝔽₅ˣ| ≥ C (Exact Solvable Transitive Group Order 20) (`|{(a, b) in F_5 x F_5^x}| = 5 * phi(5) = |Gal(x^5 - 2 / Q)| >= C  (10 -> sharp 20)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 0 4 ×ˢ (Finset.Icc 1 4).filter (fun a => Nat.gcd a 5 = 1)).card) : ℕ) : ℝ)

theorem target_bound : target_pred (20) := by
  have hc : (Finset.Icc 0 4 ×ˢ (Finset.Icc 1 4).filter (fun a => Nat.gcd a 5 = 1)).card = 20 := by decide
  unfold target_pred
  rw [hc]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
