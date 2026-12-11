import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b42-hamming-5smooth-count-le-1000/ (exclude .lake/) -/


namespace SharpBounds

/-- 5-Smooth (Hamming) Counting Function Ψ(1000, 5) = #{2^a · 3^b · 5^c ≤ 1000} ≥ C (`Psi(1000, 5) = |{(a, b, c) in N^3 : 2^a * 3^b * 5^c <= 1000}| >= C  (75 -> sharp 86)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((((Finset.Icc 0 10 ×ˢ (Finset.Icc 0 6 ×ˢ Finset.Icc 0 4)).filter (fun t => 2 ^ t.1 * 3 ^ t.2.1 * 5 ^ t.2.2 ≤ 1000)).card : ℕ) : ℝ))

theorem target_bound : target_pred (86) := by
  have h : ((Finset.Icc 0 10 ×ˢ (Finset.Icc 0 6 ×ˢ Finset.Icc 0 4)).filter
      (fun t => 2 ^ t.1 * 3 ^ t.2.1 * 5 ^ t.2.2 ≤ 1000)).card = 86 := by decide
  unfold target_pred
  exact_mod_cast h.ge

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
