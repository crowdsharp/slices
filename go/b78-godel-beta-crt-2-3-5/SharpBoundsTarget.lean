import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under go/b78-godel-beta-crt-2-3-5/ (exclude .lake/) -/


namespace SharpBounds

/-- Gödel β-function CRT product modulus `Nat.lcm (Nat.lcm 2 3) 5 = 30 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let m : ℕ := Nat.lcm (Nat.lcm 2 3) 5
  (∑ j ∈ Finset.range 17, (1 : ℕ)) = 17 ∧
  (C ≤ (m : ℝ))

theorem target_bound : target_pred (30) := by
  refine ⟨by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, mul_one], ?_⟩
  change (30 : ℝ) ≤ (↑(Nat.lcm (Nat.lcm 2 3) 5) : ℝ)
  have h : Nat.lcm (Nat.lcm 2 3) 5 = 30 := rfl
  rw [h]
  exact le_rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
