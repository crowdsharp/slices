import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b346-binom-pow5-n32/ (exclude .lake/) -/


namespace SharpBounds

/-- Binomial 5th-Power Sum Σ C(32, k)^5 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (32 + 1), (((Nat.choose 32 k) : ℝ) ^ 5))

theorem target_bound : target_pred (252290679141802105216907130101522277353343586) := by
  unfold target_pred
  have h : (∑ k ∈ Finset.range (32+1), (Nat.choose 32 k)^5) = 252290679141802105216907130101522277353343586 := by
    simp only [Nat.choose_eq_fast_choose]
    decide +kernel
  have hreal : (∑ k ∈ Finset.range (32+1), ((Nat.choose 32 k : ℝ)^5)) = (252290679141802105216907130101522277353343586:ℝ) := by
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun m : ℕ => (m : ℝ)) h
  rw [hreal] <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
