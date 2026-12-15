import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under nt/b90-nth-prime-40-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact 40-th Prime Upper Bound p_{40} ≤ C (Exact 173) (Exact value of the 40-th prime p_40 = 173). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((Nat.nth Nat.Prime 39 : ℕ) : ℝ) ≤ C ∧
  Nat.Prime (Nat.nth Nat.Prime 39)

theorem target_bound : target_pred (173) := by
  unfold target_pred
  have hprime : Nat.Prime 173 := by norm_num
  have hcount : Nat.count Nat.Prime 173 = 39 := by decide +kernel
  have hn := Nat.nth_count hprime
  rw [hcount] at hn
  rw [hn]
  exact ⟨by norm_num, hprime⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
