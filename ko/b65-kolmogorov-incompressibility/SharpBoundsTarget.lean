import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ko/b65-kolmogorov-incompressibility/ (exclude .lake/) -/


namespace SharpBounds

/-- Kolmogorov incompressibility counting bound at `c = 10`: `∀ n ≥ 10, C ≤ (2^n - 2^(n-10)) / 2^n` (`1023/1024 ≈ 0.999023`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 10 ≤ n →
    C ≤ ((2 : ℝ) ^ n - (2 : ℝ) ^ (n - 10)) / ((2 : ℝ) ^ n)

theorem target_bound : target_pred (1023/1024) := by
  intro n hn
  have he : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 10) * (2 : ℝ) ^ 10 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hp : 0 < (2 : ℝ) ^ (n - 10) := pow_pos (by norm_num) _
  apply le_of_eq
  rw [he]
  field_simp [hp.ne']
  <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
