import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wa/b38-wagstaff-w29-smallest-prime-divisor-floor/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Prime Divisor q ≥ C of the Composite Wagstaff Number W₂₉ = (2²⁹ + 1) / 3 = 178,956,971 (`min{q prime : q | ((2^29 + 1) / 3)} >= C  (sharp minimum q = 59 = 2*29 + 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ q : ℕ, Nat.Prime q ∧ q ∣ ((2 ^ 29 + 1) / 3) → C ≤ (q : ℝ)

theorem target_bound : target_pred (59) := by
  intro q ⟨hq, hdvd⟩
  change q ∣ 178956971 at hdvd
  have hf : Nat.minFac 178956971 = 59 := by norm_num
  have h := Nat.minFac_le_of_dvd hq.two_le hdvd
  rw [hf] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
