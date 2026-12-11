import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sy/b30-symmetric-s3-galois-witness/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal non-square discriminant `|-4a³ - 27b²| ≤ C` of an irreducible depressed cubic `x³ + ax + b ∈ ℤ[X]` (`C = 23` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b : ℤ,
    let Δ : ℤ := -4 * a ^ 3 - 27 * b ^ 2
    Δ ≠ 0 ∧ (∀ t : ℤ, t ^ 2 ≠ Δ) ∧
    (∀ r : ℤ, r ^ 3 + a * r + b ≠ 0) ∧
    ((Int.natAbs Δ : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (23) := by
  refine ⟨-1, -1, ?_⟩
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩
  · intro t ht
    have ht0 := sq_nonneg t
    norm_num at ht
    omega
  · intro r hr
    have hd : r ∣ (1 : ℤ) := ⟨r^2 - 1, by nlinarith only [hr]⟩
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with h | h
    · norm_num [h] at hr
    · norm_num [h] at hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
