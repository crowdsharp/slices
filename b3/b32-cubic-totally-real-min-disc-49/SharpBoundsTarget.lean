/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cu/b32-cubic-totally-real-min-disc-49/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Minimal positive discriminant `0 < Δ ≤ C` of an irreducible monic cubic `x³ + ax² + bx + c ∈ ℤ[X]` (`C = 49` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b c : ℤ,
    let Δ : ℤ := a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c
    0 < Δ ∧ (Δ : ℝ) ≤ C ∧ ∀ r : ℤ, r ^ 3 + a * r ^ 2 + b * r + c ≠ 0

theorem target_bound : target_pred 49 := by
  refine ⟨1,-2,-1,by norm_num,by norm_num,?_⟩
  intro r h
  have hd : r ∣ (1 : ℤ) := ⟨r^2+r-2,by nlinarith only [h]⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with he|he <;>
    norm_num [he] at h

#print axioms target_bound

end SharpBounds
