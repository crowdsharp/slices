/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/el/b31-elliptic-rank1-37a1-point/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Minimal positive integral `x ≤ C` on the rank-1 elliptic curve `37a1 : y² + y = x³ - x` (`C = 1` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x y : ℤ, 1 ≤ x ∧ (x : ℝ) ≤ C ∧ y ^ 2 + y = x ^ 3 - x

theorem coefficient_floor {C : ℝ} (h : target_pred C) : 1 ≤ C := by
  obtain ⟨x,y,hx,hC,_⟩ := h
  exact (by exact_mod_cast hx : (1:ℝ) ≤ (x:ℝ)).trans hC

theorem target_bound : target_pred 1 := by
  exact ⟨1,0,by norm_num,by norm_num,by norm_num⟩

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
