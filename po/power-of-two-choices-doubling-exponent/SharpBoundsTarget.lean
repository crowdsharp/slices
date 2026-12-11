/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.PowerOfTwoChoicesDoublingBase (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : PowerOfTwoChoicesDoublingBase (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/po/power-of-two-choices-doubling-exponent/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — d = 2 Choices Double-Exponential Layer Squaring Base (β_k ≤ (1/2)^{C^k}, Sharp C = 2) (`power-of-two-choices-doubling-exponent`):
    Largest universal constant C ≤ 2 such that β₀ ≤ 1/2 and 0 ≤ β_{i+1} ≤ β_i² implies β_k ≤ (1/2)^(C^k) for all k ∈ ℕ. -/
def PowerOfTwoChoicesDoublingBase (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ (β : ℕ → ℝ),
    (∀ i : ℕ, 0 ≤ β i) →
    β 0 ≤ 1 / 2 →
    (∀ i : ℕ, β (i + 1) ≤ (β i) ^ 2) →
    ∀ k : ℕ, β k ≤ (1 / 2 : ℝ) ^ (C ^ k)

private theorem bound_decay (β : ℕ → ℝ) (hb : ∀ i, 0 ≤ β i)
    (h₀ : β 0 ≤ 1/2) (hStep : ∀ i, β (i+1) ≤ (β i)^2) (k : ℕ) :
    β k ≤ (1/2:ℝ)^((2:ℕ)^k) := by
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    refine (hStep k).trans ?_
    rw [pow_succ (2:ℕ) k,pow_mul]
    exact pow_le_pow_left₀ (hb k) ih _

theorem target_bound : PowerOfTwoChoicesDoublingBase 2 := by
  refine ⟨by norm_num,?_⟩
  intro β hb h₀ hStep k
  have he : (2:ℝ)^k = (((2:ℕ)^k:ℕ):ℝ) := by push_cast; rfl
  rw [he,Real.rpow_natCast]
  exact bound_decay β hb h₀ hStep k

theorem coefficient_ceiling (C : ℝ) (h : PowerOfTwoChoicesDoublingBase C) : C ≤ 2 := by
  let β (k : ℕ) := (1/2:ℝ)^((2:ℕ)^k)
  have hs := h.2 β (fun k=>by dsimp [β]; positivity) (by norm_num [β])
    (fun i=>by dsimp [β]; rw [pow_succ (2:ℕ) i,pow_mul]) 1
  dsimp [β] at hs
  rw [pow_one C] at hs
  change (1/2:ℝ)^(2:ℕ) ≤ (1/2:ℝ)^C at hs
  rw [← Real.rpow_natCast] at hs
  exact (Real.rpow_le_rpow_left_iff_of_base_lt_one (by norm_num) (by norm_num)).mp hs

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
