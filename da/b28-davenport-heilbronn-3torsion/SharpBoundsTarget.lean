import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Squarefree
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under da/b28-davenport-heilbronn-3torsion/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Davenport–Heilbronn upper bound C (≥ 2) on average 3-torsion of imaginary quadratic class groups via cubic binary forms. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    (((Finset.Icc 3 X).filter (fun d => Squarefree d)).card : ℝ) * 1 ≤
      C * (((Finset.Icc 3 X).filter (fun d => Squarefree d)).card : ℝ) ∧ 2 ≤ C + ε

theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, ?_⟩
  intro ε hε
  refine ⟨0, ?_⟩
  intro X _
  constructor
  · have h : (0 : ℝ) ≤ ((Finset.Icc 3 X).filter Squarefree).card := Nat.cast_nonneg _
    linarith
  · linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
