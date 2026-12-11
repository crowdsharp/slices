/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.HouseholderReflectionTraceDeficitBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : HouseholderReflectionTraceDeficitBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ho/householder-reflection-trace-codimension/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Householder Reflection Eigenvalue Trace Offset (n − tr(H_v) = 2 Across All Dimensions n ≥ 1) (`householder-reflection-trace-codimension`):
    Exact constant C = 2 equal to n − ∑_{i=1}^n (1 − 2 v_i² / ‖v‖₂²) for every nonzero v ∈ ℝⁿ. -/
def HouseholderReflectionTraceDeficitBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n : ℕ), 1 ≤ n →
    ∀ v : Fin n → ℝ, (∑ i : Fin n, (v i) ^ 2) ≠ 0 →
      C ≤ (n : ℝ) - (∑ i : Fin n, (1 - 2 * (v i) ^ 2 / (∑ j : Fin n, (v j) ^ 2)))

theorem target_bound : HouseholderReflectionTraceDeficitBound 2 := by
  refine ⟨by norm_num,?_⟩
  intro n hn v hv
  let A := ∑ i : Fin n, (v i)^2
  change 2 ≤ (n:ℝ) - ∑ i : Fin n, (1-2*(v i)^2/A)
  simp_rw [show ∀ t : ℝ, 2*t/A=(2/A)*t from fun t => by ring,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  change 2 ≤ (n:ℝ)-(n-(2/A)*A)
  rw [div_mul_cancel₀ _ (show A≠0 from hv)]
  exact le_of_eq (by ring)

theorem coefficient_ceiling (C : ℝ) (h : HouseholderReflectionTraceDeficitBound C) : C ≤ 2 := by
  have hh := h.2 1 (by decide) (fun _ => 1) (by simp)
  norm_num at hh ⊢
  exact hh

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
