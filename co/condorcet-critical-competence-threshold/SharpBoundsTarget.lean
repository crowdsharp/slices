/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.CondorcetCriticalCompetenceThreshold (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : CondorcetCriticalCompetenceThreshold (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/condorcet-critical-competence-threshold/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Condorcet Jury Critical Amplification Threshold (p > C ⟹ P₃(p) > p for p < 1, Sharp C = 1/2) (`condorcet-critical-competence-threshold`):
    Smallest constant C ≥ 1/2 such that 3p²(1 − p) + p³ > p for all p ∈ (C, 1). -/
def CondorcetCriticalCompetenceThreshold (C : ℝ) : Prop :=
  0 < C ∧
  (3 * ((1 / 2 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ)) + ((1 / 2 : ℝ) ^ 3) = (1 / 2 : ℝ)) ∧
  ∀ p : ℝ, C < p → p < 1 → p < 3 * p ^ 2 * (1 - p) + p ^ 3

theorem target_bound : CondorcetCriticalCompetenceThreshold (1/2) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro p hl hr
  have hp : 0 < p := by linarith
  have hq : 0 < 1-p := by linarith
  have ht : 0 < 2*p-1 := by linarith
  have h := mul_pos (mul_pos hp hq) ht
  linarith only [show 3*p^2*(1-p)+p^3-p=p*(1-p)*(2*p-1) by ring,h]

theorem coefficient_floor (C : ℝ) (h : CondorcetCriticalCompetenceThreshold C) : 1/2 ≤ C := by
  by_contra! hn
  have hc := h.2.2 (1/2) hn (by norm_num)
  norm_num at hc

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
