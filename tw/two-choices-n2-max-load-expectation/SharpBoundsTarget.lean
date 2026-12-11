/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.TwoChoicesN2MaxLoadExpectationBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : TwoChoicesN2MaxLoadExpectationBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tw/two-choices-n2-max-load-expectation/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact Expected Maximum Load of 2 Balls into 2 Bins under Power-of-Two-Choices (E[max load] = 5/4) (`two-choices-n2-max-load-expectation`):
    Exact expected maximum load C = 5/4 when placing 2 balls into 2 bins using 2 uniform choices per ball. -/
def TwoChoicesN2MaxLoadExpectationBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ((1 / 8 : ℝ) * (Finset.univ.sum (fun cfg : Bool × Bool × Bool =>
    let b1 := cfg.1
    let d1 := cfg.2.1
    let d2 := cfg.2.2
    if d1 = b1 ∧ d2 = b1 then (2 : ℝ) else (1 : ℝ)))) ≤ C

private theorem expected_load :
    ((1/8:ℝ)*(Finset.univ.sum (fun cfg : Bool × Bool × Bool =>
      if cfg.2.1=cfg.1 ∧ cfg.2.2=cfg.1 then (2:ℝ) else 1))) = 5/4 := by
  have hs : (Finset.univ : Finset (Bool × Bool × Bool)) = {(false,false,false),(false,false,true),(false,true,false),(false,true,true),(true,false,false),(true,false,true),(true,true,false),(true,true,true)} := by
    ext ⟨x,y,z⟩
    cases x <;> cases y <;> cases z <;> simp
  rw [hs]
  repeat rw [Finset.sum_insert (by decide)]
  norm_num

theorem target_bound : TwoChoicesN2MaxLoadExpectationBound (5/4) := by
  exact ⟨by norm_num,expected_load.le⟩

theorem coefficient_floor (C : ℝ) (h : TwoChoicesN2MaxLoadExpectationBound C) : 5/4 ≤ C :=
  expected_load ▸ h.2

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
