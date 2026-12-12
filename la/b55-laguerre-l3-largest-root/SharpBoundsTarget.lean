import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under la/b55-laguerre-l3-largest-root/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Largest Root of `L_3`:
    existence of `r > 0` with `r ≤ C` and `r ^ 3 - 9 * r ^ 2 + 18 * r - 6 = 0` such that all roots are `≤ r`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ C ∧ (r ^ 3 - 9 * r ^ 2 + 18 * r - 6) = 0 ∧
    ∀ x : ℝ, r < x → (x ^ 3 - 9 * x ^ 2 + 18 * x - 6) ≠ 0

theorem target_bound : target_pred (6289945082938/1000000000000) := by
  let C : ℝ := 6289945082938 / 1000000000000
  let f : ℝ → ℝ := fun x => x^3 - 9*x^2 + 18*x - 6
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have h6 : (6 : ℝ) ≤ C := by norm_num [C]
  have hm : (0 : ℝ) ∈ Set.Icc (f 6) (f C) := by norm_num [Set.mem_Icc, f, C]
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc h6 hf.continuousOn hm
  refine ⟨r, lt_of_lt_of_le (by norm_num) hr.1, hr.2, hroot, ?_⟩
  intro x hx hz
  have hx6 : (6 : ℝ) ≤ x := hr.1.trans hx.le
  have hsecond : 0 < x*x + x*r + r*r - 9*(x+r) + 18 := by
    nlinarith [sq_nonneg (x-6), sq_nonneg (r-6), mul_nonneg (sub_nonneg.mpr hx6) (sub_nonneg.mpr hr.1)]
  have hdiff : f x - f r = (x-r) * (x*x+x*r+r*r-9*(x+r)+18) := by dsimp only [f]; ring
  have hl := mul_pos (sub_pos.mpr hx) hsecond
  change f x = 0 at hz
  rw [hz,hroot,sub_self] at hdiff
  exact hl.ne' hdiff.symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
