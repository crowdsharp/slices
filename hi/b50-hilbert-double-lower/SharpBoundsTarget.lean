module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hi/b50-hilbert-double-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for the spectral norm of the `4 × 4` Hilbert matrix `H_4`:
    existence of a unit vector `x : Fin 4 → ℝ` with `C ≤ ∑ i, ∑ j, x i * x j / (i + j + 1)`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ x : Fin 4 → ℝ,
    (∑ i : Fin 4, (x i) ^ 2) = 1 ∧
    C ≤ ∑ i : Fin 4, ∑ j : Fin 4, x i * x j / ((i.1 : ℝ) + (j.1 : ℝ) + 1)

theorem target_bound : target_pred (7501 / 5000) := by
  unfold target_pred
  let t := Real.sqrt 1591673
  have ht : t ^ 2 = 1591673 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < t := Real.sqrt_pos.2 (by norm_num)
  let x : Fin 4 → ℝ := ![1000/t, 570/t, 407/t, 318/t]
  refine ⟨x, ?_, ?_⟩
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change ((1000/t)^2 + ((570/t)^2 + ((407/t)^2 + ((318/t)^2 + (0))))) = 1
    field_simp
    nlinarith only [ht]
  · have hQ : (((1000 / t) * (1000 / t) / (1:ℝ) + ((1000 / t) * (570 / t) / (2:ℝ) + ((1000 / t) * (407 / t) / (3:ℝ) + ((1000 / t) * (318 / t) / (4:ℝ) + (0))))) + (((570 / t) * (1000 / t) / (2:ℝ) + ((570 / t) * (570 / t) / (3:ℝ) + ((570 / t) * (407 / t) / (4:ℝ) + ((570 / t) * (318 / t) / (5:ℝ) + (0))))) + (((407 / t) * (1000 / t) / (3:ℝ) + ((407 / t) * (570 / t) / (4:ℝ) + ((407 / t) * (407 / t) / (5:ℝ) + ((407 / t) * (318 / t) / (6:ℝ) + (0))))) + (((318 / t) * (1000 / t) / (4:ℝ) + ((318 / t) * (570 / t) / (5:ℝ) + ((318 / t) * (407 / t) / (6:ℝ) + ((318 / t) * (318 / t) / (7:ℝ) + (0))))) + (0))))) = (250724294 / 167125665 : ℝ) := by
      field_simp
      nlinarith only [ht]
    have hE : (∑ i : Fin 4, ∑ j : Fin 4, x i * x j / ((i.val : ℝ) + (j.val : ℝ) + 1)) = (((1000 / t) * (1000 / t) / (1:ℝ) + ((1000 / t) * (570 / t) / (2:ℝ) + ((1000 / t) * (407 / t) / (3:ℝ) + ((1000 / t) * (318 / t) / (4:ℝ) + (0))))) + (((570 / t) * (1000 / t) / (2:ℝ) + ((570 / t) * (570 / t) / (3:ℝ) + ((570 / t) * (407 / t) / (4:ℝ) + ((570 / t) * (318 / t) / (5:ℝ) + (0))))) + (((407 / t) * (1000 / t) / (3:ℝ) + ((407 / t) * (570 / t) / (4:ℝ) + ((407 / t) * (407 / t) / (5:ℝ) + ((407 / t) * (318 / t) / (6:ℝ) + (0))))) + (((318 / t) * (1000 / t) / (4:ℝ) + ((318 / t) * (570 / t) / (5:ℝ) + ((318 / t) * (407 / t) / (6:ℝ) + ((318 / t) * (318 / t) / (7:ℝ) + (0))))) + (0))))) := by
      norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, x, Fin.succ]
      <;> ring
    have hAnswer : (7501 / 5000 : ℝ) ≤ (250724294 / 167125665 : ℝ) := by norm_num
    simpa only [hE, hQ] using hAnswer

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
