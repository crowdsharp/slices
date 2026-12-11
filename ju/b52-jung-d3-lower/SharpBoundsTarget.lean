module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ju/b52-jung-d3-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Jung's Lower Bound in `ℝ^3`:
    existence of `4` points of pairwise distance `≤ 1` requiring covering radius `≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ P : Fin (3 + 1) → Fin 3 → ℝ,
    (∀ i j : Fin (3 + 1), (∑ k : Fin 3, (P i k - P j k) ^ 2) ≤ 1) ∧
    ∀ c : Fin 3 → ℝ, ∃ i : Fin (3 + 1), C ^ 2 ≤ ∑ k : Fin 3, (P i k - c k) ^ 2

theorem target_bound : target_pred (153093 / 250000) := by
  unfold target_pred
  let t := Real.sqrt 2
  have ht : t^2 = 2 := Real.sq_sqrt (by norm_num)
  let P : Fin (3+1) → Fin 3 → ℝ := ![![t/4,t/4,t/4],![t/4,-t/4,-t/4],![-t/4,t/4,-t/4],![-t/4,-t/4,t/4]]
  refine ⟨by norm_num,P,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [P,Fin.sum_univ_succ] <;> nlinarith only [ht]
  · intro c
    by_contra! h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    norm_num [P,Fin.sum_univ_succ] at h0 h1 h2 h3
    nlinarith only [h0, h1, h2, h3,ht,sq_nonneg (c 0),sq_nonneg (c 1),sq_nonneg (c 2)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
