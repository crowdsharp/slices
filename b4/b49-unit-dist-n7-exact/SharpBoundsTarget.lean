module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/un/b49-unit-dist-n7-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Erdős unit-distance count `u(7) ≥ C`:
    existence of `7` distinct points in `ℝ²` determining at least `C` unit-distance unordered pairs. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (P : Fin 7 → ℝ × ℝ) (E : Finset (Fin 7 × Fin 7)),
    Function.Injective P ∧
    C ≤ (E.card : ℝ) ∧
    ∀ e ∈ E, e.1.1 < e.2.1 ∧
      ((P e.1).1 - (P e.2).1) ^ 2 + ((P e.1).2 - (P e.2).2) ^ 2 = 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (12) := by
  unfold target_pred
  let s := Real.sqrt 3
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < s := Real.sqrt_pos.2 (by norm_num)
  let S : Fin 7 → ℤ × ℤ := ![(0,0), (2,0), (1,1), (-1,1), (-2,0), (-1,-1), (1,-1)]
  let P (i : Fin 7) : ℝ × ℝ := (((S i).1 : ℝ)/2,s*((S i).2 : ℝ)/2)
  let E : Finset (Fin 7 × Fin 7) := {(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,6), (2,3), (3,4), (4,5), (5,6)}
  have uniq : Function.Injective S := by decide
  refine ⟨P,E,?_,?_,?_⟩
  · intro i j h
    apply uniq
    have hx : ((S i).1 : ℝ)/2 = ((S j).1 : ℝ)/2 := congrArg Prod.fst h
    have hy : s*((S i).2 : ℝ)/2 = s*((S j).2 : ℝ)/2 := congrArg Prod.snd h
    have hxr : ((S i).1 : ℝ) = ((S j).1 : ℝ) := by linarith only [hx]
    have hyr : s*((S i).2 : ℝ) = s*((S j).2 : ℝ) := by linarith only [hy]
    exact Prod.ext (by exact_mod_cast hxr) (by exact_mod_cast mul_left_cancel₀ hp.ne' hyr)
  · have hE : E.card = 12 := by decide
    rw [hE]
    norm_num
  · intro e he
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first | decide | (norm_num [P,S] <;> nlinarith only [hs])

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
