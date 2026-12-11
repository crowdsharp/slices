import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under gr/b50-grothendieck-kr-lower-chsh/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Real Grothendieck Constant Lower Bound `K_G^ℝ ≥ C`:
    existence of a matrix `A` and unit vectors `u_i, v_j ∈ ℝ^d` whose vector inner-product sum
    exceeds `C` times the maximum `±1` bilinear form of `A`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (n d : ℕ) (A : Fin n → Fin n → ℝ) (u v : Fin n → Fin d → ℝ) (M : ℝ),
    0 < M ∧
    (∀ i, (∑ k : Fin d, (u i k) ^ 2) = 1) ∧
    (∀ j, (∑ k : Fin d, (v j k) ^ 2) = 1) ∧
    (∀ x y : Fin n → Bool,
      |∑ i : Fin n, ∑ j : Fin n, A i j * (if x i then (1 : ℝ) else -1) * (if y j then (1 : ℝ) else -1)| ≤ M) ∧
    C * M ≤ ∑ i : Fin n, ∑ j : Fin n, A i j * (∑ k : Fin d, u i k * v j k)

theorem target_bound : target_pred (1.414213) := by
  let s : ℝ := Real.sqrt 2 / 2
  let A : Fin 2 → Fin 2 → ℝ := ![![1,1],![1,-1]]
  let u : Fin 2 → Fin 2 → ℝ := ![![1,0],![0,1]]
  let v : Fin 2 → Fin 2 → ℝ := ![![s,s],![s,-s]]
  have hs : s^2 = 1/2 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    dsimp only [s]
    nlinarith only [h]
  refine ⟨2,2,A,u,v,2,by norm_num,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [u,Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [v,Fin.sum_univ_two,hs]
  · intro x y
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      norm_num [A,Fin.sum_univ_two,hx0,hx1,hy0,hy1]
  · have h : (1.414213:ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    simp only [A,u,v,Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [s]
    linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
