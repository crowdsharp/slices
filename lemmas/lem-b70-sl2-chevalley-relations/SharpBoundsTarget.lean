import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Chevalley Basis Commutation Relations of sl₂(ℝ) -/
noncomputable def lem_b70_sl2_chevalley_relations_spec : Prop :=
  ∃ (H E F : Matrix (Fin 2) (Fin 2) ℝ), H.trace = 0 ∧ E.trace = 0 ∧ F.trace = 0 ∧ E ≠ 0 ∧ F ≠ 0 ∧ H * E - E * H = (2 : ℝ) • E ∧ H * F - F * H = (-2 : ℝ) • F ∧ E * F - F * E = H

theorem target_lemma : lem_b70_sl2_chevalley_relations_spec := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,-1]
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;0,0]
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![0,0;1,0]
  refine ⟨H,E,F,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [H,Matrix.trace,Fin.sum_univ_two]
  · norm_num [E,Matrix.trace,Fin.sum_univ_two]
  · norm_num [F,Matrix.trace,Fin.sum_univ_two]
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [E] at h01
  · intro h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) h
    norm_num [F] at h10
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H,E,F,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,Fin.sum_univ_two]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
