import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_b74_hilbert_cond_vs_dim/ -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Hilbert Matrix Dimension n vs. Spectral Condition Number κ₂(H_n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧ ∃ (n : ℕ), 2 ≤ n ∧ x ≤ (n : ℝ) ∧ let H : Matrix (Fin n) (Fin n) ℝ := fun i j => 1 / ((i.1 + j.1 + 1 : ℕ) : ℝ); ∃ u v : Fin n → ℝ, (∑ i, (u i) ^ 2) = 1 ∧ (∑ i, (v i) ^ 2) = 1 ∧ ((10 : ℝ) ^ y) ^ 2 * (∑ i, (∑ j, H i j * v j) ^ 2) ≤ (∑ i, (∑ j, H i j * u j) ^ 2)

theorem target_point : pareto_pred (10) (25/2) := by
  refine ⟨by norm_num,by norm_num,10,by decide,le_rfl,?_⟩
  let H : Matrix (Fin 10) (Fin 10) ℝ := fun i j => 1 / ((i.val+j.val+1 : ℕ) : ℝ)
  let z (i : Fin 10) : ℝ :=
    match i.val with
    | 0 => 9609600
    | 1 => -832431600
    | 2 => 17758540800
    | 3 => -161602721280
    | 4 => 771285715200
    | 5 => -2121035716800
    | 6 => 3480673996800
    | 7 => -3363975014400
    | 8 => 1766086882560
    | 9 => -388375587600
    | _ => 0
  let u (i : Fin 10) : ℝ := if i=0 then 1 else 0
  let c := Real.sqrt (∑ i, (z i)^2)
  let v (i : Fin 10) := z i/c
  have hY : (10:ℝ)^25 ≤ ∑ i, (z i)^2 := by
    norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ,z]
  have hYpos : 0 < ∑ i, (z i)^2 := (by norm_num : (0:ℝ)<10^25).trans_le hY
  have hc : 0 < c := Real.sqrt_pos.2 hYpos
  have hcsq : c^2 = ∑ i, (z i)^2 := Real.sq_sqrt hYpos.le
  have hZ (i : Fin 10) : (∑ j, H i j*z j) = if i=6 then 1 else 0 := by
    fin_cases i <;> norm_num [H,z,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ]
  have hUunit : (∑ i, (u i)^2) = 1 := by
    simp only [u, apply_ite (fun a : ℝ => a^2), one_pow, zero_pow (by decide : (2:ℕ)≠0),
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hVunit : (∑ i, (v i)^2) = 1 := by
    simp only [v, div_pow, ← Finset.sum_div, hcsq, div_self hYpos.ne']
  have hU (i : Fin 10) : (∑ j, H i j * u j) = H i 0 := by
    simp only [u, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hF : 1 ≤ ∑ i, (∑ j, H i j*u j)^2 := by
    simp only [hU]
    have h := Finset.single_le_sum (f := fun i => (H i 0)^2)
      (fun i _ => sq_nonneg (H i 0)) (Finset.mem_univ (0:Fin 10))
    simpa [H] using h
  have hV : (∑ i, (∑ j, H i j*v j)^2) = (1/c)^2 := by
    simp only [v, ← mul_div_assoc, ← Finset.sum_div, hZ,
      apply_ite (fun a : ℝ => a/c), zero_div, apply_ite (fun a : ℝ => a^2),
      zero_pow (by decide : (2:ℕ)≠0), Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hExp : (((10:ℝ)^((25:ℝ)/2))^2) = (10:ℝ)^25 := by
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_natCast]
  refine ⟨u,v,hUunit,hVunit,?_⟩
  change (((10:ℝ)^((25:ℝ)/2))^2)*(∑ i, (∑ j,H i j*v j)^2) ≤ _
  rw [hExp,hV,div_pow,one_pow,←div_eq_mul_one_div]
  apply le_trans _ hF
  rw [div_le_one (sq_pos_of_pos hc),hcsq]
  exact hY

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
