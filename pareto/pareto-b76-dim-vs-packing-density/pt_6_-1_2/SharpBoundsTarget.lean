import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_b76_dim_vs_packing_density/ -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Dimension d vs. Optimal Sphere Packing Density Δ_d -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ ∃ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ), 2 ≤ d ∧ x ≤ (d : ℝ) ∧ B.det ≠ 0 ∧ (∀ z : Fin d → ℤ, z ≠ 0 → 4 ≤ ∑ i, (∑ j, B i j * (z j : ℝ)) ^ 2) ∧ (10 : ℝ) ^ y ≤ (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) / |B.det|

private theorem int_sq_ge_one {a : ℤ} (ha : a ≠ 0) : 1 ≤ a^2 := by
  rcases lt_or_gt_of_ne ha with h|h
  · nlinarith only [mul_nonneg (show 0 ≤ -a-1 by omega)
      (show 0 ≤ -a+1 by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ a+1 by omega)]

private theorem int_sq_ge_four {a : ℤ} (he : a % 2 = 0) (ha : a ≠ 0) : 4 ≤ a^2 := by
  rcases lt_or_gt_of_ne ha with h|h
  · nlinarith only [mul_nonneg (show 0 ≤ -a-2 by omega) (show 0 ≤ -a+2 by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a+2 by omega)]

private def basisEntry (i j : Fin 6) : ℤ :=
  if i=Fin.last 5 then (if j=Fin.last 5 then 2 else -1) else if j=i then 1 else 0

private noncomputable def basis : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => Real.sqrt 2*(basisEntry i j:ℝ)

private def coords (z : Fin 6 → ℤ) (i : Fin 6) : ℤ := ∑ j, basisEntry i j*z j

private theorem coord_prefix (z : Fin 6 → ℤ) (i : Fin 5) :
    coords z i.castSucc = z i.castSucc := by
  simp only [coords,basisEntry,Fin.castSucc_ne_last,ite_false,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem coord_last (z : Fin 6 → ℤ) :
    coords z (Fin.last 5) = -(∑ i : Fin 5, z i.castSucc)+2*z (Fin.last 5) := by
  rw [coords,Fin.sum_univ_castSucc]
  simp only [basisEntry,ite_true,Fin.castSucc_ne_last,ite_false,neg_one_mul,Finset.sum_neg_distrib]

private theorem det_basis : basis.det = 16 := by
  have htri : basis.IsLowerTriangular := by
    intro i j h
    change i<j at h
    have hi : i≠Fin.last 5 := by
      intro he
      subst i
      exact (not_lt_of_ge (Fin.le_last j)) h
    simp only [basis,basisEntry,hi,ne_of_gt h,ite_false,Int.cast_zero,mul_zero]
  rw [Matrix.det_of_isLowerTriangular basis htri,Fin.prod_univ_castSucc]
  have h2 : Real.sqrt 2 ^ 2=2 := Real.sq_sqrt (by norm_num)
  simp only [basis,basisEntry,Fin.castSucc_ne_last,ite_true,ite_false,Int.cast_one,mul_one,
    Int.cast_ofNat,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  calc
    Real.sqrt 2 ^ 5 * (Real.sqrt 2 * 2) = (Real.sqrt 2 ^ 2)^3*2 := by ring
    _ = 16 := by rw [h2]; norm_num

private theorem min_integer_norm {z : Fin 6 → ℤ}
    (hz : z ≠ fun _ => 0) (hpar : (∑ i, z i)%2=0) : 2 ≤ ∑ i, (z i)^2 := by
  have he : ∃ i, z i ≠ 0 := by
    by_contra hn
    apply hz
    funext i
    by_contra hi
    exact hn ⟨i,hi⟩
  obtain ⟨i,hi⟩ := he
  by_cases hj : ∃ j, j≠i ∧ z j≠0
  · obtain ⟨j,hji,hj⟩ := hj
    have ht := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => (z k)^2)
      (Finset.subset_univ ({i,j}:Finset (Fin 6))) (fun k _ _ => sq_nonneg (z k))
    rw [Finset.sum_pair hji.symm] at ht
    have h1 := int_sq_ge_one hi
    have h2 := int_sq_ge_one hj
    omega
  · have hz' (j : Fin 6) (h : j≠i) : z j=0 := by
      by_contra hn
      exact hj ⟨j,h,hn⟩
    have hsum : (∑ j, z j)=z i :=
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h => hz' j h)
    rw [hsum] at hpar
    have h1 := int_sq_ge_four hpar hi
    have h2 := Finset.single_le_sum (f := fun k => (z k)^2)
      (fun k _ => sq_nonneg (z k)) (Finset.mem_univ i)
    omega

private theorem basis_min (z : Fin 6 → ℤ) (hz : z≠0) :
    4 ≤ ∑ i, (∑ j, basis i j*(z j:ℝ))^2 := by
  have hz' : coords z ≠ fun _ => 0 := by
    intro he
    have hpre (i : Fin 5) : z i.castSucc=0 := by
      rw [← coord_prefix z i]
      exact congrFun he i.castSucc
    have hsum : (∑ i : Fin 5, z i.castSucc)=0 := by simp only [hpre,Finset.sum_const_zero]
    have hlast := congrFun he (Fin.last 5)
    rw [coord_last,hsum] at hlast
    have hlast' : z (Fin.last 5)=0 := by change -0+2*z (Fin.last 5)=0 at hlast; omega
    apply hz
    funext i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast'
    · exact hpre
  have hsum : (∑ i, coords z i)%2=0 := by
    rw [Fin.sum_univ_castSucc,coord_last]
    simp only [coord_prefix]
    omega
  have hnorm := min_integer_norm hz' hsum
  have hreal : (2:ℝ) ≤ ((∑ i, (coords z i)^2 : ℤ):ℝ) := by exact_mod_cast hnorm
  push_cast at hreal
  have hrow (i : Fin 6) : ∑ j, basis i j * (z j:ℝ) = Real.sqrt 2*(coords z i:ℝ) := by
    simp only [basis,mul_assoc,← Finset.mul_sum,coords,Int.cast_sum,Int.cast_mul]
  simp_rw [hrow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← Finset.mul_sum]
  linarith only [hreal]

private theorem density_lower : (8/25:ℝ) ≤ Real.pi^3/(6*16) := by
  have hp : (3141592653 / 1000000000 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d20]
  apply (le_div_iff₀ (by norm_num)).mpr
  calc
    (8/25:ℝ)*(6*16) ≤ (3141592653/1000000000:ℝ)^3 := by norm_num
    _ ≤ Real.pi^3 := pow_le_pow_left₀ (by norm_num) hp 3

private theorem log_bound : (10:ℝ)^((-1:ℝ)/2) ≤ 8/25 := by
  have h : ((10:ℝ)^((-1:ℝ)/2))^2=1/10 := by
    rw [← Real.rpow_natCast ((10:ℝ)^((-1:ℝ)/2)) 2,← Real.rpow_mul (by norm_num)]
    rw [show ((-1:ℝ)/2)*(↑(2:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one]
    norm_num
  apply le_of_not_gt
  intro hn
  have hh := pow_lt_pow_left₀ hn (by norm_num : (0:ℝ) ≤ 8/25) (by decide : (2:ℕ)≠0)
  rw [h] at hh
  exact (not_lt_of_ge (by norm_num : (1/10:ℝ) ≤ (8/25:ℝ)^2)) hh

theorem target_point : pareto_pred (6) (-1/2) := by
  unfold pareto_pred
  refine ⟨by norm_num,6,basis,by norm_num,by norm_num,?_,basis_min,?_⟩
  · rw [det_basis]
    norm_num
  · rw [det_basis,abs_of_nonneg (by norm_num)]
    have hγ : Real.Gamma ((3:ℝ)+1)=6 := by
      simpa [Nat.factorial] using Real.Gamma_nat_eq_factorial 3
    change (10:ℝ)^((-1:ℝ)/2) ≤
      ((Real.pi^((6:ℝ)/2)) / Real.Gamma ((6:ℝ)/2+1)) / 16
    rw [show (6:ℝ)/2 = 3 by norm_num,hγ,
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,div_div]
    exact log_bound.trans density_lower

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
