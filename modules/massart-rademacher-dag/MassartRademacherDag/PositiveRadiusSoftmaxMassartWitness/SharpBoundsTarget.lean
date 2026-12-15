import MassartRademacherDag.Specs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from CrowdSharp Massart summit record #160 by albenweeks.
namespace MassartRademacherDag.PositiveRadiusSoftmaxMassartWitness

private theorem rademacher_mgf {m : ℕ} (a : Fin m → ℝ) (l : ℝ) :
    (1/(2:ℝ)^m) * (∑ σ : Fin m → Bool, Real.exp (l*(∑ i, if σ i then a i else -a i))) ≤
      Real.exp (l^2*(∑ i, (a i)^2)/2) := by
  let b := fun (i : Fin m) (s : Bool) => Real.exp (l*(if s then a i else -a i))
  have hf : (∑ σ : Fin m → Bool, Real.exp (l*(∑ i, if σ i then a i else -a i))) =
      ∏ i, ∑ s : Bool, b i s := by
    simp only [Finset.mul_sum, Real.exp_sum]
    have h := Finset.sum_prod_piFinset (ι := Fin m) (Finset.univ : Finset Bool) b
    simpa only [Fintype.piFinset_univ] using h
  rw [hf, show 1/(2:ℝ)^m = ∏ _i : Fin m, (1/2:ℝ) by simp [one_div],
    ← Finset.prod_mul_distrib]
  have hbit (i : Fin m) : (1/2:ℝ)*(∑ s : Bool, b i s) = Real.cosh (l*a i) := by
    rw [Fintype.univ_bool,Real.cosh_eq]
    simp [b,mul_neg,div_eq_mul_inv,mul_comm]
  simp_rw [hbit]
  calc
    _ ≤ ∏ i : Fin m, Real.exp ((l*a i)^2/2) :=
      Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
        (fun i _ => Real.cosh_le_exp_half_sq _)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [mul_pow,← Finset.sum_div,← Finset.mul_sum]

theorem pos_radius_softmax_massart_ok :
    MassartRademacherDag.Specs.PositiveRadiusSoftmaxMassartWitnessSpec := by
  intro N m R v choice hN hR hv
  classical
  let X := fun σ : Fin m → Bool => ∑ i, if σ i then v (choice σ) i else -v (choice σ) i
  let μ := (1/(2:ℝ)^m) * ∑ σ, X σ
  change μ ≤ _
  have hN' : 1 < (N:ℝ) := by exact_mod_cast (show 1<N by omega)
  let T := Real.sqrt (2*Real.log (N:ℝ))
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos hN'
  have hT : 0 < T := Real.sqrt_pos.2 (by positivity)
  have hT2 : T^2 = 2*Real.log (N:ℝ) := Real.sq_sqrt (by positivity)
  let l := T/R
  have hl : 0 < l := div_pos hT hR
  have hK : (2:ℝ)^m ≠ 0 := by positivity
  have hw : (∑ _σ : Fin m → Bool, (1/(2:ℝ)^m))=1 := by
    simp [Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,hK]
  have hjensen := ConvexOn.map_sum_le convexOn_exp
    (t := (Finset.univ : Finset (Fin m → Bool))) (w := fun _ => (1/(2:ℝ)^m))
    (p := fun σ => l*X σ) (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
  have hpoint (σ : Fin m → Bool) :
      Real.exp (l*X σ) ≤ ∑ j : Fin N,
        Real.exp (l*(∑ i, if σ i then v j i else -v j i)) := by
    exact Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ (choice σ))
  have hexp : Real.exp (l*μ) ≤ Real.exp (Real.log (N:ℝ)+l^2*R^2/2) := by
    calc
      _ ≤ (1/(2:ℝ)^m) * ∑ σ, Real.exp (l*X σ) := by
        simpa only [smul_eq_mul, ← Finset.mul_sum, μ, mul_left_comm] using hjensen
      _ ≤ (1/(2:ℝ)^m) * (∑ σ : Fin m → Bool, ∑ j : Fin N,
            Real.exp (l*(∑ i, if σ i then v j i else -v j i))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hpoint σ) (by positivity)
      _ ≤ ∑ _j : Fin N, Real.exp (l^2*R^2/2) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        refine (rademacher_mgf (v j) l).trans (Real.exp_le_exp.mpr ?_)
        have h := mul_le_mul_of_nonneg_left (hv j) (sq_nonneg l)
        linarith only [h]
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Real.exp_add]
        rw [Real.exp_log (zero_lt_one.trans hN')]
  have hbound := Real.exp_le_exp.mp hexp
  change μ ≤ T*R
  apply le_of_mul_le_mul_left _ hl
  calc
    _ ≤ Real.log (N:ℝ)+l^2*R^2/2 := hbound
    _ = l*(T*R) := by
      dsimp [l]
      field_simp
      nlinarith only [hT2]

end MassartRademacherDag.PositiveRadiusSoftmaxMassartWitness
