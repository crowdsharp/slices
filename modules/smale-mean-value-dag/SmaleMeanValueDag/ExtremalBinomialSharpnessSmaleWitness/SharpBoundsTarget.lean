import SmaleMeanValueDag.Specs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SmaleMeanValueDag.ExtremalBinomialSharpnessSmaleWitness

theorem binomial_sharp_smale_ok : Specs.ExtremalBinomialSharpnessSmaleWitnessSpec := by
  intro d hd
  let P : Polynomial ℂ := Polynomial.X^d - Polynomial.C (d:ℂ) * Polynomial.X
  have hd₀ : d ≠ 0 := by omega
  have hC : (d : ℂ) ≠ 0 := by exact_mod_cast hd₀
  have hR : (d : ℝ) ≠ 0 := by exact_mod_cast hd₀
  have hlt : (Polynomial.C (d : ℂ) * Polynomial.X).natDegree < (Polynomial.X^d : Polynomial ℂ).natDegree := by
    rw [Polynomial.natDegree_C_mul_X _ hC,Polynomial.natDegree_X_pow]
    omega
  have hdeg : P.natDegree = d := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,Polynomial.natDegree_X_pow]
  have hM : P.Monic := by
    change (Polynomial.X^d - Polynomial.C (d:ℂ) * Polynomial.X).Monic
    exact Polynomial.monic_X_pow_sub (by
      have h := Polynomial.degree_lt_degree hlt
      simpa only [Polynomial.degree_X_pow] using h)
  have hEval (z : ℂ) : P.eval z = z^d - (d:ℂ)*z := by
    simp [P]
  have hDer (z : ℂ) : (Polynomial.derivative P).eval z = (d:ℂ)*(z^(d-1)-1) := by
    simp [P,Polynomial.derivative_X_pow]
    ring
  have hd₁ : d - 1 ≠ 0 := by omega
  have hAtZero : (Polynomial.derivative P).eval 0 = -(d:ℂ) := by
    rw [hDer,zero_pow hd₁]
    ring
  refine ⟨P,hdeg,hM,by simp [hEval,hd₀],hAtZero ▸ neg_ne_zero.mpr hC, ?_⟩
  intro ζ hζ
  have hne : ζ ≠ 0 := by
    intro h
    rw [h,hAtZero] at hζ
    exact (neg_ne_zero.mpr hC) hζ
  have hpow : ζ^(d-1) = 1 := by
    rw [hDer] at hζ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hζ).resolve_left hC)
  have hpow' : ζ^d = ζ := by
    calc
      ζ^d = ζ^(d-1+1) := by congr 1; omega
      _ = ζ := by rw [pow_succ,hpow,one_mul]
  refine ⟨hne, ?_⟩
  rw [hEval,hpow',show ζ-(d:ℂ)*ζ = (1-(d:ℂ))*ζ by ring,
    mul_div_cancel_right₀ _ hne,hAtZero,norm_neg,Complex.norm_natCast,
    div_mul_cancel₀ _ hR,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast (show 1 ≤ d by omega)))]
  ring

#print axioms binomial_sharp_smale_ok
end SmaleMeanValueDag.ExtremalBinomialSharpnessSmaleWitness
