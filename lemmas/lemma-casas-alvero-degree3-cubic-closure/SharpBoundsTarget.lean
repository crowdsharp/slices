import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_casas_alvero_degree3_cubic_closure/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Casas–Alvero Cubic Case (deg(P) = 3 Sharing Roots With P' and P'' Forces P(X) = c(X − a)³) (`lemma-casas-alvero-degree3-cubic-closure`): Shifting the double root z₁ of P (where P(z₁) = P'(z₁) = 0) to 0 writes P(X) = c X²(X − b); then P''(X) = 2c(3X − b) has sole root z₂ = b/3, and P(b/3) = c(b/3)²(−2b/3) = 0 forces b = 0. -/
def lemma_casas_alvero_degree3_cubic_closure_spec : Prop :=
  ∀ P : Polynomial ℂ,
    P.natDegree = 3 →
    (∃ z₁ : ℂ, P.eval z₁ = 0 ∧ (Polynomial.derivative P).eval z₁ = 0) →
    (∃ z₂ : ℂ, P.eval z₂ = 0 ∧ (Polynomial.derivative (Polynomial.derivative P)).eval z₂ = 0) →
    ∃ a c : ℂ, c ≠ 0 ∧ P = Polynomial.C c * (Polynomial.X - Polynomial.C a) ^ 3

theorem target_lemma : lemma_casas_alvero_degree3_cubic_closure_spec := by
  intro P hdeg h₁ h₂
  obtain ⟨z₁,hp₁,hd₁⟩ := h₁
  obtain ⟨z₂,hp₂,hd₂⟩ := h₂
  let a := P.coeff 3
  let b := P.coeff 2
  let c := P.coeff 1
  let d := P.coeff 0
  have ha : a ≠ 0 := by
    have hne : P ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hdeg; omega
    dsimp only [a]
    rw [← hdeg, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  have hP : P = Polynomial.C a * Polynomial.X^3 + Polynomial.C b * Polynomial.X^2 +
      Polynomial.C c * Polynomial.X + Polynomial.C d := by
    have hh := P.as_sum_range_C_mul_X_pow
    rw [hdeg] at hh
    simpa [a,b,c,d,Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using hh
  have hEval (z : ℂ) : P.eval z = a*z^3+b*z^2+c*z+d := by
    rw [hP]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  have hDer (z : ℂ) : (Polynomial.derivative P).eval z = 3*a*z^2+2*b*z+c := by
    rw [hP]
    simp [Polynomial.derivative_add,Polynomial.derivative_mul]
    ring
  have hDer₂ (z : ℂ) : (Polynomial.derivative (Polynomial.derivative P)).eval z = 6*a*z+2*b := by
    rw [hP]
    simp [Polynomial.derivative_add,Polynomial.derivative_mul]
    norm_num
    ring
  rw [hEval] at hp₁ hp₂
  rw [hDer] at hd₁
  rw [hDer₂] at hd₂
  have hB : b = -3*a*z₂ := by linear_combination (1/2:ℂ)*hd₂
  have hcub : 2*a*(z₁-z₂)^3 = 0 := by
    linear_combination (z₁-z₂)*hd₁ - hp₁ + hp₂ - ((z₁-z₂)^2/2)*hd₂
  have hdiff : z₁-z₂ = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hcub).resolve_left (mul_ne_zero (by norm_num) ha))
  have he : z₁ = z₂ := sub_eq_zero.mp hdiff
  rw [he] at hd₁
  have hC : c = 3*a*z₂^2 := by linear_combination hd₁ - 2*z₂*hB
  have hD : d = -a*z₂^3 := by linear_combination hp₂ - z₂^2*hB - z₂*hC
  refine ⟨z₂,a,ha,?_⟩
  rw [hP,hB,hC,hD]
  simp only [map_mul,map_neg,map_pow, map_ofNat]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
