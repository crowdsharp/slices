import SmaleMeanValueDag.Specs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SmaleMeanValueDag.DegreeFourSmaleMeanValueEliminator
open Polynomial

private noncomputable def lin (u : ℂ) : Polynomial ℂ := 1 - C u * X

/-- An exact normalized critical-value formula for a quartic with split derivative. -/
private theorem quartic_quotient_formula (P : Polynomial ℂ) (d u v w : ℂ)
    (h0 : P.eval 0 = 0)
    (hder : P.derivative = C d * lin u * lin v * lin w)
    (z : ℂ) (hz : z ≠ 0) :
    P.eval z / z =
      d * (1 - (u+v+w)*z/2 + (u*v+u*w+v*w)*z^2/3 - u*v*w*z^3/4) := by
  let s := u+v+w
  let t := u*v+u*w+v*w
  let r := u*v*w
  let Q : Polynomial ℂ :=
    C d * X - C (d*s/2) * X^2 + C (d*t/3) * X^3 - C (d*r/4) * X^4
  have h2 : d*s/2*2 = d*s := by ring
  have h3 : d*t/3*3 = d*t := by ring
  have h4 : d*r/4*4 = d*r := by ring
  have hQ : Q.derivative = C d * lin u * lin v * lin w := by
    simp only [Q,derivative_sub,derivative_add,derivative_C_mul_X,derivative_C_mul_X_pow]
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    rw [h2,h3,h4]
    simp only [lin,s,t,r,map_add,map_mul]
    ring
  have hPQ : P = Q := sub_eq_zero.mp (by
    have hd : (P-Q).derivative = 0 := by rw [derivative_sub,hder,hQ,sub_self]
    have he : (P-Q).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero,eval_sub,h0]; simp [Q]
    rw [eq_C_of_derivative_eq_zero hd,he,map_zero])
  rw [hPQ]
  simp only [Q,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X,s,t,r]
  field_simp [hz]

private def numerator (u v w : ℂ) := 6*u^2 - 2*u*v - 2*u*w + v*w

private def T (x y z : ℂ) := x - 2*y - 2*z

private theorem normSq_weighted (x y : ℂ) :
    Complex.normSq (6*x+y) ≤ 54*Complex.normSq x + 3*Complex.normSq y := by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  norm_num
  nlinarith only [sq_nonneg (3*x.re-y.re),sq_nonneg (3*x.im-y.im)]

private theorem normSq_transform (x y z : ℂ) :
    Complex.normSq (T x y z) + Complex.normSq (T y x z) + Complex.normSq (T z x y) =
      9 * (Complex.normSq x + Complex.normSq y + Complex.normSq z) := by
  simp only [T,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  norm_num
  ring

private theorem numerator_squares (u v w : ℂ) :
    Complex.normSq (numerator u v w) + Complex.normSq (numerator v u w) +
      Complex.normSq (numerator w u v) ≤
      81 * (Complex.normSq (u^2) + Complex.normSq (v^2) + Complex.normSq (w^2)) := by
  let x := v*w
  let y := u*w
  let z := u*v
  have h₁ : numerator u v w = 6*u^2 + T x y z := by simp only [numerator,T,x,y,z]; ring
  have h₂ : numerator v u w = 6*v^2 + T y x z := by simp only [numerator,T,x,y,z]; ring
  have h₃ : numerator w u v = 6*w^2 + T z x y := by simp only [numerator,T,x,y,z]; ring
  have hx := normSq_weighted (u^2) (T x y z)
  have hy := normSq_weighted (v^2) (T y x z)
  have hz := normSq_weighted (w^2) (T z x y)
  have ht := normSq_transform x y z
  have hp : Complex.normSq x + Complex.normSq y + Complex.normSq z ≤
      Complex.normSq (u^2) + Complex.normSq (v^2) + Complex.normSq (w^2) := by
    simp only [x,y,z,pow_two,Complex.normSq_mul]
    nlinarith only [sq_nonneg (Complex.normSq u-Complex.normSq v),
      sq_nonneg (Complex.normSq u-Complex.normSq w),sq_nonneg (Complex.normSq v-Complex.normSq w)]
  rw [h₁,h₂,h₃]
  linarith only [hx,hy,hz,ht,hp]

private theorem small_numerator (u v w : ℂ) :
    Complex.normSq (numerator u v w) ≤ 81 * Complex.normSq (u^2) ∨
    Complex.normSq (numerator v u w) ≤ 81 * Complex.normSq (v^2) ∨
    Complex.normSq (numerator w u v) ≤ 81 * Complex.normSq (w^2) := by
  by_cases hu : Complex.normSq (numerator u v w) ≤ 81 * Complex.normSq (u^2)
  · exact Or.inl hu
  by_cases hv : Complex.normSq (numerator v u w) ≤ 81 * Complex.normSq (v^2)
  · exact Or.inr (Or.inl hv)
  refine Or.inr (Or.inr ?_)
  linarith only [lt_of_not_ge hu,lt_of_not_ge hv,numerator_squares u v w]

private theorem bound_at_root (P : Polynomial ℂ) {a b c : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h0 : P.eval 0 = 0)
    (hder : P.derivative = C (P.derivative.eval 0) * lin a⁻¹ * lin b⁻¹ * lin c⁻¹)
    (hsm : Complex.normSq (numerator a⁻¹ b⁻¹ c⁻¹) ≤ 81 * Complex.normSq ((a⁻¹)^2)) :
    P.derivative.eval a = 0 ∧ a ≠ 0 ∧
      ‖P.eval a / a‖ ≤ (((4-1 : ℕ) : ℝ)/(4:ℝ))*‖P.derivative.eval 0‖ := by
  refine ⟨by rw [hder]; simp [lin,ha],ha,?_⟩
  have eqratio : P.eval a / a =
      P.derivative.eval 0 * (numerator a⁻¹ b⁻¹ c⁻¹ / ((12:ℂ)*(a⁻¹)^2)) := by
    rw [quartic_quotient_formula P _ a⁻¹ b⁻¹ c⁻¹ h0 hder a ha]
    simp only [numerator]
    field_simp [ha,hb,hc]
    <;> ring
  have hreal : ‖numerator a⁻¹ b⁻¹ c⁻¹‖ ≤ 9*‖(a⁻¹)^2‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    simp only [Complex.normSq_eq_norm_sq] at hsm
    have e : (9*‖(a⁻¹)^2‖)^2 = 81 * ‖(a⁻¹)^2‖^2 := by ring
    simpa only [e] using hsm
  have hratio : ‖numerator a⁻¹ b⁻¹ c⁻¹ / ((12:ℂ)*(a⁻¹)^2)‖ ≤ 3/4 := by
    rw [Complex.norm_div,Complex.norm_mul]
    norm_num only [Complex.norm_ofNat]
    apply (div_le_iff₀ (by
      have h := norm_pos_iff.mpr (pow_ne_zero 2 (inv_ne_zero ha))
      positivity)).mpr
    linarith only [hreal]
  rw [eqratio,norm_mul]
  norm_num only [Nat.reduceSub,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left hratio (norm_nonneg _)).trans (by rw [mul_comm])

private theorem factor_normalized (a : ℂ) (ha : a ≠ 0) :
    X - C a = C (-a) * lin a⁻¹ := by
  have h : (-a)*a⁻¹ = -1 := by simp [ha]
  calc
    X - C a = C (-a) - C (-1) * X := by simp [sub_eq_add_neg,add_comm]
    _ = _ := by rw [lin,mul_sub,mul_one,← mul_assoc,← map_mul,h]

theorem deg4_smale_mv_ok : Specs.DegreeFourSmaleMeanValueEliminatorSpec := by
  intro P hdeg _ h0 hconst
  have hsplit : P.derivative.Splits := IsAlgClosed.splits _
  have hcard : P.derivative.roots.card = 3 := by
    rw [← hsplit.natDegree_eq_card_roots,natDegree_derivative,hdeg]
  obtain ⟨a,R,hRa,hR⟩ := Multiset.card_eq_succ_iff.mp hcard
  obtain ⟨b,S,hRb,hS⟩ := Multiset.card_eq_succ_iff.mp hR
  obtain ⟨c,T,hRc,hT⟩ := Multiset.card_eq_succ_iff.mp hS
  have hT₀ := Multiset.card_eq_zero.mp hT
  let L := P.derivative.leadingCoeff
  have hf : P.derivative = C L * (X-C a) * (X-C b) * (X-C c) := by
    conv_lhs => rw [hsplit.eq_prod_roots,← hRa,← hRb,← hRc,hT₀]
    simp [L,mul_assoc]
  have hd0 : P.derivative.eval 0 = L * (-a) * (-b) * (-c) := by
    conv_lhs => rw [hf]
    simp
  have ha : a ≠ 0 := fun h => hconst (hd0.trans (by simp [h]))
  have hb : b ≠ 0 := fun h => hconst (hd0.trans (by simp [h]))
  have hc : c ≠ 0 := fun h => hconst (hd0.trans (by simp [h]))
  have he : P.derivative =
      C (P.derivative.eval 0) * lin a⁻¹ * lin b⁻¹ * lin c⁻¹ := by
    conv_lhs => rw [hf,factor_normalized a ha,factor_normalized b hb,factor_normalized c hc]
    rw [hd0]
    simp only [map_mul]
    ac_rfl
  rcases small_numerator a⁻¹ b⁻¹ c⁻¹ with h | h | h
  · exact ⟨a,bound_at_root P ha hb hc h0 he h⟩
  · exact ⟨b,bound_at_root P hb ha hc h0 (he.trans (by ac_rfl)) h⟩
  · exact ⟨c,bound_at_root P hc ha hb h0 (he.trans (by ac_rfl)) h⟩

#print axioms deg4_smale_mv_ok
end SmaleMeanValueDag.DegreeFourSmaleMeanValueEliminator
