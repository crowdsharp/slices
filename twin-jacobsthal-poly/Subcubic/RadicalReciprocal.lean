import Subcubic.RadicalFibers

/-! Absolutely convergent reciprocal sums on each radical fiber. The Euler
product is instantiated at the reciprocal function; its value is derived
from the totient product for a squarefree radical. -/
namespace Subcubic
open scoped BigOperators

noncomputable def natReciprocalHom : ℕ →* ℝ where
  toFun n := (n:ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [mul_inv, mul_comm]

theorem natReciprocalHom_prime_norm {p : ℕ} (hp : p.Prime) :
    ‖natReciprocalHom p‖ < 1 := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  change ‖(p:ℝ)⁻¹‖ < 1
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
  exact (inv_lt_one₀ (by linarith)).mpr hpR

theorem reciprocal_euler_factor {p : ℕ} (hp : p.Prime) :
    (1-(p:ℝ)⁻¹)⁻¹ = (p:ℝ)/(p-1:ℕ) := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  field_simp

theorem reciprocal_euler_product {d : ℕ} (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, (1-(p:ℝ)⁻¹)⁻¹) = (d:ℝ)/d.totient := by
  calc
    _ = ∏ p ∈ d.primeFactors, (p:ℝ)/(p-1:ℕ) :=
      Finset.prod_congr rfl (fun p hp => reciprocal_euler_factor (Nat.prime_of_mem_primeFactors hp))
    _ = (∏ p ∈ d.primeFactors, (p:ℝ))/(∏ p ∈ d.primeFactors, ((p-1:ℕ):ℝ)) :=
      Finset.prod_div_distrib
    _ = (d:ℝ)/d.totient := by
      have hnum : (∏ p ∈ d.primeFactors, (p:ℝ)) = d := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
      have hden : (∏ p ∈ d.primeFactors, ((p-1:ℕ):ℝ)) = d.totient := by
        rw [← squarefreeTotient_eq hd]
        simp only [squarefreeTotient, Nat.cast_prod]
      rw [hnum,hden]

theorem hasSum_reciprocal_factored {d : ℕ} (hd : Squarefree d) :
    HasSum (fun m : Nat.factoredNumbers d.primeFactors => (m.val:ℝ)⁻¹)
      ((d:ℝ)/d.totient) := by
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := natReciprocalHom) (fun hp => natReciprocalHom_prime_norm hp) d.primeFactors).2
  have hf : {p ∈ d.primeFactors | p.Prime} = d.primeFactors :=
    Finset.filter_true_of_mem (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  simpa only [hf, natReciprocalHom, MonoidHom.coe_mk, OneHom.coe_mk,
    reciprocal_euler_product hd] using h

theorem hasSum_reciprocal_radicalFiber {d : ℕ} (hd : Squarefree d) :
    HasSum (fun n : RadicalFiber d => (n.val:ℝ)⁻¹) ((d.totient:ℝ)⁻¹) := by
  apply (radicalFiberEquiv hd).hasSum_iff.mp
  have h := (hasSum_reciprocal_factored hd).mul_left (d:ℝ)⁻¹
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
  have he : (d:ℝ)⁻¹*((d:ℝ)/d.totient) = (d.totient:ℝ)⁻¹ := by
    field_simp
  simpa only [Function.comp_def, radicalFiberEquiv_apply, Nat.cast_mul,
    mul_inv, he] using h

theorem summable_reciprocal_radicalFiber {d : ℕ} (hd : Squarefree d) :
    Summable (fun n : RadicalFiber d => (n.val:ℝ)⁻¹) :=
  (hasSum_reciprocal_radicalFiber hd).summable

theorem tsum_reciprocal_radicalFiber {d : ℕ} (hd : Squarefree d) :
    (∑' n : RadicalFiber d, (n.val:ℝ)⁻¹) = (d.totient:ℝ)⁻¹ :=
  (hasSum_reciprocal_radicalFiber hd).tsum_eq

end Subcubic
