import Subcubic.EulerFiniteBounds
import Subcubic.EulerFiniteSubsets

/-! The paper's two numerical Euler constants, including convergence of the
actual infinite products. No Euler bound is an external premise. -/
namespace Subcubic
open scoped BigOperators

theorem euler_product_bound_from_split {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p)
    {A B C : ℝ} (hA : 0 ≤ A)
    (hsmall : eulerFiniteBlock f 0 1860 ≤ A)
    (htail : ∀ s : Finset ℕ, (∀ p ∈ s, Odd p ∧ 3722 < p) →
      (∏ p ∈ s, (1+f p)) ≤ B)
    (hnum : A*B ≤ C) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p) :
    (∏ p ∈ s, (1+f p)) ≤ C := by
  have h1 := (euler_small_subset_le_block f hf (s.filter (fun p => p ≤ 3722)) (by
    intro p hp
    have hh := Finset.mem_filter.mp hp
    exact ⟨(hs p hh.1).1,(hs p hh.1).2,hh.2⟩)).trans hsmall
  have h2 := htail (s.filter (fun p => 3722 < p)) (by
    intro p hp
    have hh := Finset.mem_filter.mp hp
    exact ⟨(hs p hh.1).2,hh.2⟩)
  rw [euler_prime_product_split]
  exact (mul_le_mul h1 h2 (Finset.prod_nonneg (fun p _ => by linarith [hf p])) hA).trans hnum

theorem eulerPrimeOne_finite_constant (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p) :
    (∏ p ∈ s, (1+eulerPrimeOneTerm p)) ≤ (164014/100000:ℝ) := by
  apply euler_product_bound_from_split eulerPrimeOneTerm_nonneg (by norm_num)
    euler_finite_products_upper.1 (B:=(10002687811/10000000000:ℝ))
  · intro t ht
    exact (eulerPrimeOne_finite_product_le t ht).trans exp_one_over_3721_upper.le
  · norm_num
  · exact hs

theorem eulerPrimeSqrt_finite_constant (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p) :
    (∏ p ∈ s, (1+eulerPrimeSqrtTerm p)) ≤ (310784/100000:ℝ) := by
  apply euler_product_bound_from_split eulerPrimeSqrtTerm_nonneg (by norm_num)
    euler_finite_products_upper.2 (B:=(10333302979/10000000000:ℝ))
  · intro t ht
    exact (eulerPrimeSqrt_finite_product_le t ht).trans exp_two_over_61_upper.le
  · norm_num
  · exact hs

theorem infinite_product_of_bounded_nonnegative_factors {ι : Type*} {f : ι → ℝ}
    {C : ℝ} (hf : ∀ i, 0 ≤ f i) (hC : 0 < C)
    (hb : ∀ s : Finset ι, (∏ i ∈ s, (1+f i)) ≤ C) :
    Multipliable (fun i => 1+f i) ∧ (∏' i, (1+f i)) ≤ C := by
  have hpos : ∀ i, 0 < 1+f i := fun i => by linarith [hf i]
  have hlog0 : ∀ i, 0 ≤ Real.log (1+f i) :=
    fun i => Real.log_nonneg (by linarith [hf i])
  have hlogs : ∀ s : Finset ι, (∑ i ∈ s, Real.log (1+f i)) ≤ Real.log C := by
    intro s
    rw [← Real.log_prod s (fun i => 1+f i) (fun i _ => (hpos i).ne')]
    exact Real.log_le_log (Finset.prod_pos (fun i _ => hpos i)) (hb s)
  have hsum : Summable (fun i => Real.log (1+f i)) := summable_of_sum_le hlog0 hlogs
  have hp := hsum.hasSum.rexp
  have he : (Real.exp ∘ fun i => Real.log (1+f i)) = (fun i => 1+f i) := by
    funext i
    exact Real.exp_log (hpos i)
  rw [he] at hp
  refine ⟨hp.multipliable,?_⟩
  rw [hp.tprod_eq, ← Real.exp_log hC]
  exact Real.exp_le_exp.mpr (tsum_le_of_sum_le hsum hlogs)

def OddEulerPrime := {p : ℕ // p.Prime ∧ Odd p}

noncomputable def selbergEulerOne : ℝ := ∏' p : OddEulerPrime, (1+eulerPrimeOneTerm p.val)
noncomputable def selbergEulerSqrt : ℝ := ∏' p : OddEulerPrime, (1+eulerPrimeSqrtTerm p.val)

theorem selbergEulerOne_converges_and_bound :
    Multipliable (fun p : OddEulerPrime => 1+eulerPrimeOneTerm p.val) ∧
      selbergEulerOne ≤ (164014/100000:ℝ) := by
  unfold selbergEulerOne
  apply infinite_product_of_bounded_nonnegative_factors
    (f:=fun p : OddEulerPrime => eulerPrimeOneTerm p.val)
    (fun p => eulerPrimeOneTerm_nonneg p.val) (by norm_num)
  intro s
  classical
  have h := eulerPrimeOne_finite_constant (s.image Subtype.val) (by
    intro p hp
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hp
    exact p.property)
  rwa [Finset.prod_image (fun _ _ _ _ he => Subtype.val_injective he)] at h

theorem selbergEulerSqrt_converges_and_bound :
    Multipliable (fun p : OddEulerPrime => 1+eulerPrimeSqrtTerm p.val) ∧
      selbergEulerSqrt ≤ (310784/100000:ℝ) := by
  unfold selbergEulerSqrt
  apply infinite_product_of_bounded_nonnegative_factors
    (f:=fun p : OddEulerPrime => eulerPrimeSqrtTerm p.val)
    (fun p => eulerPrimeSqrtTerm_nonneg p.val) (by norm_num)
  intro s
  classical
  have h := eulerPrimeSqrt_finite_constant (s.image Subtype.val) (by
    intro p hp
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hp
    exact p.property)
  rwa [Finset.prod_image (fun _ _ _ _ he => Subtype.val_injective he)] at h

end Subcubic
