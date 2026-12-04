import Subcubic.OddLinearSieve

/-! Weighted summation with separate main, cardinality and remainder terms.
This is the finite Regimes I/II sum; the numerical quadrature is separate. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

noncomputable def oddLinearUpperKernel (F C₁ : ℝ → ℝ) (ε z D : ℝ) : ℝ :=
  (2*sieveDensity z)*
    (F (Real.log D/Real.log z)+ε*C₁ ε*Real.exp 2*sieveH (Real.log D/Real.log z))

/-- All four contributions are retained, including the exact weighted +1
cardinality sum and the weighted +8/9 remainder sum. -/
theorem weighted_odd_linear_upper_of_bounds {T : Finset ℕ} {w G : ℕ → ℝ}
    {A : Finset ℕ} {K D z : ℝ} (hw : ∀ p ∈ T, 0 ≤ w p)
    (hlocal : ∀ p ∈ T, ((siftedSet (divisibleSet A p) z).card : ℝ) ≤
      (K/p+1)*G p+(4/9 : ℝ)*(D/p)+8/9) :
    (∑ p ∈ T, w p*(siftedSet (divisibleSet A p) z).card) ≤
      K*(∑ p ∈ T, w p*G p/p)+(∑ p ∈ T, w p*G p)+
      (4/9 : ℝ)*D*(∑ p ∈ T, w p/p)+(8/9 : ℝ)*(∑ p ∈ T, w p) := by
  calc
    _ ≤ ∑ p ∈ T, w p*((K/p+1)*G p+(4/9 : ℝ)*(D/p)+8/9) :=
      Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hlocal p hp) (hw p hp))
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      ring

theorem oddBoard_weighted_linear_upper {F C₁ : ℝ → ℝ}
    (hupper : PublishedPrimeSetUpperInput F C₁) (m K : ℕ)
    {T : Finset ℕ} {w : ℕ → ℝ} {z D ε : ℝ}
    (hT : ∀ p ∈ T, p.Prime ∧ z ≤ p) (hw : ∀ p ∈ T, 0 ≤ w p)
    (hz : 2 < z) (hlevel : ∀ p ∈ T, z ≤ D/p)
    (hε : 0 < ε) (hεmax : ε ≤ 1/74)
    (hadm : PrimeSetAdmissibleAt oddPrimeUniverse ∅ ε z)
    (hkernel : ∀ p ∈ T, 0 ≤ F (Real.log (D/p)/Real.log z)+
      ε*C₁ ε*Real.exp 2*sieveH (Real.log (D/p)/Real.log z)) :
    (∑ p ∈ T, w p*(siftedSet (divisibleSet (oddBoard m K) p) z).card) ≤
      (K : ℝ)*(∑ p ∈ T, w p*oddLinearUpperKernel F C₁ ε z (D/p)/p)+
      (∑ p ∈ T, w p*oddLinearUpperKernel F C₁ ε z (D/p))+
      (4/9 : ℝ)*D*(∑ p ∈ T, w p/p)+(8/9 : ℝ)*(∑ p ∈ T, w p) := by
  apply weighted_odd_linear_upper_of_bounds hw
  intro p hp
  obtain ⟨hpp,hzp⟩ := hT p hp
  have hp2 : p ≠ 2 := by intro he; subst p; norm_num at hzp; linarith
  have hpo := Nat.odd_iff.mpr (hpp.eq_two_or_odd.resolve_left hp2)
  simpa only [oddLinearUpperKernel, mul_assoc, add_assoc] using
    oddBoard_linear_upper hupper m K hpp hpo hz hzp (hlevel p hp)
      hε hεmax hadm (hkernel p hp)

theorem powerOddInterval_weighted_linear_upper {F C₁ : ℝ → ℝ}
    (hupper : PublishedPrimeSetUpperInput F C₁)
    {x β : ℝ} (hx : 1 ≤ x) (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β)
    {T : Finset ℕ} {w : ℕ → ℝ} {Z z D ε : ℝ}
    (hT : ∀ p ∈ T, p.Prime ∧ z ≤ p) (hw : ∀ p ∈ T, 0 ≤ w p)
    (hpartial : PartialMertensInput Z ε) (hZ : 3 < Z) (hz : Z ≤ z)
    (hlevel : ∀ p ∈ T, z ≤ D/p) (hε : 0 < ε) (hεmax : ε ≤ 1/74)
    (hkernel : ∀ p ∈ T, 0 ≤ F (Real.log (D/p)/Real.log z)+
      ε*C₁ ε*Real.exp 2*sieveH (Real.log (D/p)/Real.log z)) :
    (∑ p ∈ T, w p*(siftedSet (divisibleSet (powerOddInterval β x) p) z).card) ≤
      ((powerOddInterval β x).card : ℝ)*
        (∑ p ∈ T, w p*oddLinearUpperKernel F C₁ ε z (D/p)/p)+
      (∑ p ∈ T, w p*oddLinearUpperKernel F C₁ ε z (D/p))+
      (4/9 : ℝ)*D*(∑ p ∈ T, w p/p)+(8/9 : ℝ)*(∑ p ∈ T, w p) := by
  rw [powerOddInterval_eq_board hx hβlo hβhi hX, oddBoard_card]
  exact oddBoard_weighted_linear_upper hupper _ _ hT hw (by linarith) hlevel hε hεmax
    (odd_prime_admissible_of_partial_mertens hpartial hZ hε.le hz) hkernel

end Subcubic
