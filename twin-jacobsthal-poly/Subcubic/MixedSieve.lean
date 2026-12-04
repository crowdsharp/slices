import Subcubic.OddLinearWeighted
import Subcubic.SelbergOddSieve

/-! Finite assembly of the linear and Selberg regimes. Positivity of the
explicit scalar expression remains a numerical-window obligation. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

noncomputable def oddLinearWeightedBound (F C₁ : ℝ → ℝ) (ε z D K : ℝ)
    (T : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  K*(∑ p ∈ T, w p*oddLinearUpperKernel F C₁ ε z (D/p)/p)+
  (∑ p ∈ T, w p*oddLinearUpperKernel F C₁ ε z (D/p))+
  (4/9 : ℝ)*D*(∑ p ∈ T, w p/p)+(8/9 : ℝ)*(∑ p ∈ T, w p)

noncomputable def oddSelbergWeightedBound (K : ℝ) (T : Finset ℕ)
    (w : ℕ → ℝ) (W : ℕ → ℝ) : ℝ :=
  ∑ p ∈ T, w p*((K/p)/oddSelbergDenominator (W p)+
    (6241/10000 : ℝ)*(W p)^2/(oddSelbergDenominator (W p))^2)

theorem powerOddInterval_weighted_selberg_upper
    {x β z : ℝ} (hx : 1 ≤ x) (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) (hz : 2 < z)
    {T : Finset ℕ} {w W : ℕ → ℝ}
    (hT : ∀ p ∈ T, p.Prime ∧ z ≤ p) (hw : ∀ p ∈ T, 0 ≤ w p)
    (hW : ∀ p ∈ T, 9 ≤ W p ∧ W p < z) :
    (∑ p ∈ T, w p*(siftedSet (divisibleSet (powerOddInterval β x) p) z).card) ≤
      oddSelbergWeightedBound (powerOddInterval β x).card T w W := by
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpp,hzp⟩ := hT p hp
  have hp2 : p ≠ 2 := by intro he; subst p; norm_num at hzp; linarith
  have hpo := Nat.odd_iff.mpr (hpp.eq_two_or_odd.resolve_left hp2)
  exact mul_le_mul_of_nonneg_left
    (powerOddInterval_selberg_numerical_upper hx hβlo hβhi hX (hW p hp).1 (hW p hp).2
      hpp hpo ((hW p hp).2.trans_le hzp)).le (hw p hp)

theorem weighted_sieve_partition {A : Finset ℕ} {S T : Finset ℕ} {w : ℕ → ℝ}
    {z L R : ℝ} (hTS : T ⊆ S)
    (hL : (∑ p ∈ T, w p*(siftedSet (divisibleSet A p) z).card) ≤ L)
    (hR : (∑ p ∈ S \ T, w p*(siftedSet (divisibleSet A p) z).card) ≤ R) :
    (∑ p ∈ S, w p*(siftedSet (divisibleSet A p) z).card) ≤ L+R := by
  rw [← Finset.sum_sdiff hTS]
  linarith only [hL,hR]

theorem powerOddInterval_mixed_upper {F C₁ : ℝ → ℝ}
    (hupper : PublishedPrimeSetUpperInput F C₁)
    {x β : ℝ} (hx : 1 ≤ x) (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β)
    {T : Finset ℕ} {W : ℕ → ℝ} {Z z y D ε : ℝ}
    (hTS : T ⊆ primeWindow z y) (hy : 1 < y)
    (hpartial : PartialMertensInput Z ε) (hZ : 3 < Z) (hz : Z ≤ z)
    (hlevel : ∀ p ∈ T, z ≤ D/p) (hε : 0 < ε) (hεmax : ε ≤ 1/74)
    (hkernel : ∀ p ∈ T, 0 ≤ F (Real.log (D/p)/Real.log z)+
      ε*C₁ ε*Real.exp 2*sieveH (Real.log (D/p)/Real.log z))
    (hW : ∀ p ∈ primeWindow z y \ T, 9 ≤ W p ∧ W p < z) :
    (∑ p ∈ primeWindow z y, logWeight y p*
      (siftedSet (divisibleSet (powerOddInterval β x) p) z).card) ≤
      oddLinearWeightedBound F C₁ ε z D (powerOddInterval β x).card T (logWeight y)+
      oddSelbergWeightedBound (powerOddInterval β x).card
        (primeWindow z y \ T) (logWeight y) W := by
  apply weighted_sieve_partition hTS
  · exact powerOddInterval_weighted_linear_upper hupper hx hβlo hβhi hX
      (fun p hp => ⟨(mem_primeWindow.mp (hTS hp)).1,(mem_primeWindow.mp (hTS hp)).2.1⟩)
      (fun _ hp => logWeight_nonneg hy (hTS hp)) hpartial hZ hz hlevel hε hεmax hkernel
  · exact powerOddInterval_weighted_selberg_upper hx hβlo hβhi hX (by linarith)
      (fun p hp => ⟨(mem_primeWindow.mp (Finset.mem_sdiff.mp hp).1).1,
        (mem_primeWindow.mp (Finset.mem_sdiff.mp hp).1).2.1⟩)
      (fun _ hp => logWeight_nonneg hy (Finset.mem_sdiff.mp hp).1) hW

/-- A scalar window certificate implies the actual prime/semiprime witness.
The three local bounds must be proved; none is an external analytic input. -/
theorem subcubic_witness_from_scalar_bounds
    {x β k₂ z L U Q : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) (hk₂ : 0 < k₂) (hk₂hi : k₂ ≤ 5/2) (hz : 2 < z)
    (hL : L ≤ (siftedSet (powerOddInterval β x) z).card)
    (hU : (∑ p ∈ primeWindow z ((x^β)^(1/k₂)), logWeight ((x^β)^(1/k₂)) p*
      (siftedSet (divisibleSet (powerOddInterval β x) p) z).card) ≤ U)
    (hQ : (∑ p ∈ primeSquareWindow z ((x+1)^β-1),
      ((divisibleSet (powerOddInterval β x) (p^2)).card : ℝ)) ≤ Q)
    (hmargin : 0 < (3-k₂*(1+(1/10^14 : ℝ)))*L-U-(3-k₂*(1+(1/10^14 : ℝ)))*Q) :
    ∃ a : ℕ, InPowerInterval β x a ∧ OddSquarefreeAlmostPrime 2 a := by
  have hlam := (subcubic_lambda_positive hk₂hi).le
  have hlow := mul_le_mul_of_nonneg_left hL hlam
  have hsq := mul_le_mul_of_nonneg_left hQ hlam
  apply subcubic_sieve_expression_implies_witness hx hβlo hβhi hX hk₂ hk₂hi hz
  linarith only [hmargin,hlow,hsq,hU]

end Subcubic
