import Subcubic.FullSquareLoss

/-! Source-facing interfaces for Lemma 4.3. Positive sieve expressions remain
explicit obligations for the analytic windows, not new external assumptions. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem sifted_iff_coprime_odd_product {a : ℕ} {z : ℝ} (ha : Odd a) :
    Sifted z a ↔ Nat.Coprime a (∏ p ∈ primeWindow 3 z, p) := by
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro hs p hp
    obtain ⟨hpp,_,hpz⟩ := mem_primeWindow.mp hp
    exact (hpp.coprime_iff_not_dvd.mpr (hs p hpp hpz)).symm
  · intro hs p hpp hpz
    by_cases he : p=2
    · subst p
      intro hd
      exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr hd)
    · have hp3 : 3≤p := by have := hpp.two_le; omega
      have hpw : p ∈ primeWindow 3 z := mem_primeWindow.mpr ⟨hpp,by exact_mod_cast hp3,hpz⟩
      exact hpp.coprime_iff_not_dvd.mp (hs p hpw).symm

theorem omega_eq_distinct_prime_count {a : ℕ} (ha : Squarefree a) :
    Oppermann.omega a=a.primeFactors.card := by
  exact (List.toFinset_card_of_nodup ha.nodup_primeFactorsList).symm

theorem endpoint_logWeight_identity {X k₂ : ℝ} (hX : 1<X) (_hk₂ : 0<k₂) (p : ℕ) :
    logWeight (X^(1/k₂)) p = 1-k₂*Real.log p/Real.log X := by
  unfold logWeight
  rw [Real.log_rpow (by linarith : 0<X)]
  have hl := (Real.log_pos hX).ne'
  field_simp
  ring

theorem subcubic_lambda_positive {k₂ : ℝ} (hk₂ : k₂≤5/2) :
    0<3-k₂*(1+(1/10^14 : ℝ)) := by linarith only [hk₂]

/-- Instantiation on the actual subcubic odd interval, with the fixed endpoint
allowance 1+1e-14. The analytic windows must still prove hpositive. -/
theorem subcubic_sieve_expression_implies_witness
    {x β k₂ z : ℝ} (hx : 1≤x) (hβlo : (247/100 : ℝ)≤β) (hβhi : β≤5/2)
    (hX : (132*10^40 : ℝ)≤x^β) (hk₂ : 0<k₂) (hk₂hi : k₂≤5/2) (hz : 2<z)
    (hpositive : 0 < (3-k₂*(1+(1/10^14 : ℝ)))*(siftedSet (powerOddInterval β x) z).card -
      (∑ p ∈ primeWindow z ((x^β)^(1/k₂)), logWeight ((x^β)^(1/k₂)) p*
        (siftedSet (divisibleSet (powerOddInterval β x) p) z).card) -
      (3-k₂*(1+(1/10^14 : ℝ)))*(∑ p ∈ primeSquareWindow z ((x+1)^β-1),
        ((divisibleSet (powerOddInterval β x) (p^2)).card : ℝ))) :
    ∃ a : ℕ, InPowerInterval β x a ∧ OddSquarefreeAlmostPrime 2 a := by
  obtain ⟨a,ha,hP⟩ := endpoint_sieve_expression_implies_odd_squarefree_P2
    (A := powerOddInterval β x) (X := x^β) (U := (x+1)^β-1)
    (by intro a ha
        have hh := (mem_powerOddInterval.mp ha).1.1
        have hp : (0 : ℝ)<a := by linarith only [hX,hh]
        exact_mod_cast hp)
    (fun a ha => (mem_powerOddInterval.mp ha).1.2.le)
    (by linarith) hk₂ hz (subcubic_lambda_positive hk₂hi).le
    (uniform_power_endpoint_log_ratio hx hβlo hβhi hX).le hpositive
  exact ⟨a,(mem_powerOddInterval.mp ha).1,hP⟩

end Subcubic
