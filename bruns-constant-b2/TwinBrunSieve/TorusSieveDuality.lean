import TwinBrunSieve.DisjointTorusPackets

/-! The Hilbert-space step of the weighted sieve. The packet energy and
pairing hypotheses are explicit; construction of the Vaaler packets is
not asserted by these theorems. -/
namespace TwinBrunSieve
open MeasureTheory
open scoped BigOperators
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Cauchy--Schwarz cancellation with a positive denominator, including zero mass. -/
theorem sieve_duality_cancellation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S J : E) {D U : ℝ} (hD : 0 < D) (hU : 0 ≤ U)
    (henergy : ‖J‖^2 ≤ D) (hpair : D*U ≤ (inner (𝕜 := ℂ) J S).re) :
    D*U^2 ≤ ‖S‖^2 := by
  have hcs : (inner (𝕜 := ℂ) J S).re ≤ ‖J‖*‖S‖ := re_inner_le_norm (𝕜 := ℂ) J S
  have hm : D*U ≤ ‖J‖*‖S‖ := hpair.trans hcs
  have hsq := (sq_le_sq₀ (mul_nonneg hD.le hU)
    (mul_nonneg (norm_nonneg J) (norm_nonneg S))).mpr hm
  have he := mul_le_mul_of_nonneg_right henergy (sq_nonneg ‖S‖)
  have hcancel : D*(D*U^2) ≤ D*‖S‖^2 := by nlinarith
  exact (mul_le_mul_left hD).mp hcancel

/-- Assembly from orthogonal packets, with all analytic inputs visible. -/
theorem weighted_packet_sieve {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ι) (P : ι → E) (S : E)
    (g cost : ι → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hc : ∀ i ∈ s, 0 < cost i)
    (hD : 0 < ∑ i ∈ s, g i/cost i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner (𝕜 := ℂ) (P i) (P j) = 0)
    (henergy : ∀ i ∈ s, ‖P i‖^2 ≤ g i*cost i)
    (hpair : ∀ i ∈ s, g i*U ≤ (inner (𝕜 := ℂ) (P i) S).re) :
    (∑ i ∈ s, g i/cost i)*U^2 ≤ ‖S‖^2 := by
  exact sieve_duality_cancellation S (∑ i ∈ s, ((cost i)⁻¹ : ℂ) • P i) hD hU
    (reciprocal_packet_energy_bound s P g cost hc horth henergy)
    (reciprocal_packet_pairing_bound s P S g cost U hc hpair)

/-- The manuscript's weighted large-sieve conclusion for arbitrary complex
coefficients, conditional on the indicated actual torus packets. -/
theorem torus_large_sieve_of_packets {ι : Type*} (t : Finset ι)
    (s : Finset ℤ) (u : ℤ → ℂ)
    (P : ι → Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (g cost : ι → ℝ)
    (hc : ∀ i ∈ t, 0 < cost i)
    (hD : 0 < ∑ i ∈ t, g i/cost i)
    (horth : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → inner (𝕜 := ℂ) (P i) (P j) = 0)
    (henergy : ∀ i ∈ t, ‖P i‖^2 ≤ g i*cost i)
    (hpair : ∀ i ∈ t, g i*(∑ n ∈ s, ‖u n‖) ≤
      (inner (𝕜 := ℂ) (P i) (sieveFourierVector s (fun n => (‖u n‖ : ℂ)))).re) :
    ‖∑ n ∈ s, u n‖^2 ≤ (∑ n ∈ s, ‖u n‖^2)/(∑ i ∈ t, g i/cost i) := by
  have hU : 0 ≤ ∑ n ∈ s, ‖u n‖ := Finset.sum_nonneg (fun n _ => norm_nonneg _)
  have h := weighted_packet_sieve t P (sieveFourierVector s (fun n => (‖u n‖ : ℂ)))
    g cost hU hc hD horth henergy hpair
  rw [(sieveFourier_absolute_reduction s u).2,sieveFourierVector_norm_sq] at h
  have hn := (sq_le_sq₀ (norm_nonneg (∑ n ∈ s, u n)) hU).mpr
    (sieveFourier_absolute_reduction s u).1
  apply (le_div_iff₀ hD).mpr
  nlinarith [mul_le_mul_of_nonneg_left hn hD.le]

/-- The finite-set counting specialization, including the empty set. -/
theorem torus_sifted_card_of_packets {ι : Type*} (t : Finset ι) (s : Finset ℤ)
    (P : ι → Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (g cost : ι → ℝ)
    (hc : ∀ i ∈ t, 0 < cost i)
    (hD : 0 < ∑ i ∈ t, g i/cost i)
    (horth : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → inner (𝕜 := ℂ) (P i) (P j) = 0)
    (henergy : ∀ i ∈ t, ‖P i‖^2 ≤ g i*cost i)
    (hpair : ∀ i ∈ t, g i*(s.card : ℝ) ≤
      (inner (𝕜 := ℂ) (P i) (sieveFourierVector s (fun _ => 1))).re) :
    (s.card : ℝ) ≤ 1/(∑ i ∈ t, g i/cost i) := by
  have h := torus_large_sieve_of_packets t s (fun _ => 1) P g cost hc hD horth henergy
    (by simpa using hpair)
  simp only [norm_one,Finset.sum_const,one_pow,nsmul_eq_mul,mul_one,
    Complex.norm_natCast] at h
  by_cases hs : s.card = 0
  · rw [hs,Nat.cast_zero]
    exact (one_div_pos.mpr hD).le
  · have hspos : 0 < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
    have hh := (le_div_iff₀ hD).mp h
    apply (le_div_iff₀ hD).mpr
    have hc' : (s.card : ℝ)*((s.card : ℝ)*(∑ i ∈ t, g i/cost i)) ≤ (s.card : ℝ)*1 := by
      nlinarith
    exact (mul_le_mul_left hspos).mp hc'

end TwinBrunSieve
