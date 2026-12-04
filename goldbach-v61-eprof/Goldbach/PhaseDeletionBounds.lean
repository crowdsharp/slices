import Goldbach.ExactAffinePhases

/-! Exact unsieved phase counts cap every retained deletion estimate. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ProductCRT

def pairPhaseHits (N c d r L q k : ℕ) : ℕ :=
  if q^k ∣ N then affinePhaseHits d r 0 (q^k) L
  else affinePhaseHits d r 0 (q^k) L + affinePhaseHits (c*d) (c*r) N (q^k) L

theorem pair_filter_card_eq_phase_hits (N c d r L q k : ℕ)
    (hq : 0 < q) (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hw : ∀ t < L, c*(d*t+r) ≤ N) :
    ((Finset.range L).filter (fun t => q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r))).card =
      pairPhaseHits N c d r L q k := by
  have hl := left_filter_card_eq_phase_hits d r L (pow_pos hq k) (hdq.pow_right k)
  have hr := right_filter_card_eq_phase_hits N c d r L (pow_pos hq k)
    ((Nat.coprime_mul_iff_left.mpr ⟨hcq,hdq⟩).pow_right k) hw
  by_cases hN : q^k ∣ N
  · have h := pairPrimePowerCount_eq_left_of_dvd ∅ N c d r L q k hcq hN hw
    simpa [pairPrimePowerCount,scaledLeftPrimePowerCount,pairPhaseHits,hN,hl] using h
  · have h := pairPrimePowerCount_eq_sum_of_not_dvd ∅ N c d r L q k hN hw
    simpa [pairPrimePowerCount,scaledLeftPrimePowerCount,scaledRightPrimePowerCount,
      pairPhaseHits,hN,hl,hr] using h

theorem survivorCount_le_filter_card (T P : Finset ℕ) (C : ℕ → Prop) (B : ℕ → ℕ → Prop) [DecidablePred C] :
    survivorCount T P C B ≤ (T.filter C).card := by
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1,ht.2.1⟩

def phaseLeftCost (N d r : ℕ) (P : Finset ℕ) (L q k : ℕ) (W : ℝ) : ℝ :=
  min (cappedPrimePowerBound N P L q k W) (affinePhaseHits d r 0 (q^k) L : ℝ)

def phasePairCost (N c d r : ℕ) (P : Finset ℕ) (L q k : ℕ) (W : ℝ) : ℝ :=
  min ((if q^k ∣ N then (1 : ℝ) else 2)*cappedPrimePowerBound N P L q k W)
    (pairPhaseHits N c d r L q k : ℝ)

theorem left_prime_power_phase_bound (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hcP : ∀ p ∈ P, c.Coprime p) (hdP : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun t => q^k ∣ d*t+r) (productBad N c d r) : ℝ) ≤
      phaseLeftCost N d r P L q k W := by
  apply le_min
  · exact left_prime_power_capped_bound N c d r L hP hW hq hk hqP hcq hdq hcP hdP hwindow
  · have h := survivorCount_le_filter_card (Finset.range L) P
      (fun t => q^k ∣ d*t+r) (productBad N c d r)
    rw [left_filter_card_eq_phase_hits d r L (pow_pos hq.pos k) (hdq.pow_right k)] at h
    exact_mod_cast h

theorem pair_prime_power_phase_bound (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hcP : ∀ p ∈ P, c.Coprime p) (hdP : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun t => q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r))
      (productBad N c d r) : ℝ) ≤ phasePairCost N c d r P L q k W := by
  apply le_min
  · exact pair_prime_power_capped_bound N c d r L hP hW hq hk hqP hcq hdq hcP hdP hwindow
  · have h := survivorCount_le_filter_card (Finset.range L) P
      (fun t => q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r)) (productBad N c d r)
    rw [pair_filter_card_eq_phase_hits N c d r L q k hq.pos hcq hdq hwindow] at h
    exact_mod_cast h

theorem phaseLeftCost_le_previous (N d r : ℕ) (P : Finset ℕ) (L q k : ℕ) (W : ℝ) :
    phaseLeftCost N d r P L q k W ≤ cappedPrimePowerBound N P L q k W := min_le_left _ _

theorem phasePairCost_le_previous (N c d r : ℕ) (P : Finset ℕ) (L q k : ℕ) (W : ℝ) :
    phasePairCost N c d r P L q k W ≤
      (if q^k ∣ N then (1 : ℝ) else 2)*cappedPrimePowerBound N P L q k W := min_le_left _ _

end SelbergCounting
end Goldbach
