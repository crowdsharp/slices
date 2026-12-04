import Goldbach.PrimeSquareProduct

/-! Cap each sieve estimate by the unsieved single-congruence estimate.
This retains all earlier bounds and avoids a large sieve remainder for sparse events. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports

def cappedPrimePowerBound (N : ℕ) (P : Finset ℕ) (L q k : ℕ) (W : ℝ) : ℝ :=
  min (primePowerDeletionBound N P L q k W) ((L : ℝ)/(q^k : ℕ)+1)

theorem survivorCount_antitone_support (T : Finset ℕ) {P Q : Finset ℕ} (hPQ : P ⊆ Q)
    (C : ℕ → Prop) (B : ℕ → ℕ → Prop) :
    survivorCount T Q C B ≤ survivorCount T P C B := by
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ht,hC,hQ⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨ht,hC,fun p hp => hQ p (hPQ hp)⟩

theorem primePowerDeletionBound_nonneg (N L q k : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    0 ≤ primePowerDeletionBound N P L q k W := by
  have hJ := goldbach_divisorJ_pos N (fun p hp => (hP p hp).1) hW
  have hD := goldbachDensity_pos N (fun p hp => (hP p hp).2)
  unfold primePowerDeletionBound
  apply le_min <;> positivity

theorem cappedPrimePowerBound_nonneg (N L q k : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    0 ≤ cappedPrimePowerBound N P L q k W := by
  exact le_min (primePowerDeletionBound_nonneg N L q k hP hW) (by positivity)

theorem left_prime_power_bare_bound (N c d r L : ℕ) (P : Finset ℕ)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun t => q^k ∣ d*t+r) (productBad N c d r) : ℝ) ≤
      (L : ℝ)/(q^k : ℕ)+1 := by
  have hm : (survivorCount (Finset.range L) P (fun t => q^k ∣ d*t+r) (productBad N c d r) : ℝ) ≤
      (survivorCount (Finset.range L) ∅ (fun t => q^k ∣ d*t+r) (productBad N c d r) : ℝ) := by
    exact_mod_cast survivorCount_antitone_support (Finset.range L) (Finset.empty_subset P)
      (fun t => q^k ∣ d*t+r) (productBad N c d r)
  have he := (abs_le.mp (left_prime_power_linear_discrepancy N c d r L (P:=∅)
    (by simp) hq hk (by simp) hcq hdq (by simp) (by simp) hwindow)).2
  simp only [goldbachDensity, Finset.prod_empty, mul_one] at he
  linarith

theorem right_prime_power_bare_bound (N c d r L : ℕ) (P : Finset ℕ)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun t => q^k ∣ N-c*(d*t+r)) (productBad N c d r) : ℝ) ≤
      (L : ℝ)/(q^k : ℕ)+1 := by
  have hm : (survivorCount (Finset.range L) P (fun t => q^k ∣ N-c*(d*t+r)) (productBad N c d r) : ℝ) ≤
      (survivorCount (Finset.range L) ∅ (fun t => q^k ∣ N-c*(d*t+r)) (productBad N c d r) : ℝ) := by
    exact_mod_cast survivorCount_antitone_support (Finset.range L) (Finset.empty_subset P)
      (fun t => q^k ∣ N-c*(d*t+r)) (productBad N c d r)
  have he := (abs_le.mp (right_prime_power_linear_discrepancy N c d r L (P:=∅)
    (by simp) hq hk (by simp) hcq hdq (by simp) (by simp) hwindow)).2
  simp only [goldbachDensity, Finset.prod_empty, mul_one] at he
  linarith

theorem left_prime_power_capped_bound (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hcP : ∀ p ∈ P, c.Coprime p) (hdP : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun t => q^k ∣ d*t+r) (productBad N c d r) : ℝ) ≤
      cappedPrimePowerBound N P L q k W :=
  le_min (left_prime_power_min_bound N c d r L hP hW hq hk hqP hcq hdq hcP hdP hwindow)
    (left_prime_power_bare_bound N c d r L P hq hk hcq hdq hwindow)

theorem right_prime_power_capped_bound (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hcP : ∀ p ∈ P, c.Coprime p) (hdP : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun t => q^k ∣ N-c*(d*t+r)) (productBad N c d r) : ℝ) ≤
      cappedPrimePowerBound N P L q k W :=
  le_min (right_prime_power_min_bound N c d r L hP hW hq hk hqP hcq hdq hcP hdP hwindow)
    (right_prime_power_bare_bound N c d r L P hq hk hcq hdq hwindow)

theorem pair_prime_power_capped_bound (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hcP : ∀ p ∈ P, c.Coprime p) (hdP : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun t => q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r))
      (productBad N c d r) : ℝ) ≤
      (if q^k ∣ N then (1 : ℝ) else 2)*cappedPrimePowerBound N P L q k W := by
  have hm : (survivorCount (Finset.range L) P (fun t => q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r))
      (productBad N c d r) : ℝ) ≤
      (survivorCount (Finset.range L) ∅ (fun t => q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r))
      (productBad N c d r) : ℝ) := by
    exact_mod_cast survivorCount_antitone_support (Finset.range L) (Finset.empty_subset P)
      (fun t => q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r)) (productBad N c d r)
  have he := (abs_le.mp (pair_prime_power_linear_discrepancy N c d r L (P:=∅)
    (by simp) hq hk (by simp) hcq hdq (by simp) (by simp) hwindow)).2
  simp only [goldbachDensity, Finset.prod_empty, mul_one] at he
  have hnon : 0 ≤ (if q^k ∣ N then (1 : ℝ) else 2) := by split_ifs <;> norm_num
  rw [cappedPrimePowerBound,mul_min_of_nonneg _ _ hnon]
  apply le_min
  · exact pair_prime_power_min_bound N c d r L hP hW hq hk hqP hcq hdq hcP hdP hwindow
  · nlinarith

end SelbergCounting
end Goldbach
