import Goldbach.V61MidpointRung3Short

/-! A longer range from the original Rung 3 sieve, using a cap proved at the
new upper endpoint and an elementary estimate for the extra prime squares. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section

namespace Goldbach.MidpointSift
open ArithmeticSupports SelbergCounting SourcePower

namespace Rung3Extended
open FixedPoint ProductCRT LogGridDP LogDP
open SourcePower.Rung3 SourcePower.Rung3.Budget
open Rung3Short

private theorem commonBudget (N c L : ℕ) (hN : 0 < N) (hmax : N ≤ 234000000)
    (hL : 1317615 ≤ L) (W : ℕ → ℝ) :
    (∑ q ∈ commonPrimeWindow N c primes.toFinset, cappedPrimePowerBound N primes.toFinset L q 1 (W q)) /
      ((L : ℝ) * goldbachDensity N primes.toFinset) ≤ (194/1000 : ℝ) := by
  let Q := commonPrimeWindow N c primes.toFinset
  have hp (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ 19 ≤ q := by
    have hsub := commonPrimeWindow_subset N c primes.toFinset hq
    exact ⟨(mem_deletionPrimeWindow.mp hsub).2.1, deletion_prime_ge_nineteen hsub⟩
  have hc : Q.card ≤ 5 := prime_divisor_card_le_five Q hN (by omega) hp
    (fun q hq => (mem_commonPrimeWindow.mp hq).2.1)
  have hc' : (Q.card : ℝ) ≤ 5 := by exact_mod_cast hc
  have hr := five_prime_reciprocal_bound Q hp hc
  rw [Finset.sum_div]
  have h := Finset.sum_le_sum (s := Q) (fun q hq =>
    Rung3Short.linear_cost N L q 1 hL (hp q hq).1.pos (W q))
  simp only [pow_one,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h
  exact h.trans (by linarith only [hr, hc'])

private theorem squareBudget (N L : ℕ) (hmax : N ≤ 234000000)
    (hL : 1317615 ≤ L) (W : ℕ → ℝ) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬ q ∣ N),
      2 * cappedPrimePowerBound N primes.toFinset L q 2 (W q)) /
      ((L : ℝ) * goldbachDensity N primes.toFinset) ≤ (138/1000 : ℝ) := by
  classical
  let Q := (squarePrimeWindow N primes.toFinset).filter (fun q => ¬ q ∣ N)
  let low := Q.filter (· < 10100)
  let high := Q.filter (fun q => ¬ q < 10100)
  let term (q : ℕ) := 2 * cappedPrimePowerBound N primes.toFinset L q 2 (W q) /
    ((L : ℝ) * goldbachDensity N primes.toFinset)
  have hp (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ 19 ≤ q := by
    have hsub := squarePrimeWindow_subset N primes.toFinset (Finset.mem_filter.mp hq).1
    exact ⟨(mem_deletionPrimeWindow.mp hsub).2.1, deletion_prime_ge_nineteen hsub⟩
  have hlo : low ⊆ squareSet := by
    intro q hq
    have hm := Finset.mem_filter.mp hq
    exact mem_squareSet.mpr ⟨(hp q hm.1).2, hm.2, (hp q hm.1).1⟩
  have hlow : (∑ q ∈ low, term q) ≤ (106/1000 : ℝ) := by
    have h := Finset.sum_le_sum (s := low) (f := term) (g := fun q => 2 * mixedSquareCost q) (by
      intro q hq
      have hc := Rung3Short.combined_cost N L q 2 hL (mem_squareSet.mp (hlo hq)).2.2.pos (W q)
      unfold term
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hc (by norm_num))
    rw [← Finset.mul_sum] at h
    have hs := (Finset.sum_le_sum_of_subset_of_nonneg hlo
      (fun q _ _ => show (0 : ℝ) ≤ mixedSquareCost q by unfold mixedSquareCost; positivity)).trans mixed_square_sum
    exact h.trans (by linarith only [hs])
  have htail : high ⊆ Finset.Ico 10100 15300 := by
    intro q hq
    have hmem := Finset.mem_filter.mp hq
    have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem.1).1).2
    have hq' : q < 15300 := by
      by_contra hn
      have hqge : 15300 ≤ q := Nat.le_of_not_gt hn
      have hm := Nat.pow_le_pow_left hqge 2
      norm_num at hm
      omega
    exact Finset.mem_Ico.mpr ⟨by omega, hq'⟩
  have hcard : (high.card : ℝ) ≤ 5200 := by
    exact_mod_cast (Finset.card_le_card htail).trans (by norm_num)
  have hhigh : (∑ q ∈ high, term q) ≤ (312/10000 : ℝ) := by
    have hs := Finset.sum_le_sum (s := high) (f := term) (g := fun _ => (6/1000000 : ℝ)) (by
      intro q hq
      have hqlo := (Finset.mem_Ico.mp (htail hq)).1
      have hb := Rung3Short.bare_cost N L q 2 hL (by omega) (W q)
      have hqreal : (10100 : ℝ) ≤ q := by exact_mod_cast hqlo
      have hpow : (10100 : ℝ) ^ 2 ≤ ((q ^ 2 : ℕ) : ℝ) := by
        push_cast
        exact pow_le_pow_left₀ (by norm_num) hqreal 2
      have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10100 ^ 2) hpow
      unfold term
      rw [mul_div_assoc]
      linarith only [hb, hinv])
    simp only [Finset.sum_const, nsmul_eq_mul] at hs
    linarith only [hs, hcard]
  rw [Finset.sum_div]
  change (∑ q ∈ Q, term q) ≤ _
  have hs := Finset.sum_filter_add_sum_filter_not Q (· < 10100) term
  change (∑ q ∈ low, term q) + (∑ q ∈ high, term q) = (∑ q ∈ Q, term q) at hs
  linarith only [hs, hlow, hhigh]

theorem localized_product_budget_normalized (N c L : ℕ) (hN : 0 < N) (hmax : N ≤ 234000000)
    (hL : 1317615 ≤ L) (Ws Wc : ℕ → ℝ) :
    localizedProductBudget N c primes.toFinset L Ws Wc/((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (332/1000 : ℝ) := by
  rw [localizedProductBudget,add_div]
  have hs := squareBudget N L hmax hL Ws
  have hc := commonBudget N c L hN hmax hL Wc
  linarith

theorem phase_product_budget_normalized (N c r L : ℕ) (hN : 0 < N) (hmax : N ≤ 234000000)
    (hL : 1317615 ≤ L) (Ws Wc : ℕ → ℝ) :
    phaseProductBudget N c 6 r primes.toFinset L Ws Wc/((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (332/1000 : ℝ) :=
  (div_le_div_of_nonneg_right (phaseProductBudget_le_previous N c 6 r L primes.toFinset Ws Wc)
    (core_denominator_pos N L (by omega)).le).trans
      (localized_product_budget_normalized N c L hN hmax hL Ws Wc)

theorem actual_product_penalty_normalized (N c r L : ℕ) (hN : 0 < N) (hupper : N ≤ 234000000)
    (hc : c=1 ∨ c=2) (hL : 1317615 ≤ L)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r)) :
    (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad N c 6 r),
      productSquarePenalty (deletionPrimeWindow N primes.toFinset) (6*t+r) (N-c*(6*t+r)))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (332/1000 : ℝ) := by
  have hP : ∀ p ∈ primes.toFinset, p.Prime ∧ 5 ≤ p := by simpa using primes_valid
  have hQ : ∀ p ∈ deletionPrimeWindow N primes.toFinset, p.Prime ∧ 5 ≤ p :=
    fun p hp => ⟨(mem_deletionPrimeWindow.mp hp).2.1,(mem_deletionPrimeWindow.mp hp).2.2.1⟩
  have hcp {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : c.Coprime p := by
    rcases hc with rfl | rfl
    · exact Nat.coprime_one_left p
    · exact two_coprime_prime_of_ge_five hp h5
  have h := phase_product_penalty_sum_bound N c 6 r L (by rcases hc with rfl | rfl <;> omega)
    hP (fun _ => 1) (fun _ => 1) (by simp) (by simp)
    (fun p hp => hcp (hQ p hp).1 (hQ p hp).2)
    (fun p hp => six_coprime_prime (hQ p hp).1 (hQ p hp).2)
    (fun p hp => hcp (hP p hp).1 (hP p hp).2) wheel_coprime_six hw ha hb
  exact (div_le_div_of_nonneg_right h (core_denominator_pos N L (by omega)).le).trans
    (phase_product_budget_normalized N c r L hN hupper hL (fun _ => 1) (fun _ => 1))

theorem score_at_37_over_20 (M c r L : ℕ) (hc : c=1 ∨ c=2) (hL : 1317615 ≤ L)
    {A K : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 8400) (hK : (37/20 : ℝ) ≤ K)
    (hw : ∀ t < L, c*(6*t+r) ≤ M)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < M-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(M-c*(6*t+r))).Coprime 6) :
    (385/1000 : ℝ) ≤ richertScore M c r L A K/((L : ℝ)*goldbachDensity M primes.toFinset) := by
  have hd := core_denominator_pos M L (by omega)
  have hcp : ∀ p ∈ primes.toFinset, c.Coprime p := by
    rcases hc with rfl | rfl
    · exact fun p _ => Nat.coprime_one_left p
    · exact wheel_coprime_two
  have hcount := (le_div_iff₀ hd).mp
    (normalized_core_survivor_lower M c 6 r L hL hcp wheel_coprime_six hw)
  have hp := numerical_two_component_penalty M c r L hc hL hA hupper hw ha hb hcop
  have hn : (0 : ℝ) ≤ ∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad M c 6 r),
      (richert A (6*t+r)+richert A (M-c*(6*t+r))) :=
    Finset.sum_nonneg (fun t _ => add_nonneg (richert_nonneg _ _) (richert_nonneg _ _))
  have hk := div_le_div_of_nonneg_left hn (by norm_num : (0 : ℝ) < 37/20) hK
  apply (le_div_iff₀ hd).mpr
  rw [richertScore_eq]
  nlinarith

theorem deleted_score_lower (N c r L : ℕ) (hN : 0 < N) (hupper : N ≤ 234000000)
    (hc : c=1 ∨ c=2) (hL : 1317615 ≤ L)
    {A K : ℝ} (hA : 0 < A) (hAlim : A ≤ Real.log 8400) (hK : (37/20 : ℝ) ≤ K)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    (1/20 : ℝ) ≤ deletedRichertScore N c r L A K/
      ((L : ℝ)*goldbachDensity N primes.toFinset) := by
  rw [deletedRichertScore,sub_div]
  have hs := score_at_37_over_20 N c r L hc hL hA hAlim hK hw ha hb hcop
  have hp := actual_product_penalty_normalized N c r L hN hupper hc hL hw ha hb
  linarith

private theorem source_cap_bounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : a + b ≤ 234000000) :
    (37/20 : ℝ) ≤ 6 - (Real.log (a : ℝ) + Real.log (b : ℝ)) / sourceA ∧
    (37/20 : ℝ) ≤ 4 - Real.log (a : ℝ) / sourceA ∧
    (37/20 : ℝ) ≤ 4 - Real.log (b : ℝ) / sourceA := by
  have hA : Real.log 8300 ≤ sourceA := by
    unfold sourceA
    rw [fixed_endpoints.2.2]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hcap1' := Real.log_le_log (by positivity : 0 < (234000000 : ℝ) ^ 20)
    (by norm_num : (234000000 : ℝ) ^ 20 ≤ (8300 : ℝ) ^ 43)
  have hcap2' := Real.log_le_log (by positivity : 0 < (117000000 : ℝ) ^ 40)
    (by norm_num : (117000000 : ℝ) ^ 40 ≤ (8300 : ℝ) ^ 83)
  rw [Real.log_pow, Real.log_pow] at hcap1' hcap2'
  norm_num only [Nat.cast_ofNat] at hcap1' hcap2'
  have har : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hb
  have hsr : (a : ℝ) + b ≤ 234000000 := by exact_mod_cast hs
  have hl := Real.log_le_log har (show (a : ℝ) ≤ 234000000 by linarith)
  have hr := Real.log_le_log hbr (show (b : ℝ) ≤ 234000000 by linarith)
  have hp : (a : ℝ) * b ≤ (117000000 : ℝ) ^ 2 := by
    nlinarith only [sq_nonneg ((a : ℝ) - b),
      mul_nonneg (show (0 : ℝ) ≤ 234000000 - ((a : ℝ) + b) by linarith)
        (show (0 : ℝ) ≤ 234000000 + ((a : ℝ) + b) by positivity)]
  have hp' := Real.log_le_log (mul_pos har hbr) hp
  rw [Real.log_mul har.ne' hbr.ne', Real.log_pow] at hp'
  norm_num only [Nat.cast_ofNat] at hp'
  constructor
  · have hd : (Real.log (a : ℝ) + Real.log (b : ℝ)) / sourceA ≤ 83/20 :=
      (div_le_iff₀ sourceA_positive).mpr (by linarith only [hp', hcap2', hA])
    linarith only [hd]
  · constructor
    · have hd : Real.log (a : ℝ) / sourceA ≤ 43/20 :=
        (div_le_iff₀ sourceA_positive).mpr (by linarith only [hl, hcap1', hA])
      linarith only [hd]
    · have hd : Real.log (b : ℝ) / sourceA ≤ 43/20 :=
        (div_le_iff₀ sourceA_positive).mpr (by linarith only [hr, hcap1', hA])
      linarith only [hd]

theorem computed_centered_lower (N r L : ℕ) (hN : 0 < N) (hmax : N ≤ 234000000)
    (hL : 1317615 ≤ L)
    (hw : ∀ t < L, 1 * (6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-1*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-1*(6*t+r))).Coprime 6) :
    (1/20 : ℝ) * ((L : ℝ) * goldbachDensity N primes.toFinset) ≤
      (cleanJointCount N 1 6 r L primes.toFinset 5 3 3 : ℝ) := by
  have hs := deleted_score_lower N 1 r L hN hmax (Or.inl rfl) hL
    sourceA_positive sourceA_le_log8400 (show (37/20 : ℝ) ≤ 37/20 from le_rfl) hw ha hb hcop
  have hcaps (t : ℕ) (ht : t < L) := source_cap_bounds (ha t ht) (hb t ht)
    (show (6*t+r)+(N-1*(6*t+r)) ≤ 234000000 by have := hw t ht; omega)
  have hc := deleted_score_le_clean_count N 1 r L 5 3 3 (A := sourceA) (by decide)
    (by norm_num : (0 : ℝ) < 37/20) hw ha hb hcop
    (fun t ht => by simpa only [Nat.cast_ofNat, show (5 : ℝ) + 1 = 6 by norm_num] using (hcaps t ht).1)
    (fun t ht => by simpa only [Nat.cast_ofNat, show (3 : ℝ) + 1 = 4 by norm_num] using (hcaps t ht).2.1)
    (fun t ht => by simpa only [Nat.cast_ofNat, show (3 : ℝ) + 1 = 4 by norm_num] using (hcaps t ht).2.2)
  exact ((le_div_iff₀ (Rung3Short.core_denominator_pos N L hL)).mp hs).trans hc

end Rung3Extended

theorem centered_92_le_316227766 {n : ℕ}
    (hn : 38950080 ≤ n) (hu : n ≤ 316227766) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by
  by_cases h4 : 234000000 ≤ n
  · exact centered_92_234000000_to_316227766 h4 hu he
  · have hw : (15 + 6 * (1317615 : ℝ)) ≤ (n : ℝ) ^ (23 / 25 : ℝ) :=
      centered_width_of_nat_power hn (by norm_num1)
    have hw' : 15 ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by linarith only [hw]
    have hL : 1317615 ≤ centeredLength n (23 / 25) :=
      centered_length_of_width (L := 1317615) hw
    have hpos : (0 : ℝ) < centeredLength n (23 / 25) := by
      exact_mod_cast (show 0 < centeredLength n (23 / 25) by omega)
    exact centered_witness_of_rung (by omega) he (by norm_num) hw' hpos (rate := 1 / 20)
      (fun p hp => (Rung3.primes_valid p hp).2) (by norm_num)
      (Rung3Extended.computed_centered_lower n
        (midpointStart n ⌊(n : ℝ) ^ (23 / 25 : ℝ) / 2⌋₊) (centeredLength n (23 / 25))
        (by omega) (by omega) hL)

end Goldbach.MidpointSift
