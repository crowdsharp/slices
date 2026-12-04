import Goldbach.V61MidpointRungs45

/-! Estimates for the centered window when it is shorter than the original
mod-six progression. The fixed prime tables and sieve weights are unchanged. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section

namespace Goldbach.MidpointSift
open ArithmeticSupports SelbergCounting SourcePower

namespace Rung3Short
open FixedPoint ProductCRT LogGridDP LogDP
open SourcePower.Rung3 SourcePower.Rung3.Budget

theorem core_denominator_lower (M L : ℕ) (hL : 1317615≤L) :
    (1317615*(405/1547) : ℝ)≤(L : ℝ)*goldbachDensity M primes.toFinset :=
  mul_le_mul (by exact_mod_cast hL) (density_lower M) (by norm_num) (Nat.cast_nonneg L)

theorem core_denominator_pos (M L : ℕ) (hL : 1317615≤L) :
    0<(L : ℝ)*goldbachDensity M primes.toFinset :=
  lt_of_lt_of_le (by norm_num) (core_denominator_lower M L hL)

theorem relative_core_error (M L : ℕ) (hL : 1317615≤L) :
    14763/((L : ℝ)*goldbachDensity M primes.toFinset)≤(43/1000 : ℝ) := by
  have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ)≤14763)
    (by norm_num : (0 : ℝ)<1317615*(405/1547)) (core_denominator_lower M L hL)
  exact h.trans (by norm_num)

theorem normalized_core_survivor_lower (M c d r L : ℕ) (hL : 1317615≤L)
    (hc : ∀ p ∈ primes.toFinset, c.Coprime p)
    (hd : ∀ p ∈ primes.toFinset, d.Coprime p)
    (hw : ∀ t<L, c*(d*t+r)≤M) :
    (945/1000 : ℝ)≤
      (survivorCount (Finset.range L) primes.toFinset (fun _ => True) (productBad M c d r) : ℝ)/
        ((L : ℝ)*goldbachDensity M primes.toFinset) := by
  have hD := core_denominator_pos M L hL
  have h := div_le_div_of_nonneg_right (core_survivor_lower M c d r L hc hd hw) hD.le
  rw [sub_div,mul_div_cancel_left₀ _ hD.ne'] at h
  have he := relative_core_error M L hL
  linarith

theorem relative_linear_error (M L : ℕ) (hL : 1317615 ≤ L) :
    (∏ p ∈ primes.toFinset, (1+(nu M p : ℝ)))/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      (1858/2635229 : ℝ) := by
  have hd : (405/1547 : ℝ) ≤ goldbachDensity M primes.toFinset := by
    rw [← density_exact]
    exact sieveDensity_le_goldbachDensity M (fun p hp => (primes_valid p hp).2)
  have hden := mul_le_mul (by exact_mod_cast hL : (1317615 : ℝ) ≤ L) hd
    (by norm_num : (0 : ℝ) ≤ 405/1547) (Nat.cast_nonneg L)
  apply (div_le_div_of_nonneg_right (root_mass_le_two_forty_three M) (core_denominator_pos M L (by omega)).le).trans
  apply (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 243)
    (by norm_num : (0 : ℝ) < 1317615*(405/1547)) hden).trans
  norm_num


theorem linear_cost (M L q k : ℕ) (hL : 1317615 ≤ L) (hq : 0 < q) (W : ℝ) :
    cappedPrimePowerBound M primes.toFinset L q k W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      1/(q^k : ℕ)+(1858/2635229 : ℝ) := by
  have hp : ∀ p ∈ primes.toFinset, 5 ≤ p := by simpa using (fun p hp => (primes_valid p hp).2)
  exact (capped_linear_normalized M L q k hp (by omega) hq W).trans
    (add_le_add_left (relative_linear_error M L hL) _)

theorem bare_cost (M L q k : ℕ) (hL : 1317615 ≤ L) (hq : 0 < q) (W : ℝ) :
    cappedPrimePowerBound M primes.toFinset L q k W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      (1547/405 : ℝ)*(1/(q^k : ℕ)+2/2635229) := by
  have hp : ∀ p ∈ primes.toFinset, 5 ≤ p := by simpa using (fun p hp => (primes_valid p hp).2)
  have hd : (405/1547 : ℝ) ≤ goldbachDensity M primes.toFinset := by
    rw [← density_exact]
    exact sieveDensity_le_goldbachDensity M hp
  have hi : (1 : ℝ)/(L : ℝ) ≤ 2/2635229 :=
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1317615)
      (by exact_mod_cast hL)).trans (by norm_num)
  apply (capped_bare_normalized M L q k hp (by omega) hq W).trans
  apply (div_le_div_of_nonneg_right (add_le_add_left hi _) (goldbachDensity_pos M hp).le).trans
  have h := div_le_div_of_nonneg_left
    (by positivity : (0 : ℝ) ≤ 1/(q^k : ℕ)+2/2635229) (by norm_num : (0 : ℝ) < 405/1547) hd
  convert h using 1
  ring

theorem combined_cost (M L q k : ℕ) (hL : 1317615 ≤ L) (hq : 0 < q) (W : ℝ) :
    cappedPrimePowerBound M primes.toFinset L q k W / ((L : ℝ) * goldbachDensity M primes.toFinset) ≤
      2 * min (1/(q^k : ℕ)+(929/2635229 : ℝ)) ((1547/405 : ℝ)*(1/(q^k : ℕ)+1/2635229)) := by
  have hl := linear_cost M L q k hL hq W
  have hb := bare_cost M L q k hL hq W
  have hq' : (0 : ℝ) ≤ 1 / ((q ^ k : ℕ) : ℝ) := by positivity
  rcases le_total (1/(q^k : ℕ)+(929/2635229 : ℝ)) ((1547/405 : ℝ)*(1/(q^k : ℕ)+1/2635229)) with he | he
  · rw [min_eq_left he]
    linarith only [hl, hq']
  · rw [min_eq_right he]
    linarith only [hb, hq']

theorem richert_budget_normalized (M L : ℕ) (hL : 1317615 ≤ L) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 0 < q) (A : ℝ) (W : ℕ → ℝ) :
    cappedRichertBudget M primes.toFinset Q L A W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      (∑ q ∈ Q, richertWeight A q/(q : ℝ))+
        (1858/2635229 : ℝ)*(∑ q ∈ Q, richertWeight A q) := by
  rw [cappedRichertBudget,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  have h := mul_le_mul_of_nonneg_left
    (linear_cost M L q 1 hL (hQ q hq) (W q)) (richertWeight_nonneg A q)
  simp only [pow_one] at h
  convert h using 1 <;> ring

theorem numerical_Richert_budget (M L : ℕ) (hL : 1317615 ≤ L) {A : ℝ}
    (hA : 0 < A) (hupper : A ≤ Real.log 8400) (W : ℕ → ℝ) :
    cappedRichertBudget M primes.toFinset deletionSet L A W/
      ((L : ℝ)*goldbachDensity M primes.toFinset) ≤ (515/1000 : ℝ) := by
  have h := richert_budget_normalized M L hL deletionSet
    (fun p hp => (deletionSet_valid p hp).1.pos) A W
  have hm := richert_reciprocal_sum hA hupper
  have hw := richert_weight_sum hA hupper
  linarith

theorem numerical_Richert_budget_raw (M L : ℕ) (hL : 1317615 ≤ L) {A : ℝ}
    (hA : 0 < A) (hupper : A ≤ Real.log 8400) (W : ℕ → ℝ) :
    cappedRichertBudget M primes.toFinset deletionSet L A W ≤
      (515/1000 : ℝ)*((L : ℝ)*goldbachDensity M primes.toFinset) :=
  (div_le_iff₀ (core_denominator_pos M L (by omega))).mp (numerical_Richert_budget M L hL hA hupper W)

theorem numerical_two_component_penalty (M c r L : ℕ) (hc : c=1 ∨ c=2) (hL : 1317615 ≤ L)
    {A : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 8400)
    (hw : ∀ t < L, c*(6*t+r) ≤ M)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < M-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(M-c*(6*t+r))).Coprime 6) :
    (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad M c 6 r),
      (richert A (6*t+r)+richert A (M-c*(6*t+r)))) ≤
      (103/100 : ℝ)*((L : ℝ)*goldbachDensity M primes.toFinset) := by
  classical
  have hcp {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : c.Coprime p := by
    rcases hc with rfl | rfl
    · exact Nat.coprime_one_left p
    · exact two_coprime_prime_of_ge_five hp h5
  have hP : ∀ p ∈ primes.toFinset, p.Prime ∧ 5 ≤ p := by simpa using primes_valid
  have h := goldbach_capped_richert_penalty_bound M c 6 r L hP
    (fun p hp => (deletionSet_valid p hp).1) deletionSet_disjoint (fun _ => 1) (by simp)
    (fun p hp => hcp (deletionSet_valid p hp).1 (deletionSet_valid p hp).2)
    (fun p hp => six_coprime_prime (deletionSet_valid p hp).1 (deletionSet_valid p hp).2)
    (fun p hp => hcp (hP p hp).1 (hP p hp).2) wheel_coprime_six hw hA
    (fun t ht => (ha t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)).ne')
    (fun t ht => (hb t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)).ne')
    (by
      intro t ht p hp hlog
      exact positive_weight_factor_covered
        (Nat.coprime_mul_iff_left.mp (hcop t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))).1
        hupper hp hlog)
    (by
      intro t ht p hp hlog
      exact positive_weight_factor_covered
        (Nat.coprime_mul_iff_left.mp (hcop t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))).2
        hupper hp hlog)
  have hbnd := numerical_Richert_budget_raw M L hL hA hupper (fun _ => 1)
  linarith

theorem common_budget_normalized (N c L : ℕ) (hN : 0 < N) (hupper : N ≤ 100000000)
    (hL : 1317615 ≤ L) (W : ℕ → ℝ) :
    (∑ q ∈ commonPrimeWindow N c primes.toFinset, cappedPrimePowerBound N primes.toFinset L q 1 (W q))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (194/1000 : ℝ) := by
  rw [Finset.sum_div]
  have h := Finset.sum_le_sum (s := commonPrimeWindow N c primes.toFinset) (fun q hq =>
    linear_cost N L q 1 hL
      (by have := deletion_prime_ge_nineteen (commonPrimeWindow_subset N c primes.toFinset hq); omega) (W q))
  simp only [pow_one,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h
  have hr := common_reciprocal_bound hN (by omega) c
  have hc : ((commonPrimeWindow N c primes.toFinset).card : ℝ) ≤ 5 := by
    exact_mod_cast common_card_le_five hN (by omega) c
  linarith


theorem square_budget_normalized (N L : ℕ) (hmax : N ≤ 100000000) (hL : 1317615 ≤ L) (W : ℕ → ℝ) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
      2*cappedPrimePowerBound N primes.toFinset L q 2 (W q))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (106/1000 : ℝ) := by
  classical
  let Q := (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N)
  have hsub : Q ⊆ squareSet := fun q hq => square_window_subset hmax (Finset.mem_filter.mp hq).1
  have hsum : (∑ q ∈ Q, 2*cappedPrimePowerBound N primes.toFinset L q 2 (W q))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ ∑ q ∈ Q, 2 * mixedSquareCost q := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro q hq
    have h := mul_le_mul_of_nonneg_left
      (combined_cost N L q 2 hL (mem_squareSet.mp (hsub hq)).2.2.pos (W q)) (by norm_num : (0 : ℝ) ≤ 2)
    rw [mul_div_assoc]
    exact h
  refine hsum.trans ?_
  rw [← Finset.mul_sum]
  have hsum' := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q _ _ => show (0 : ℝ) ≤ mixedSquareCost q by unfold mixedSquareCost; positivity)).trans mixed_square_sum
  linarith only [hsum']

theorem localized_product_budget_normalized (N c L : ℕ) (hN : 0 < N) (hmax : N ≤ 100000000)
    (hL : 1317615 ≤ L) (Ws Wc : ℕ → ℝ) :
    localizedProductBudget N c primes.toFinset L Ws Wc/((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (300/1000 : ℝ) := by
  rw [localizedProductBudget,add_div]
  have hs := square_budget_normalized N L hmax hL Ws
  have hc := common_budget_normalized N c L hN hmax (by omega) Wc
  linarith

theorem phase_product_budget_normalized (N c r L : ℕ) (hN : 0 < N) (hmax : N ≤ 100000000)
    (hL : 1317615 ≤ L) (Ws Wc : ℕ → ℝ) :
    phaseProductBudget N c 6 r primes.toFinset L Ws Wc/((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (300/1000 : ℝ) :=
  (div_le_div_of_nonneg_right (phaseProductBudget_le_previous N c 6 r L primes.toFinset Ws Wc)
    (core_denominator_pos N L (by omega)).le).trans
      (localized_product_budget_normalized N c L hN hmax hL Ws Wc)

theorem actual_product_penalty_normalized (N c r L : ℕ) (hN : 0 < N) (hupper : N ≤ 100000000)
    (hc : c=1 ∨ c=2) (hL : 1317615 ≤ L)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r)) :
    (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad N c 6 r),
      productSquarePenalty (deletionPrimeWindow N primes.toFinset) (6*t+r) (N-c*(6*t+r)))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (300/1000 : ℝ) := by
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

theorem score_nineteen_tenths (M c r L : ℕ) (hc : c=1 ∨ c=2) (hL : 1317615 ≤ L)
    {A K : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 8400) (hK : (19/10 : ℝ) ≤ K)
    (hw : ∀ t < L, c*(6*t+r) ≤ M)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < M-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(M-c*(6*t+r))).Coprime 6) :
    (2/5 : ℝ) ≤ richertScore M c r L A K/((L : ℝ)*goldbachDensity M primes.toFinset) := by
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
  have hk := div_le_div_of_nonneg_left hn (by norm_num : (0 : ℝ) < 19/10) hK
  apply (le_div_iff₀ hd).mpr
  rw [richertScore_eq]
  nlinarith

theorem deleted_score_lower (N c r L : ℕ) (hN : 0 < N) (hupper : N ≤ 100000000)
    (hc : c=1 ∨ c=2) (hL : 1317615 ≤ L)
    {A K : ℝ} (hA : 0 < A) (hAlim : A ≤ Real.log 8400) (hK : (19/10 : ℝ) ≤ K)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    (1/10 : ℝ) ≤ deletedRichertScore N c r L A K/
      ((L : ℝ)*goldbachDensity N primes.toFinset) := by
  rw [deletedRichertScore,sub_div]
  have hs := score_nineteen_tenths N c r L hc hL hA hAlim hK hw ha hb hcop
  have hp := actual_product_penalty_normalized N c r L hN hupper hc hL hw ha hb
  linarith

theorem computed_deleted_score_lower (N c r L : ℕ) (hN : 0<N) (hupper : (N : ℝ)≤sourceTop)
    (hc : c=1 ∨ c=2) (hL : 1317615≤L)
    (hw : ∀ t<L, c*(6*t+r)≤N)
    (ha : ∀ t<L, 0<6*t+r) (hb : ∀ t<L, 0<N-c*(6*t+r))
    (hcop : ∀ t<L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    (1/10 : ℝ)≤deletedRichertScore N c r L sourceA sourceK/
      ((L : ℝ)*goldbachDensity N primes.toFinset) := by
  have hmax : N≤100000000 := by
    have h : (N : ℝ)≤100000000 := hupper.trans (by norm_num [sourceTop])
    exact_mod_cast h
  exact deleted_score_lower N c r L hN hmax hc hL sourceA_positive sourceA_le_log8400
    jointCap_ge_nineteen_tenths hw ha hb hcop

theorem computed_joint_count_lower (N c r L : ℕ) (hN : 0<N) (hupper : (N : ℝ)≤sourceTop)
    (hc : c=1 ∨ c=2) (hL : 1317615≤L)
    (hw : ∀ t<L, c*(6*t+r)≤N)
    (ha : ∀ t<L, 0<6*t+r) (hb : ∀ t<L, 0<N-c*(6*t+r))
    (hcop : ∀ t<L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    (1/10 : ℝ)*((L : ℝ)*goldbachDensity N primes.toFinset)≤
      (cleanJointCount N c 6 r L primes.toFinset 5 3 3 : ℝ) := by
  have hs := computed_deleted_score_lower N c r L hN hupper hc hL hw ha hb hcop
  have hd := core_denominator_pos N L (by omega)
  exact ((le_div_iff₀ hd).mp hs).trans
    (computed_deleted_score_le_count N c r L (by rcases hc with rfl | rfl <;> omega)
      hupper hw ha hb hcop)

end Rung3Short

/-- The first reweighted rung covers the gap between the finite certificate
and the original 0.92 range. -/
theorem centered_92_38950080_to_100000000 {n : ℕ}
    (hn : 38950080 ≤ n) (hu : n ≤ 100000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by
  have hw : (15 + 6 * (1317615 : ℝ)) ≤ (n : ℝ) ^ (23 / 25 : ℝ) :=
    centered_width_of_nat_power hn (by norm_num1)
  have hw' : 15 ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by linarith only [hw]
  have hL : 1317615 ≤ centeredLength n (23 / 25) :=
    centered_length_of_width (L := 1317615) hw
  have hpos : (0 : ℝ) < centeredLength n (23 / 25) := by
    exact_mod_cast (show 0 < centeredLength n (23 / 25) by omega)
  have htop : (n : ℝ) ≤ Rung3.sourceTop :=
    (show (n : ℝ) ≤ 100000000 by exact_mod_cast hu).trans (by norm_num [Rung3.sourceTop])
  exact centered_witness_of_rung (by omega) he (by norm_num) hw' hpos (rate := 1 / 10)
    (fun p hp => (Rung3.primes_valid p hp).2) (by norm_num)
    (Rung3Short.computed_joint_count_lower n 1
      (midpointStart n ⌊(n : ℝ) ^ (23 / 25 : ℝ) / 2⌋₊) (centeredLength n (23 / 25))
      (by omega) htop (Or.inl rfl) hL)

end Goldbach.MidpointSift
