import Goldbach.V61MidpointNarrowFinite
import Goldbach.Rung8DeletedScore

/-! The eighth weighted sieve on three centered intervals with a common square
tail and reciprocal bound. Each interval has its own length and endpoint cap. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section

namespace Goldbach.MidpointSift
open ArithmeticSupports SelbergCounting SourcePower ProductCRT LogGridDP

namespace Rung8Extended
open SourcePower.Rung8 SourcePower.Rung8.Budget

private theorem seven_prime_reciprocals (N : ℕ) (hN : 0 < N) (hmax : N ≤ 2000000000000)
    (Q : Finset ℕ) (hp : ∀ q ∈ Q, q.Prime ∧ 37 ≤ q) (hdvd : ∀ q ∈ Q, q ∣ N) :
    Q.card ≤ 7 ∧ (∑ q ∈ Q, 1/(q : ℝ)) ≤ (149/1000 : ℝ) := by
  classical
  have hc : Q.card ≤ 7 := by
    by_contra h
    have he : 8 ≤ Q.card := by omega
    have hpow := Nat.pow_le_pow_right (by norm_num : 0 < (37 : ℕ)) he
    have hprod := Finset.pow_card_le_prod Q id 37 (fun q hq => (hp q hq).2)
    have hd := Nat.le_of_dvd hN (prime_divisor_product_dvd Q hN (fun q hq => (hp q hq).1) hdvd)
    have hh : 37^8 ≤ N := hpow.trans (hprod.trans hd)
    norm_num at hh
    omega
  refine ⟨hc, ?_⟩
  by_cases hf : Q.card ≤ 6
  · exact (six_prime_reciprocal_bound Q hp hf).trans (by norm_num)
  · have hn : ¬ Q ⊆ commonSmall := by
      intro h
      have hl := Finset.card_le_card h
      norm_num [commonSmall] at hl
      omega
    obtain ⟨q, hq, hq'⟩ := Finset.not_subset.mp hn
    have h61 := (prime_ge61_or_small (hp q hq).1 (hp q hq).2).resolve_left hq'
    have hcard : (Q.erase q).card ≤ 6 := by
      have he := Finset.card_erase_of_mem hq
      omega
    have he := six_prime_reciprocal_bound (Q.erase q) (fun p hp' => hp p (Finset.mem_of_mem_erase hp')) hcard
    have hi : (1 : ℝ)/(q : ℝ) ≤ 1/61 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h61)
    rw [← Finset.sum_erase_add _ _ hq]
    linarith only [he, hi]

private theorem common_budget (N L : ℕ) (hN : 0 < N) (hmax : N ≤ 2000000000000)
    (hL : 833333331 ≤ L) :
    (∑ q ∈ commonPrimeWindow N 1 primes.toFinset, cappedPrimePowerBound N primes.toFinset L q 1 1) /
      ((L : ℝ) * goldbachDensity N primes.toFinset) ≤ (150/1000 : ℝ) := by
  let Q := commonPrimeWindow N 1 primes.toFinset
  have hp (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ 37 ≤ q := by
    have hs := commonPrimeWindow_subset N 1 primes.toFinset hq
    exact ⟨(mem_deletionPrimeWindow.mp hs).2.1, deletion_prime_ge_thirty_seven hs⟩
  obtain ⟨hcard, hrecip⟩ := seven_prime_reciprocals N hN hmax Q hp
    (fun q hq => (mem_commonPrimeWindow.mp hq).2.1)
  have h := common_debit_of_reciprocals (R := 149/1000) (E := 105667/833333331)
    (fun q hq => by simpa only [pow_one] using linear_cost N L q 1 hL (hp q hq).1.pos 1)
    hrecip hcard (by norm_num)
  exact h.trans (by norm_num)

private theorem square_budget (N L : ℕ) (hmax : N ≤ 2000000000000) (hL : 833333331 ≤ L) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
        2 * cappedPrimePowerBound N primes.toFinset L q 2 1) /
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (45/1000 : ℝ) := by
  classical
  let Q := (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N)
  let term (q : ℕ) := 2 * cappedPrimePowerBound N primes.toFinset L q 2 1 /
    ((L : ℝ)*goldbachDensity N primes.toFinset)
  have hp (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ 37 ≤ q := by
    have hs := squarePrimeWindow_subset N primes.toFinset (Finset.mem_filter.mp hq).1
    exact ⟨(mem_deletionPrimeWindow.mp hs).2.1, deletion_prime_ge_thirty_seven hs⟩
  have hs : (∑ q ∈ Q, term q) ≤ (7/250 : ℝ) + ((1415000 - 178000 : ℕ) : ℝ) * (133/10000000000) := by
    apply sum_le_table_and_tail (table := squareSet) (cost := mixedSquareCost)
    · intro q hq hl
      refine ⟨mem_squareSet.mpr ⟨(hp q hq).2, hl, (hp q hq).1⟩, ?_⟩
      unfold term
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (combined_cost N L q 2 hL (hp q hq).1.pos 1) (by norm_num)
    · intro q _
      unfold mixedSquareCost
      positivity
    · exact mixed_square_sum
    · intro q hq hcut
      have hsq := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      refine ⟨?_, ?_⟩
      · by_contra hn
        have hl : 1415000 ≤ q := Nat.le_of_not_gt hn
        have h := Nat.pow_le_pow_left hl 2
        norm_num at h
        omega
      · exact square_cost_of_cut_length
          (fun p hp => (Rung8.primes_valid p hp).2) (by norm_num : (0 : ℝ)<32805/176111)
          (density_lower N) (by norm_num : 0 < 833333331) hL (by norm_num : 0 < 178000) hcut (by norm_num)
    · norm_num
  rw [Finset.sum_div]
  exact hs.trans (by norm_num)

private theorem richert_linear_cost (N L m q : ℕ) (hm : 833333331 ≤ m) (hL : m ≤ L) (hq : 0 < q) :
    cappedPrimePowerBound N primes.toFinset L q 1 1 / ((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      1/(q : ℝ)+(105667 : ℝ)/m := by
  have hm0 : 0 < m := by omega
  have hD : (m : ℝ)*(32805/176111) ≤ (L : ℝ)*goldbachDensity N primes.toFinset :=
    mul_le_mul (by exact_mod_cast hL) (density_lower N) (by norm_num) (Nat.cast_nonneg L)
  have hp : (0 : ℝ)<(m : ℝ)*(32805/176111) := by positivity
  have hd := core_denominator_pos N L (hm.trans hL)
  have hc := (div_le_div_of_nonneg_right (root_mass_le_one_nine_six_eight_three N) hd.le).trans
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 19683) hp hD)
  have he : (19683 : ℝ)/((m : ℝ)*(32805/176111)) ≤ 105667/(m : ℝ) := by
    have hm' : (0 : ℝ)<m := by exact_mod_cast hm0
    apply (div_le_div_iff₀ hp hm').2
    nlinarith only [hm']
  have hh := capped_linear_normalized N L q 1 (fun p hp => (primes_valid p hp).2) (by omega) hq 1
  simpa only [pow_one] using hh.trans (add_le_add_left (hc.trans he) _)

private theorem revised_richert_penalty (N r L m : ℕ) (hm : 833333331 ≤ m) (hL : m ≤ L)
    (hw : ∀ t<L, 1*(6*t+r)≤N)
    (ha : ∀ t<L, 0<6*t+r) (hb : ∀ t<L, 0<N-1*(6*t+r))
    (hcop : ∀ t<L, ((6*t+r)*(N-1*(6*t+r))).Coprime 6)
    {R : ℝ}
    (hR : 2*(489586302219902/1000000000000000 +
      (105667 : ℝ)/m * (1518417475707393102/1000000000000000)) ≤ R) :
    (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad N 1 6 r),
      (richert sourceA (6*t+r)+richert sourceA (N-1*(6*t+r)))) ≤
      R*((L : ℝ)*goldbachDensity N primes.toFinset) := by
  classical
  let D := (L : ℝ)*goldbachDensity N primes.toFinset
  let E := (105667 : ℝ)/m
  have hE : (0 : ℝ) ≤ E := by dsimp [E]; positivity
  have hd := core_denominator_pos N L (hm.trans hL)
  have hbudget : cappedRichertBudget N primes.toFinset deletionSet L sourceA (fun _ => 1)/D ≤
      (489586302219902/1000000000000000 : ℝ) + E*(1518417475707393102/1000000000000000) := by
    rw [cappedRichertBudget, Finset.sum_div]
    have hs := Finset.sum_le_sum (s := deletionSet)
      (f := fun q => richertWeight sourceA q*cappedPrimePowerBound N primes.toFinset L q 1 1/D)
      (g := fun q => richertWeight sourceA q/(q : ℝ)+E*richertWeight sourceA q) (by
        intro q hq
        dsimp only
        rw [mul_div_assoc]
        have he := richert_linear_cost N L m q hm hL (deletionSet_valid q hq).1.pos
        calc
          _ ≤ richertWeight sourceA q * (1/(q : ℝ)+E) :=
            mul_le_mul_of_nonneg_left he (richertWeight_nonneg sourceA q)
          _ = _ := by ring)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    exact hs.trans (add_le_add (richert_reciprocal_sum sourceA_positive sourceA_le_log140000)
      (mul_le_mul_of_nonneg_left (richert_weight_sum sourceA_positive sourceA_le_log140000) hE))
  have h := goldbach_capped_richert_penalty_bound N 1 6 r L primes_valid
    (fun p hp => (deletionSet_valid p hp).1) deletionSet_disjoint (fun _ => 1) (by simp)
    (fun p _ => Nat.coprime_one_left p)
    (fun p hp => six_coprime_prime (deletionSet_valid p hp).1 (deletionSet_valid p hp).2)
    (fun p _ => Nat.coprime_one_left p) wheel_coprime_six hw sourceA_positive
    (fun t ht => (ha t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)).ne')
    (fun t ht => (hb t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)).ne')
    (by
      intro t ht p hp hlog
      exact positive_weight_factor_covered
        (Nat.coprime_mul_iff_left.mp (hcop t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))).1
        sourceA_le_log140000 hp hlog)
    (by
      intro t ht p hp hlog
      exact positive_weight_factor_covered
        (Nat.coprime_mul_iff_left.mp (hcop t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))).2
        sourceA_le_log140000 hp hlog)
  have hbnd := (div_le_iff₀ hd).mp hbudget
  refine h.trans ((mul_le_mul_of_nonneg_left hbnd (by norm_num : (0 : ℝ)≤2)).trans ?_)
  change 2 * ((489586302219902/1000000000000000 +
    (105667 : ℝ)/m * (1518417475707393102/1000000000000000))*D) ≤ R*D
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hR hd.le

private theorem endpoint_logs {T K : ℝ} {p q p' q' : ℕ} (hT : 0<T)
    (hp : 0<p) (hp' : 0<p') (h1 : T^p ≤ (139600 : ℝ)^q)
    (h2 : (T/2)^p' ≤ (139600 : ℝ)^q')
    (hc : (q : ℝ)/p ≤ 4-K) (ht : 2*((q' : ℝ)/p') ≤ 6-K) :
    Real.log T ≤ (4-K)*sourceA ∧ 2*Real.log (T/2) ≤ (6-K)*sourceA := by
  have hA : Real.log 139600 ≤ sourceA := by
    unfold sourceA
    rw [fixed_endpoints.2.2]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h1' := log_le_mul_of_nat_powers hT hp h1 (by norm_num)
  have h2' := log_le_mul_of_nat_powers (by positivity : 0<T/2) hp' h2 (by norm_num)
  have hc1 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (q : ℝ)/p)
  have hc2 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (q' : ℝ)/p')
  have hd1 := mul_le_mul_of_nonneg_right hc sourceA_positive.le
  have hd2 := mul_le_mul_of_nonneg_right ht sourceA_positive.le
  exact ⟨(h1'.trans hc1).trans hd1, by linarith only [h2', hc2, hd2]⟩

theorem centered_lower (N r L m top : ℕ) {K R : ℝ}
    (hN : 0<N) (hNtop : N ≤ top) (htop : top ≤ 2000000000000)
    (hm : 833333331 ≤ m) (hL : m ≤ L) (hK : 0<K)
    (hc : Real.log top ≤ (4-K)*sourceA)
    (ht : 2*Real.log ((top : ℝ)/2) ≤ (6-K)*sourceA)
    (hR : 2*(489586302219902/1000000000000000 +
      (105667 : ℝ)/m * (1518417475707393102/1000000000000000)) ≤ R)
    (hnet : 1/100+R/K+45/1000+150/1000 ≤ (493/500 : ℝ))
    (hw : ∀ t<L, 1*(6*t+r)≤N)
    (ha : ∀ t<L, 0<6*t+r) (hb : ∀ t<L, 0<N-1*(6*t+r))
    (hcop : ∀ t<L, ((6*t+r)*(N-1*(6*t+r))).Coprime 6) :
    (1/100 : ℝ)*((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      (cleanJointCount N 1 6 r L primes.toFinset 5 3 3 : ℝ) := by
  let D := (L : ℝ)*goldbachDensity N primes.toFinset
  have hd := core_denominator_pos N L (hm.trans hL)
  have hcore := (le_div_iff₀ hd).mp
    (normalized_core_survivor_lower N 1 6 r L (hm.trans hL) (fun p _ => Nat.coprime_one_left p)
      wheel_coprime_six hw)
  have hR' := revised_richert_penalty N r L m hm hL hw ha hb hcop hR
  have hRdiv : (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad N 1 6 r),
      (richert sourceA (6*t+r)+richert sourceA (N-1*(6*t+r))))/K ≤ (R/K)*D := by
    have hh := div_le_div_of_nonneg_right hR' hK.le
    convert hh using 1
    dsimp [D]
    ring
  have hdebit := (div_le_iff₀ hd).mp
    (product_debit_of_normalized_parts N r L primes_valid hw ha hb
      (square_budget N L (hNtop.trans htop) (hm.trans hL))
      (common_budget N L hN (hNtop.trans htop) (hm.trans hL)))
  have htop0 : (0 : ℝ)<top := by exact_mod_cast hN.trans_le hNtop
  have hcaps (t : ℕ) (ht' : t<L) := source_caps_of_endpoint htop0 sourceA_positive (ha t ht') (hb t ht')
    (by
      have hn' : (6*t+r)+(N-1*(6*t+r)) ≤ top := by have := hw t ht'; omega
      exact_mod_cast hn') hc ht
  have H := deleted_score_le_clean_count N 1 r L 5 3 3 (A := sourceA) (by decide)
    hK hw ha hb hcop
    (fun t ht' => by simpa only [Nat.cast_ofNat, show (5 : ℝ)+1=6 by norm_num] using (hcaps t ht').1)
    (fun t ht' => by simpa only [Nat.cast_ofNat, show (3 : ℝ)+1=4 by norm_num] using (hcaps t ht').2.1)
    (fun t ht' => by simpa only [Nat.cast_ofNat, show (3 : ℝ)+1=4 by norm_num] using (hcaps t ht').2.2)
  rw [deletedRichertScore, richertScore_eq] at H
  have hnet' := mul_le_mul_of_nonneg_right hnet hd.le
  dsimp [D] at hRdiv
  linarith only [hcore, hRdiv, hdebit, H, hnet']

private theorem centered_witness_bounded {n m top : ℕ} {K R : ℝ}
    (hn : 1 ≤ n) (hu : n ≤ top) (htop : top ≤ 2000000000000) (he : Even n)
    (hm : 833333331 ≤ m) (hwidth : 15+6*(m : ℝ) ≤ (n : ℝ) ^ (23/25 : ℝ)) (hK : 0<K)
    (hlog : Real.log top ≤ (4-K)*sourceA ∧ 2*Real.log ((top : ℝ)/2) ≤ (6-K)*sourceA)
    (hR : 2*(489586302219902/1000000000000000 +
      (105667 : ℝ)/m * (1518417475707393102/1000000000000000)) ≤ R)
    (hnet : 1/100+R/K+45/1000+150/1000 ≤ (493/500 : ℝ)) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  have hL : m ≤ centeredLength n (23/25) := centered_length_of_width hwidth
  have hpos : (0 : ℝ)<centeredLength n (23/25) := by
    exact_mod_cast (show 0<centeredLength n (23/25) by omega)
  have hw : 15 ≤ (n : ℝ)^(23/25 : ℝ) := by linarith only [hwidth, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  exact centered_witness_of_rung hn he (by norm_num) hw hpos (rate := 1/100)
    (fun p hp => (primes_valid p hp).2) (by norm_num)
    (centered_lower n (midpointStart n ⌊(n : ℝ)^(23/25 : ℝ)/2⌋₊) (centeredLength n (23/25))
      m top (by omega) hu htop hm hL hK hlog.1 hlog.2 hR hnet)

theorem centered_between {n : ℕ} (hn : 40000000000 ≤ n) (hu : n ≤ 2000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  by_cases h1 : n ≤ 100000000000
  · apply centered_witness_bounded (m := 833333331) (K := 46/25) (R := 3411/2500)
      (by omega) h1 (by norm_num) he (by norm_num)
      (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
    · exact endpoint_logs (T := 100000000000) (p := 25) (q := 54) (p' := 50) (q' := 104)
        (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num
    · norm_num
  · by_cases h2 : n ≤ 316227766016
    · have hlo : 100000000000 ≤ n := by omega
      apply centered_witness_bounded (m := 2190000000) (K := 41/25) (R := 113/100)
        (by omega) h2 (by norm_num) he (by norm_num)
        (centered_width_of_nat_power hlo (by norm_num1)) (by norm_num)
      · exact endpoint_logs (T := 316227766016) (p := 25) (q := 59) (p' := 50) (q' := 109)
          (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · norm_num
      · norm_num
    · have hlo : 316227766016 ≤ n := by omega
      apply centered_witness_bounded (m := 6330000000) (K := 133/100) (R := 103/100)
        (by omega) hu (by norm_num) he (by norm_num)
        (centered_width_of_nat_power hlo (by norm_num1)) (by norm_num)
      · exact endpoint_logs (T := 2000000000000) (p := 100) (q := 267) (p' := 200) (q' := 467)
          (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · norm_num
      · norm_num

end Rung8Extended

theorem centered_92_le_2000000000000 {n : ℕ} (hn : 38950080 ≤ n)
    (hu : n ≤ 2000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  by_cases h : n ≤ 40000000000
  · exact centered_92_le_40000000000 hn h he
  · exact Rung8Extended.centered_between (by omega) hu he

end Goldbach.MidpointSift
