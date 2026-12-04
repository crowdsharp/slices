import Goldbach.V61MidpointRung8Extended
import Goldbach.V61MidpointRung9Levels
import Goldbach.Rung9DeletedScore

/-! Centered ranges using the stronger cutoffs 665 and 805 on the ninth sieve. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section

namespace Goldbach.MidpointSift
open ArithmeticSupports SelbergCounting SourcePower ProductCRT LogGridDP LogDP

namespace Rung9Extended
open SourcePower.Rung9 SourcePower.Rung9.Budget

private theorem strengthened_core (N r L : ℕ) (hL : 34500000000 ≤ L)
    (hw : ∀ t<L, 1*(6*t+r)≤N) :
    (977/1000 : ℝ)*((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      (survivorCount (Finset.range L) primes.toFinset (fun _ => True) (productBad N 1 6 r) : ℝ) := by
  let loss : ℝ := 2138409244173672907445727159169278416245898773862755979722736828048 /
    99249637559113569143334067155835536735771433953775557946789340454075
  have hD : (34500000000 * (3444525/21553277) : ℝ) ≤ (L : ℝ)*goldbachDensity N primes.toFinset :=
    mul_le_mul (by exact_mod_cast hL) (density_lower N) (by norm_num) (Nat.cast_nonneg L)
  have hrem : (2678873 : ℝ) ≤ (1-loss-977/1000) * ((L : ℝ)*goldbachDensity N primes.toFinset) :=
    (show (2678873 : ℝ) ≤ (1-loss-977/1000) * (34500000000*(3444525/21553277)) by norm_num [loss]).trans
      (mul_le_mul_of_nonneg_left hD (by norm_num [loss]))
  have h := Rung9.core_survivor_lower N 1 6 r L (fun p _ => Nat.coprime_one_left p)
    wheel_coprime_six hw
  change (L : ℝ)*goldbachDensity N primes.toFinset*(1-loss)-2678873 ≤ _ at h
  linear_combination h + hrem

private theorem common_budget (N L : ℕ) (hN : 0 < N) (hmax : N ≤ 3000000000000)
    (hL : 34500000000 ≤ L) :
    (∑ q ∈ commonPrimeWindow N 1 primes.toFinset, cappedPrimePowerBound N primes.toFinset L q 1 1) /
      ((L : ℝ) * goldbachDensity N primes.toFinset) ≤ (104/1000 : ℝ) := by
  let Q := commonPrimeWindow N 1 primes.toFinset
  have hp (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ 47 ≤ q := by
    have hs := commonPrimeWindow_subset N 1 primes.toFinset hq
    exact ⟨(mem_deletionPrimeWindow.mp hs).2.1, deletion_prime_ge_forty_seven hs⟩
  have hcard : Q.card ≤ 6 := prime_divisor_card_le_six Q hN (by omega) hp
    (fun q hq => (mem_commonPrimeWindow.mp hq).2.1)
  have hrecip := six_prime_reciprocal_bound Q hp hcard
  have hd : (34500000000 * (3444525/21553277) : ℝ) ≤ (L : ℝ)*goldbachDensity N primes.toFinset :=
    mul_le_mul (by exact_mod_cast hL) (density_lower N) (by norm_num) (Nat.cast_nonneg L)
  have hD := core_denominator_pos N L (by omega)
  have he := (div_le_div_of_nonneg_right (root_mass_le_five_three_one_four_four_one N) hD.le).trans
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 531441) (by norm_num) hd)
  have hel : (∏ p ∈ primes.toFinset, (1+(nu N p : ℝ)))/((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      (97/1000000 : ℝ) := he.trans (by norm_num)
  have h := common_debit_of_reciprocals (R := 1025/10000) (E := 97/1000000)
    (fun q hq => by
      have hlin := capped_linear_normalized N L q 1 (fun p hp' => (primes_valid p hp').2)
        (by omega) (hp q hq).1.pos 1
      have hh := hlin.trans (add_le_add_left hel _)
      simpa only [pow_one] using hh) hrecip hcard (by norm_num)
  exact h.trans (by norm_num)

private theorem square_budget (N L : ℕ) (hmax : N ≤ 3000000000000) (hL : 34500000000 ≤ L) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
        2 * cappedPrimePowerBound N primes.toFinset L q 2 1) /
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (52/1000 : ℝ) := by
  classical
  let Q := (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N)
  let term (q : ℕ) := 2 * cappedPrimePowerBound N primes.toFinset L q 2 1 /
    ((L : ℝ)*goldbachDensity N primes.toFinset)
  have hp (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ 47 ≤ q := by
    have hs := squarePrimeWindow_subset N primes.toFinset (Finset.mem_filter.mp hq).1
    exact ⟨(mem_deletionPrimeWindow.mp hs).2.1, deletion_prime_ge_forty_seven hs⟩
  have hs : (∑ q ∈ Q, term q) ≤ (51/1000 : ℝ) + ((1733000 - 316300 : ℕ) : ℝ) * (5/10000000000) := by
    apply sum_le_table_and_tail (table := squareSet) (cost := mixedSquareCost)
    · intro q hq hl
      refine ⟨mem_squareSet.mpr ⟨(hp q hq).2, hl, (hp q hq).1⟩, ?_⟩
      unfold term
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (combined_cost N L q 2 (by omega) (hp q hq).1.pos 1) (by norm_num)
    · intro q _
      unfold mixedSquareCost
      positivity
    · exact mixed_square_sum
    · intro q hq hcut
      have hsq := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      refine ⟨?_, ?_⟩
      · by_contra hn
        have hl : 1733000 ≤ q := Nat.le_of_not_gt hn
        have h := Nat.pow_le_pow_left hl 2
        norm_num at h
        omega
      · exact square_cost_of_cut_length
          (fun p hp => (Rung9.primes_valid p hp).2) (by norm_num : (0 : ℝ)<3444525/21553277)
          (density_lower N) (by norm_num : 0 < 34500000000) hL (by norm_num : 0 < 316300) hcut (by norm_num)
    · norm_num
  rw [Finset.sum_div]
  exact hs.trans (by norm_num)

private theorem revised_richert_penalty (N r L W : ℕ) (hL : 34500000000 ≤ L)
    (hw : ∀ t<L, 1*(6*t+r)≤N)
    (ha : ∀ t<L, 0<6*t+r) (hb : ∀ t<L, 0<N-1*(6*t+r))
    (hcop : ∀ t<L, ((6*t+r)*(N-1*(6*t+r))).Coprime 6)
    {J E R : ℝ} (hW : 1≤W) (hJ : 0<J) (hJlo : J ≤ normalizedJ primes.toFinset W)
    (hE0 : 0≤E) (hE : (goldbachUpsilon N primes.toFinset W)^2 / ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ E)
    (hR : 2*((1/J)*(471587392058929/1000000000000000) +
      E*(2919481445358394176/1000000000000000)) ≤ R) :
    (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad N 1 6 r),
      (richert sourceA (6*t+r)+richert sourceA (N-1*(6*t+r)))) ≤
      R*((L : ℝ)*goldbachDensity N primes.toFinset) := by
  classical
  let D := (L : ℝ)*goldbachDensity N primes.toFinset
  have hd := core_denominator_pos N L (by omega)
  have hz := normalized_richert_budget_of_level (A := sourceA) N L W primes_valid (by omega)
    (fun q hq => (deletionSet_valid q hq).1.pos) hW hJ hJlo hE
  have hbudget := hz.trans (add_le_add
    (mul_le_mul_of_nonneg_left (richert_reciprocal_sum sourceA_positive sourceA_le_log246000)
      (by positivity : 0≤1/J))
    (mul_le_mul_of_nonneg_left (richert_weight_sum sourceA_positive sourceA_le_log246000) hE0))
  have h := goldbach_capped_richert_penalty_bound N 1 6 r L primes_valid
    (fun p hp => (deletionSet_valid p hp).1) deletionSet_disjoint (fun _ => (W : ℝ)) (fun _ _ => by
      change (1 : ℝ) ≤ (W : ℝ)
      exact_mod_cast hW)
    (fun p _ => Nat.coprime_one_left p)
    (fun p hp => six_coprime_prime (deletionSet_valid p hp).1 (deletionSet_valid p hp).2)
    (fun p _ => Nat.coprime_one_left p) wheel_coprime_six hw sourceA_positive
    (fun t ht => (ha t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)).ne')
    (fun t ht => (hb t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)).ne')
    (by
      intro t ht p hp hlog
      exact positive_weight_factor_covered
        (Nat.coprime_mul_iff_left.mp (hcop t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))).1
        sourceA_le_log246000 hp hlog)
    (by
      intro t ht p hp hlog
      exact positive_weight_factor_covered
        (Nat.coprime_mul_iff_left.mp (hcop t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))).2
        sourceA_le_log246000 hp hlog)
  have hbnd := (div_le_iff₀ hd).mp hbudget
  refine h.trans ((mul_le_mul_of_nonneg_left hbnd (by norm_num : (0 : ℝ)≤2)).trans ?_)
  change 2 * (((1/J)*(471587392058929/1000000000000000) +
    E*(2919481445358394176/1000000000000000))*D) ≤ R*D
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hR hd.le

private theorem endpoint_logs {T K : ℝ} {p q p' q' : ℕ} (hT : 0<T)
    (hp : 0<p) (hp' : 0<p') (h1 : T^p ≤ (245400 : ℝ)^q)
    (h2 : (T/2)^p' ≤ (245400 : ℝ)^q')
    (hc : (q : ℝ)/p ≤ 4-K) (ht : 2*((q' : ℝ)/p') ≤ 6-K) :
    Real.log T ≤ (4-K)*sourceA ∧ 2*Real.log (T/2) ≤ (6-K)*sourceA := by
  have hA : Real.log 245400 ≤ sourceA := by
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

private theorem centered_lower (N r L top W : ℕ) {K R J E : ℝ}
    (hN : 0<N) (hNtop : N ≤ top) (htop : top ≤ 3000000000000)
    (hL : 34500000000 ≤ L) (hK : 0<K)
    (hlog : Real.log top ≤ (4-K)*sourceA ∧ 2*Real.log ((top : ℝ)/2) ≤ (6-K)*sourceA)
    (hW : 1≤W) (hJ : 0<J) (hJlo : J ≤ normalizedJ primes.toFinset W)
    (hE0 : 0≤E) (hE : (goldbachUpsilon N primes.toFinset W)^2 / ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ E)
    (hR : 2*((1/J)*(471587392058929/1000000000000000) +
      E*(2919481445358394176/1000000000000000)) ≤ R)
    (hnet : 1/2000+R/K+52/1000+104/1000 ≤ (977/1000 : ℝ))
    (hw : ∀ t<L, 1*(6*t+r)≤N)
    (ha : ∀ t<L, 0<6*t+r) (hb : ∀ t<L, 0<N-1*(6*t+r))
    (hcop : ∀ t<L, ((6*t+r)*(N-1*(6*t+r))).Coprime 6) :
    (1/2000 : ℝ)*((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      (cleanJointCount N 1 6 r L primes.toFinset 5 3 3 : ℝ) := by
  let D := (L : ℝ)*goldbachDensity N primes.toFinset
  have hd := core_denominator_pos N L (by omega)
  have hcore := strengthened_core N r L hL hw
  have hR' := revised_richert_penalty N r L W hL hw ha hb hcop hW hJ hJlo hE0 hE hR
  have hRdiv : (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad N 1 6 r),
      (richert sourceA (6*t+r)+richert sourceA (N-1*(6*t+r))))/K ≤ (R/K)*D := by
    have hh := div_le_div_of_nonneg_right hR' hK.le
    convert hh using 1
    dsimp [D]
    ring
  have hdebit := (div_le_iff₀ hd).mp
    (product_debit_of_normalized_parts N r L primes_valid hw ha hb
      (square_budget N L (hNtop.trans htop) hL) (common_budget N L hN (hNtop.trans htop) hL))
  have htop0 : (0 : ℝ)<top := by exact_mod_cast hN.trans_le hNtop
  have hcaps (t : ℕ) (ht' : t<L) := source_caps_of_endpoint htop0 sourceA_positive (ha t ht') (hb t ht')
    (by
      have hn' : (6*t+r)+(N-1*(6*t+r)) ≤ top := by have := hw t ht'; omega
      exact_mod_cast hn') hlog.1 hlog.2
  have H := deleted_score_le_clean_count N 1 r L 5 3 3 (A := sourceA) (by decide)
    hK hw ha hb hcop
    (fun t ht' => by simpa only [Nat.cast_ofNat, show (5 : ℝ)+1=6 by norm_num] using (hcaps t ht').1)
    (fun t ht' => by simpa only [Nat.cast_ofNat, show (3 : ℝ)+1=4 by norm_num] using (hcaps t ht').2.1)
    (fun t ht' => by simpa only [Nat.cast_ofNat, show (3 : ℝ)+1=4 by norm_num] using (hcaps t ht').2.2)
  rw [deletedRichertScore, richertScore_eq] at H
  have hnet' := mul_le_mul_of_nonneg_right hnet hd.le
  dsimp [D] at hRdiv
  linarith only [hcore, hRdiv, hdebit, H, hnet']

private theorem centered_witness_bounded {n m top W : ℕ} {K R J E : ℝ}
    (hn : 1 ≤ n) (hu : n ≤ top) (htop : top ≤ 3000000000000) (he : Even n)
    (hm : 34500000000 ≤ m) (hwidth : 15+6*(m : ℝ) ≤ (n : ℝ)^(23/25 : ℝ)) (hK : 0<K)
    (hlog : Real.log top ≤ (4-K)*sourceA ∧ 2*Real.log ((top : ℝ)/2) ≤ (6-K)*sourceA)
    (hW : 1≤W) (hJ : 0<J) (hJlo : J ≤ normalizedJ primes.toFinset W) (hE0 : 0≤E)
    (hE : ∀ L≥m, (goldbachUpsilon n primes.toFinset W)^2 / ((L : ℝ)*goldbachDensity n primes.toFinset) ≤ E)
    (hR : 2*((1/J)*(471587392058929/1000000000000000) +
      E*(2919481445358394176/1000000000000000)) ≤ R)
    (hnet : 1/2000+R/K+52/1000+104/1000 ≤ (977/1000 : ℝ)) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  have hL : m ≤ centeredLength n (23/25) := centered_length_of_width hwidth
  have hpos : (0 : ℝ)<centeredLength n (23/25) := by
    exact_mod_cast (show 0<centeredLength n (23/25) by omega)
  have hw : 15 ≤ (n : ℝ)^(23/25 : ℝ) := by linarith only [hwidth, (Nat.cast_nonneg m : (0 : ℝ)≤m)]
  exact centered_witness_of_rung hn he (by norm_num) hw hpos (rate := 1/2000)
    (fun p hp => (primes_valid p hp).2) (by norm_num)
    (centered_lower n (midpointStart n ⌊(n : ℝ)^(23/25 : ℝ)/2⌋₊) (centeredLength n (23/25))
      top W (by omega) hu htop (hm.trans hL) hK hlog hW hJ hJlo hE0 (hE _ hL) hR hnet)

theorem centered_between {n : ℕ} (hn : 2000000000000 ≤ n) (hu : n ≤ 3000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  by_cases h1 : n ≤ 2500000000000
  · apply centered_witness_bounded (W := 665) (m := 34500000000) (K := 151/100) (R := 307/250)
      (J := 809/1000) (E := 106/10000000) (by omega) h1 (by norm_num) he (by norm_num)
      (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
    · exact endpoint_logs (T := 2500000000000) (p := 25) (q := 60) (p' := 200) (q' := 449)
        (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · decide
    · norm_num
    · exact level665_j_lower
    · norm_num
    · exact level665_error n
    · norm_num
    · norm_num
  · have hlo : 2500000000000 ≤ n := by omega
    apply centered_witness_bounded (W := 805) (m := 42400000000) (K := 37/25) (R := 607/500)
      (J := 8239/10000) (E := 117/10000000) (by omega) hu (by norm_num) he (by norm_num)
      (centered_width_of_nat_power hlo (by norm_num1)) (by norm_num)
    · exact endpoint_logs (T := 3000000000000) (p := 25) (q := 62) (p' := 50) (q' := 113)
        (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · decide
    · norm_num
    · exact level805_j_lower
    · norm_num
    · exact level805_error n
    · norm_num
    · norm_num

end Rung9Extended

theorem centered_92_le_3000000000000 {n : ℕ} (hn : 38950080 ≤ n)
    (hu : n ≤ 3000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  by_cases h : n ≤ 2000000000000
  · exact centered_92_le_2000000000000 hn h he
  · exact Rung9Extended.centered_between (by omega) hu he

end Goldbach.MidpointSift
