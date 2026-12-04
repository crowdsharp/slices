import Goldbach.V61MidpointFiniteJoin
import Goldbach.V61MidpointRung10WideSquare
import Goldbach.V61MidpointRung10Levels
import Goldbach.V61MidpointRung10Richert
import Goldbach.Rung10JointScore
import Goldbach.V61MidpointDiscountedCount

/-! The 0.92 midpoint window through fifteen trillion, with separate levels
for the small and large primes of the Rung 10 Richert window. -/

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 2200
open scoped BigOperators
noncomputable section

namespace Goldbach.MidpointSift

open ArithmeticSupports SelbergCounting ProductCRT LogGridDP LogDP

namespace Rung10Extended

open SourcePower.Rung10 SourcePower.Rung10.Budget

private def splitLevel (x y : ℕ) (q : ℕ) : ℝ :=
  if q < 5000 then x else y

private def levelError (m mass : ℕ) : ℝ :=
  (mass : ℝ)^2 / ((m : ℝ)*(155003625/1013004019))

private def richertRate (m mx my : ℕ) (Jx Jy : ℝ) : ℝ :=
  2*(min ((1/Jx)*(402128/1000000) + levelError m mx * 279) (nearLinearRate m) +
    ((1/Jy)*(89046/1000000) + levelError m my * 5501))

private theorem revised_richert_penalty (N r L m x y mx my : ℕ)
    (hm : 50000000000 ≤ m) (hL : m ≤ L)
    (hw : ∀ t<L, 1*(6*t+r)≤N)
    (ha : ∀ t<L, 0<6*t+r) (hb : ∀ t<L, 0<N-1*(6*t+r))
    (hcop : ∀ t<L, ((6*t+r)*(N-1*(6*t+r))).Coprime 6)
    {Jx Jy : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hJx : 0 < Jx) (hJy : 0 < Jy)
    (hxlo : Jx ≤ normalizedJ primes.toFinset x) (hylo : Jy ≤ normalizedJ primes.toFinset y)
    (hmx : levelRootMass primes.toFinset x ≤ mx) (hmy : levelRootMass primes.toFinset y ≤ my) :
    (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad N 1 6 r),
      (richert sourceA (6*t+r)+richert sourceA (N-1*(6*t+r)))) ≤
      richertRate m mx my Jx Jy * ((L : ℝ)*goldbachDensity N primes.toFinset) := by
  classical
  let D := (L : ℝ)*goldbachDensity N primes.toFinset
  have hd : 0 < D := core_denominator_pos N L (by omega)
  have he0 (mass : ℕ) : 0 ≤ levelError m mass := by unfold levelError; positivity
  have he₁ : (goldbachUpsilon N primes.toFinset x)^2 / D ≤ levelError m mx :=
    level_error N L x m mx (by omega) hL hx hmx
  have he₂ : (goldbachUpsilon N primes.toFinset y)^2 / D ≤ levelError m my :=
    level_error N L y m my (by omega) hL hy hmy
  let S := deletionSet.filter (fun q => q < 5000)
  let B := deletionSet.filter (fun q => ¬q < 5000)
  have hq (p : ℕ) (hp : p ∈ deletionSet) : 0 < p := (deletionSet_valid p hp).1.pos
  have hs := normalized_richert_budget_of_level (Q := S) (A := sourceA) N L x
    primes_valid (by omega) (fun q h => hq q (Finset.mem_filter.mp h).1)
    hx hJx hxlo he₁
  have hb' := normalized_richert_budget_of_level (Q := B) (A := sourceA) N L y
    primes_valid (by omega) (fun q h => hq q (Finset.mem_filter.mp h).1)
    hy hJy hylo he₂
  have hsmallSelberg := hs.trans (add_le_add
    (mul_le_mul_of_nonneg_left reciprocal_bounds.1 (by positivity : 0 ≤ 1/Jx))
    (mul_le_mul_of_nonneg_left weight_bounds.1 (he0 mx)))
  have hsmall := le_min hsmallSelberg (normalized_near_richert_budget_linear N L m (fun _ => x) hm hL)
  have hlarge := hb'.trans (add_le_add
    (mul_le_mul_of_nonneg_left reciprocal_bounds.2 (by positivity : 0 ≤ 1/Jy))
    (mul_le_mul_of_nonneg_left weight_bounds.2 (he0 my)))
  have hsplit :
      cappedRichertBudget N primes.toFinset deletionSet L sourceA (splitLevel x y) =
        cappedRichertBudget N primes.toFinset S L sourceA (fun _ => x) +
        cappedRichertBudget N primes.toFinset B L sourceA (fun _ => y) := by
    have hpart :
        cappedRichertBudget N primes.toFinset deletionSet L sourceA (splitLevel x y) =
          cappedRichertBudget N primes.toFinset S L sourceA (splitLevel x y) +
          cappedRichertBudget N primes.toFinset B L sourceA (splitLevel x y) :=
      (Finset.sum_filter_add_sum_filter_not deletionSet (fun q => q < 5000)
        (fun q => richertWeight sourceA q *
          cappedPrimePowerBound N primes.toFinset L q 1 (splitLevel x y q))).symm
    have hl :
        cappedRichertBudget N primes.toFinset S L sourceA (splitLevel x y) =
          cappedRichertBudget N primes.toFinset S L sourceA (fun _ => x) := by
      unfold cappedRichertBudget
      apply Finset.sum_congr rfl
      intro q hq
      have hs : q < 5000 := (Finset.mem_filter.mp hq).2
      simp only [splitLevel, if_pos hs]
    have hh :
        cappedRichertBudget N primes.toFinset B L sourceA (splitLevel x y) =
          cappedRichertBudget N primes.toFinset B L sourceA (fun _ => y) := by
      unfold cappedRichertBudget
      apply Finset.sum_congr rfl
      intro q hq
      have hh : ¬q < 5000 := (Finset.mem_filter.mp hq).2
      simp only [splitLevel, if_neg hh]
    exact hpart.trans (congrArg₂ (· + ·) hl hh)
  have hbudget : cappedRichertBudget N primes.toFinset deletionSet L sourceA (splitLevel x y) / D ≤
      min ((1/Jx)*(402128/1000000) + levelError m mx * 279) (nearLinearRate m) +
        ((1/Jy)*(89046/1000000) + levelError m my * 5501) := by
    rw [hsplit, add_div]
    exact add_le_add hsmall hlarge
  have h := goldbach_capped_richert_penalty_bound N 1 6 r L primes_valid
    (fun p hp => (deletionSet_valid p hp).1) deletionSet_disjoint (splitLevel x y) (fun p _ => by
      unfold splitLevel
      split
      · exact_mod_cast hx
      · exact_mod_cast hy)
    (fun p _ => Nat.coprime_one_left p)
    (fun p hp => six_coprime_prime (deletionSet_valid p hp).1 (deletionSet_valid p hp).2)
    (fun p _ => Nat.coprime_one_left p) wheel_coprime_six hw sourceA_positive
    (fun t ht => (ha t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)).ne')
    (fun t ht => (hb t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)).ne')
    (by
      intro t ht p hp hlog
      exact positive_weight_factor_covered
        (Nat.coprime_mul_iff_left.mp (hcop t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))).1
        sourceA_le_log432000 hp hlog)
    (by
      intro t ht p hp hlog
      exact positive_weight_factor_covered
        (Nat.coprime_mul_iff_left.mp (hcop t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))).2
        sourceA_le_log432000 hp hlog)
  have hbnd := (div_le_iff₀ hd).mp hbudget
  apply h.trans
  unfold richertRate
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hbnd (by norm_num)

private theorem endpoint_logs {T K : ℝ} {p q p' q' : ℕ} (hT : 0<T)
    (hp : 0<p) (hp' : 0<p') (h1 : T^p ≤ (431000 : ℝ)^q)
    (h2 : (T/2)^p' ≤ (431000 : ℝ)^q')
    (hc : (q : ℝ)/p ≤ 4-K) (ht : 2*((q' : ℝ)/p') ≤ 6-K) :
    Real.log T ≤ (4-K)*sourceA ∧ 2*Real.log (T/2) ≤ (6-K)*sourceA := by
  have hA : Real.log 431000 ≤ sourceA := by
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

private theorem centered_lower_with_square (N r L m top x y mx my : ℕ) {K Jx Jy Sq Common : ℝ}
    (hN : 0<N) (hNtop : N ≤ top)
    (hm : 50000000000 ≤ m) (hL : m ≤ L) (hK : 0<K)
    (hlog : Real.log top ≤ (4-K)*sourceA ∧ 2*Real.log ((top : ℝ)/2) ≤ (6-K)*sourceA)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hJx : 0 < Jx) (hJy : 0 < Jy)
    (hxlo : Jx ≤ normalizedJ primes.toFinset x) (hylo : Jy ≤ normalizedJ primes.toFinset y)
    (hmx : levelRootMass primes.toFinset x ≤ mx) (hmy : levelRootMass primes.toFinset y ≤ my)
    (hnet : 1/2000 + richertRate m mx my Jx Jy/K + Sq + Common ≤ (99975/100000 : ℝ))
    (hsquare : ∀ L' : ℕ, m ≤ L' →
      (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
        2*cappedPrimePowerBound N primes.toFinset L' q 2 1) /
        ((L' : ℝ)*goldbachDensity N primes.toFinset) ≤ Sq)
    (hcommon : ∀ L' : ℕ, m ≤ L' →
      (∑ q ∈ commonPrimeWindow N 1 primes.toFinset,
        commonResidualWeight sourceA K q*cappedPrimePowerBound N primes.toFinset L' q 1 1) /
      ((L' : ℝ)*goldbachDensity N primes.toFinset) ≤ Common)
    (hw : ∀ t<L, 1*(6*t+r)≤N)
    (ha : ∀ t<L, 0<6*t+r) (hb : ∀ t<L, 0<N-1*(6*t+r))
    (hcop : ∀ t<L, ((6*t+r)*(N-1*(6*t+r))).Coprime 6) :
    (1/2000 : ℝ)*((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      (cleanJointCount N 1 6 r L primes.toFinset 5 3 3 : ℝ) := by
  let D := (L : ℝ)*goldbachDensity N primes.toFinset
  have hd : 0 < D := core_denominator_pos N L (by omega)
  have hcore := exact_finite_core_lower N r L (hm.trans hL) hw
  have hR' := revised_richert_penalty N r L m x y mx my hm hL hw ha hb hcop
    hx hy hJx hJy hxlo hylo hmx hmy
  have hRdiv : (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad N 1 6 r),
      (richert sourceA (6*t+r)+richert sourceA (N-1*(6*t+r))))/K ≤
        (richertRate m mx my Jx Jy/K)*D := by
    have hh := div_le_div_of_nonneg_right hR' hK.le
    convert hh using 1
    dsimp [D]
    ring
  have hs := (div_le_iff₀ hd).mp (hsquare L hL)
  have hc := (div_le_iff₀ hd).mp (hcommon L hL)
  have htop0 : (0 : ℝ)<top := by exact_mod_cast hN.trans_le hNtop
  have hcaps (t : ℕ) (ht' : t<L) := source_caps_of_endpoint htop0 sourceA_positive (ha t ht') (hb t ht')
    (by
      have hn' : (6*t+r)+(N-1*(6*t+r)) ≤ top := by have := hw t ht'; omega
      exact_mod_cast hn') hlog.1 hlog.2
  have H := discounted_joint_count_bound N r L hK hw ha hb hcop
    (fun t ht' => by simpa only [Nat.cast_ofNat, show (5 : ℝ)+1=6 by norm_num] using (hcaps t ht').1)
    (fun t ht' => by simpa only [Nat.cast_ofNat, show (3 : ℝ)+1=4 by norm_num] using (hcaps t ht').2.1)
    (fun t ht' => by simpa only [Nat.cast_ofNat, show (3 : ℝ)+1=4 by norm_num] using (hcaps t ht').2.2)
  dsimp only at H
  have hnet' := mul_le_mul_of_nonneg_right hnet hd.le
  dsimp [D] at hRdiv hs hc hnet'
  linarith only [hcore, hRdiv, hs, hc, H, hnet']

private theorem centered_witness_bounded_with_square {n m top x y mx my : ℕ} {K Jx Jy Sq Common : ℝ}
    (hn : 1 ≤ n) (hu : n ≤ top) (he : Even n)
    (hm : 50000000000 ≤ m) (hwidth : 15+6*(m : ℝ) ≤ (n : ℝ)^(23/25 : ℝ)) (hK : 0<K)
    (hlog : Real.log top ≤ (4-K)*sourceA ∧ 2*Real.log ((top : ℝ)/2) ≤ (6-K)*sourceA)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hJx : 0 < Jx) (hJy : 0 < Jy)
    (hxlo : Jx ≤ normalizedJ primes.toFinset x) (hylo : Jy ≤ normalizedJ primes.toFinset y)
    (hmx : levelRootMass primes.toFinset x ≤ mx) (hmy : levelRootMass primes.toFinset y ≤ my)
    (hnet : 1/2000 + richertRate m mx my Jx Jy/K + Sq + Common ≤ (99975/100000 : ℝ))
    (hsquare : ∀ L' : ℕ, m ≤ L' →
      (∑ q ∈ (squarePrimeWindow n primes.toFinset).filter (fun q => ¬q ∣ n),
        2*cappedPrimePowerBound n primes.toFinset L' q 2 1) /
        ((L' : ℝ)*goldbachDensity n primes.toFinset) ≤ Sq)
    (hcommon : ∀ L' : ℕ, m ≤ L' →
      (∑ q ∈ commonPrimeWindow n 1 primes.toFinset,
        commonResidualWeight sourceA K q*cappedPrimePowerBound n primes.toFinset L' q 1 1) /
      ((L' : ℝ)*goldbachDensity n primes.toFinset) ≤ Common) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  have hL : m ≤ centeredLength n (23/25) := centered_length_of_width hwidth
  have hpos : (0 : ℝ)<centeredLength n (23/25) := by
    exact_mod_cast (show 0<centeredLength n (23/25) by omega)
  have hw : 15 ≤ (n : ℝ)^(23/25 : ℝ) := by linarith only [hwidth, (Nat.cast_nonneg m : (0 : ℝ)≤m)]
  exact centered_witness_of_rung hn he (by norm_num) hw hpos (rate := 1/2000)
    (fun p hp => (primes_valid p hp).2) (by norm_num)
    (centered_lower_with_square n (midpointStart n ⌊(n : ℝ)^(23/25 : ℝ)/2⌋₊) (centeredLength n (23/25))
      m top x y mx my (by omega) hu hm hL hK hlog hx hy hJx hJy hxlo hylo hmx hmy hnet hsquare hcommon)
private theorem centered_witness_bounded {n m top x y mx my : ℕ} {K Jx Jy : ℝ}
    (hn : 1 ≤ n) (hu : n ≤ top) (htop : top ≤ 15000000000000) (he : Even n)
    (hm : 50000000000 ≤ m) (hwidth : 15+6*(m : ℝ) ≤ (n : ℝ)^(23/25 : ℝ)) (hK : 0<K)
    (hlog : Real.log top ≤ (4-K)*sourceA ∧ 2*Real.log ((top : ℝ)/2) ≤ (6-K)*sourceA)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hJx : 0 < Jx) (hJy : 0 < Jy)
    (hxlo : Jx ≤ normalizedJ primes.toFinset x) (hylo : Jy ≤ normalizedJ primes.toFinset y)
    (hmx : levelRootMass primes.toFinset x ≤ mx) (hmy : levelRootMass primes.toFinset y ≤ my)
    (hnet : 1/2000 + richertRate m mx my Jx Jy/K + 51/1000 + 1095/10000 ≤ (978/1000 : ℝ)) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) :=
  centered_witness_bounded_with_square (Common := 1095/10000) hn hu he hm hwidth hK hlog
    hx hy hJx hJy hxlo hylo hmx hmy (hnet.trans (by norm_num))
    (fun L hL => square_budget n L (hu.trans htop) (hm.trans hL))
    (fun L hL => (common_residual_budget_le_undiscounted n L hK).trans
      (common_budget n L (by omega) (hu.trans htop) (hm.trans hL)))

theorem centered_between {n : ℕ} (hn : 3000000000000 ≤ n) (hu : n ≤ 15000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  by_cases h1 : n ≤ 5000000000000
  · apply centered_witness_bounded (x := 3000) (y := 250) (mx := 755) (my := 123)
      (m := 50000000000) (K := 159/100) (Jx := 886/1000) (Jy := 89/125)
      (by omega) h1 (by norm_num) he (by norm_num)
      (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
    · exact endpoint_logs (T := 5000000000000) (p := 25) (q := 59) (p' := 200) (q' := 441)
        (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact level3000.2
    · exact level250_normalizedJ_lower
    · exact level3000.1.le
    · exact level250_mass.le
    · norm_num [richertRate,levelError,nearLinearRate,min_def]
  by_cases h2 : n ≤ 8000000000000
  · have hlo : 5000000000000 ≤ n := by omega
    apply centered_witness_bounded (x := 4000) (y := 325) (mx := 923) (my := 151)
      (m := 80000000000) (K := 152/100) (Jx := 9/10) (Jy := 733/1000)
      (by omega) h2 (by norm_num) he (by norm_num)
      (centered_width_of_nat_power hlo (by norm_num1)) (by norm_num)
    · exact endpoint_logs (T := 8000000000000) (p := 25) (q := 59) (p' := 25) (q' := 56)
        (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact level4000.2
    · exact level325.2
    · exact level4000.1.le
    · exact level325.1.le
    · norm_num [richertRate,levelError,nearLinearRate,min_def]
  by_cases h3 : n ≤ 12000000000000
  · have hlo : 8000000000000 ≤ n := by omega
    apply centered_witness_bounded (x := 4000) (y := 455) (mx := 923) (my := 199)
      (m := 123000000000) (K := 146/100) (Jx := 9/10) (Jy := 765/1000)
      (by omega) h3 (by norm_num) he (by norm_num)
      (centered_width_of_nat_power hlo (by norm_num1)) (by norm_num)
    · exact endpoint_logs (T := 12000000000000) (p := 25) (q := 59) (p' := 100) (q' := 227)
        (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact level4000.2
    · exact level455.2
    · exact level4000.1.le
    · exact level455.1.le
    · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · have hlo : 12000000000000 ≤ n := by omega
    apply centered_witness_bounded (x := 6000) (y := 455) (mx := 1203) (my := 199)
      (m := 178000000000) (K := 142/100) (Jx := 915/1000) (Jy := 765/1000)
      (by omega) hu (by norm_num) he (by norm_num)
      (centered_width_of_nat_power hlo (by norm_num1)) (by norm_num)
    · exact endpoint_logs (T := 15000000000000) (p := 25) (q := 59) (p' := 100) (q' := 229)
        (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact level6000.2
    · exact level455.2
    · exact level6000.1.le
    · exact level455.1.le
    · norm_num [richertRate,levelError,nearLinearRate,min_def]

theorem centered_15e12_to_21e12 {n : ℕ} (hn : 15000000000000 ≤ n)
    (hu : n ≤ 21000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 220000000000)
      (x := 6545) (y := 455) (mx := 1283) (my := 199)
      (K := 11/8) (Jx := 91953/100000) (Jy := 765/1000) (Sq := 28/1000) (Common := 1095/10000)
      (by omega) hu he (by norm_num)
      (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · exact endpoint_logs (T := 21000000000000) (p := 2) (q := 5) (p' := 16) (q' := 37)
      (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level6545.2
  · exact level455.2
  · exact level6545.1.le
  · exact level455.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · exact fun L hL => square_budget_through_21e12 n L hu hL
  · exact fun L hL => (common_residual_budget_le_undiscounted n L (by norm_num)).trans
      (common_budget_through_21e12 n L (by omega) hu (by omega))

theorem centered_21e12_to_26e12 {n : ℕ} (hn : 21000000000000 ≤ n)
    (hu : n ≤ 26000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 300000000000)
    (x := 7735) (y := 665) (mx := 1451) (my := 259)
    (K := 1345/1000) (Jx := 92617/100000) (Jy := 79162/100000)
    (Sq := 25/1000) (Common := 108/1000)
    (by omega) hu he (by norm_num)
    (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · apply endpoint_logs (T := 26000000000000) (p := 2) (q := 5) (p' := 171) (q' := 398)
      (by norm_num) (by decide) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
    rw [show (26000000000000 : ℝ)/2 = 13000000000000 by norm_num]
    exact_mod_cast (show (13000000000000 : ℕ)^171 ≤ 431000^398 by decide +kernel)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level7735.2
  · exact level665.2
  · exact level7735.1.le
  · exact level665.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · exact fun L hL => square_budget_through_26e12 n L hu hL
  · exact fun L hL => (common_residual_budget_le_undiscounted n L (by norm_num)).trans
      (common_budget_through_26e12 n L (by omega) hu hL)

theorem centered_26e12_to_36e12 {n : ℕ} (hn : 26000000000000 ≤ n)
    (hu : n ≤ 36000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 366000000000)
    (x := 8855) (y := 665) (mx := 1579) (my := 259)
    (K := 1294/1000) (Jx := 93066/100000) (Jy := 79162/100000)
    (Sq := 180/10000) (Common := 1078/10000)
    (by omega) hu he (by norm_num)
    (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · apply endpoint_logs (T := 36000000000000) (p := 2) (q := 5) (p' := 17) (q' := 40)
      (by norm_num) (by decide) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
    rw [show (36000000000000 : ℝ)/2 = 18000000000000 by norm_num]
    exact_mod_cast (show (18000000000000 : ℕ)^17 ≤ 431000^40 by decide +kernel)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level8855.2
  · exact level665.2
  · exact level8855.1.le
  · exact level665.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · intro L hL
    exact (square_budget_of_length_and_window n L 366000000000 6100000 (by omega) (by decide) hL).trans
      (by norm_num [Goldbach.PrimeWheel.squareBudget])
  · intro L hL
    exact (common_residual_budget_le_undiscounted n L (by norm_num)).trans
      ((common_budget_of_length_and_factor_limit n L 366000000000 (by omega) (by omega) (by decide) hL).trans (by norm_num))

theorem centered_36e12_to_40e12 {n : ℕ} (hn : 36000000000000 ≤ n)
    (hu : n ≤ 40000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 493000000000)
    (x := 8897) (y := 805) (mx := 1587) (my := 303)
    (K := 1278/1000) (Jx := 93087/100000) (Jy := 80661/100000)
    (Sq := 166/10000) (Common := 1078/10000)
    (by omega) hu he (by norm_num)
    (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · apply endpoint_logs (T := 40000000000000) (p := 2) (q := 5) (p' := 61) (q' := 144)
      (by norm_num) (by decide) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
    rw [show (40000000000000 : ℝ)/2 = 20000000000000 by norm_num]
    exact_mod_cast (show (20000000000000 : ℕ)^61 ≤ 431000^144 by decide +kernel)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level8897.2
  · exact level805.2
  · exact level8897.1.le
  · exact level805.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · intro L hL
    exact (square_budget_of_length_and_window n L 493000000000 6500000 (by omega) (by decide) hL).trans
      (by norm_num [Goldbach.PrimeWheel.squareBudget])
  · intro L hL
    exact (common_residual_budget_le_undiscounted n L (by norm_num)).trans
      ((common_budget_of_length_and_factor_limit n L 493000000000 (by omega) (by omega) (by decide) hL).trans (by norm_num))

theorem centered_40e12_to_41e12 {n : ℕ} (hn : 40000000000000 ≤ n)
    (hu : n ≤ 41000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 544000000000)
    (x := 11305) (y := 805) (mx := 1819) (my := 303)
    (K := 1274/1000) (Jx := 93707/100000) (Jy := 80661/100000)
    (Sq := 162/10000) (Common := 1078/10000)
    (by omega) hu he (by norm_num)
    (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · apply endpoint_logs (T := 41000000000000) (p := 2) (q := 5) (p' := 91) (q' := 215)
      (by norm_num) (by decide) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
    rw [show (41000000000000 : ℝ)/2 = 20500000000000 by norm_num]
    exact_mod_cast (show (20500000000000 : ℕ)^91 ≤ 431000^215 by decide +kernel)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level11305.2
  · exact level805.2
  · exact level11305.1.le
  · exact level805.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · intro L hL
    exact (square_budget_of_length_and_window n L 544000000000 6600000 (by omega) (by decide) hL).trans
      (by norm_num [Goldbach.PrimeWheel.squareBudget])
  · intro L hL
    exact (common_residual_budget_le_undiscounted n L (by norm_num)).trans
      ((common_budget_of_length_and_factor_limit n L 544000000000 (by omega) (by omega) (by decide) hL).trans (by norm_num))

theorem centered_41e12_to_67e12 {n : ℕ} (hn : 41000000000000 ≤ n)
    (hu : n ≤ 67000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 556000000000)
    (x := 7735) (y := 805) (mx := 1451) (my := 303)
    (K := 1198/1000) (Jx := 92617/100000) (Jy := 80661/100000)
    (Sq := 162/10000) (Common := 1078/10000)
    (by omega) hu he (by norm_num)
    (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · apply endpoint_logs (T := 67000000000000) (p := 2) (q := 5) (p' := 202) (q' := 485)
      (by norm_num) (by decide) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
    rw [show (67000000000000 : ℝ)/2 = 33500000000000 by norm_num]
    exact_mod_cast (show (33500000000000 : ℕ)^202 ≤ 431000^485 by decide +kernel)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level7735.2
  · exact level805.2
  · exact level7735.1.le
  · exact level805.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · intro L hL
    exact (square_budget_of_length_and_window n L 556000000000 8300000 (by omega) (by decide) hL).trans
      (by norm_num [Goldbach.PrimeWheel.squareBudget])
  · intro L hL
    exact (common_residual_budget_le_undiscounted n L (by norm_num)).trans
      ((common_budget_of_length_and_factor_limit n L 556000000000 (by omega) (by omega) (by decide) hL).trans (by norm_num))

theorem centered_67e12_to_73e12 {n : ℕ} (hn : 67000000000000 ≤ n)
    (hu : n ≤ 73000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 874000000000)
    (x := 7735) (y := 1105) (mx := 1451) (my := 383)
    (K := 1185/1000) (Jx := 92617/100000) (Jy := 82913/100000)
    (Sq := 148/10000) (Common := 1077/10000)
    (by omega) hu he (by norm_num)
    (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · apply endpoint_logs (T := 73000000000000) (p := 2) (q := 5) (p' := 27) (q' := 65)
      (by norm_num) (by decide) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
    rw [show (73000000000000 : ℝ)/2 = 36500000000000 by norm_num]
    exact_mod_cast (show (36500000000000 : ℕ)^27 ≤ 431000^65 by decide +kernel)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level7735.2
  · exact level1105.2
  · exact level7735.1.le
  · exact level1105.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · intro L hL
    exact (square_budget_of_length_and_window n L 874000000000 8700000 (by omega) (by decide) hL).trans
      (by norm_num [Goldbach.PrimeWheel.squareBudget])
  · intro L hL
    exact (common_residual_budget_le_undiscounted n L (by norm_num)).trans
      ((common_budget_of_length_and_factor_limit n L 874000000000 (by omega) (by omega) (by decide) hL).trans (by norm_num))

theorem centered_73e12_to_74e12 {n : ℕ} (hn : 73000000000000 ≤ n)
    (hu : n ≤ 74000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 946000000000)
    (x := 7735) (y := 1105) (mx := 1451) (my := 383)
    (K := 1183/1000) (Jx := 92617/100000) (Jy := 82913/100000)
    (Sq := 146/10000) (Common := 1077/10000)
    (by omega) hu he (by norm_num)
    (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · apply endpoint_logs (T := 74000000000000) (p := 2) (q := 5) (p' := 49) (q' := 118)
      (by norm_num) (by decide) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
    rw [show (74000000000000 : ℝ)/2 = 37000000000000 by norm_num]
    exact_mod_cast (show (37000000000000 : ℕ)^49 ≤ 431000^118 by decide +kernel)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level7735.2
  · exact level1105.2
  · exact level7735.1.le
  · exact level1105.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · intro L hL
    exact (square_budget_of_length_and_window n L 946000000000 8800000 (by omega) (by decide) hL).trans
      (by norm_num [Goldbach.PrimeWheel.squareBudget])
  · intro L hL
    exact (common_residual_budget_le_undiscounted n L (by norm_num)).trans
      ((common_budget_of_length_and_factor_limit n L 946000000000 (by omega) (by omega) (by decide) hL).trans (by norm_num))

theorem centered_74e12_to_169e12 {n : ℕ} (hn : 74000000000000 ≤ n)
    (hu : n ≤ 169000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 958000000000)
    (x := 7735) (y := 1105) (mx := 1451) (my := 383)
    (K := 1056/1000) (Jx := 92617/100000) (Jy := 82913/100000)
    (Sq := 147/10000) (Common := 26/10000)
    (by omega) hu he (by norm_num)
    (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · apply endpoint_logs (T := 169000000000000) (p := 3) (q := 8) (p' := 89) (q' := 220)
      (by norm_num) (by decide) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
    rw [show (169000000000000 : ℝ)/2 = 84500000000000 by norm_num]
    exact_mod_cast (show (84500000000000 : ℕ)^89 ≤ 431000^220 by decide +kernel)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level7735.2
  · exact level1105.2
  · exact level7735.1.le
  · exact level1105.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · intro L hL
    exact (square_budget_of_length_and_window n L 958000000000 13100000 (by omega) (by decide) hL).trans
      (by norm_num [Goldbach.PrimeWheel.squareBudget])
  · exact fun L hL => scaled_common_residual_budget n L (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num)

theorem centered_169e12_to_184e12 {n : ℕ} (hn : 169000000000000 ≤ n)
    (hu : n ≤ 184000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 2048000000000)
    (x := 7735) (y := 1729) (mx := 1451) (my := 531)
    (K := 1043/1000) (Jx := 92617/100000) (Jy := 85916/100000)
    (Sq := 135/10000) (Common := 26/10000)
    (by omega) hu he (by norm_num)
    (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · apply endpoint_logs (T := 184000000000000) (p := 3) (q := 8) (p' := 186) (q' := 461)
      (by norm_num) (by decide) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
    rw [show (184000000000000 : ℝ)/2 = 92000000000000 by norm_num]
    exact_mod_cast (show (92000000000000 : ℕ)^186 ≤ 431000^461 by decide +kernel)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level7735.2
  · exact level1729.2
  · exact level7735.1.le
  · exact level1729.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · intro L hL
    exact (square_budget_of_length_and_window n L 2048000000000 13700000 (by omega) (by decide) hL).trans
      (by norm_num [Goldbach.PrimeWheel.squareBudget])
  · exact fun L hL => scaled_common_residual_budget n L (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num)

theorem centered_184e12_to_185e12 {n : ℕ} (hn : 184000000000000 ≤ n)
    (hu : n ≤ 185000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 2215000000000)
    (x := 7735) (y := 1729) (mx := 1451) (my := 531)
    (K := 1042/1000) (Jx := 92617/100000) (Jy := 85916/100000)
    (Sq := 134/10000) (Common := 26/10000)
    (by omega) hu he (by norm_num)
    (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · apply endpoint_logs (T := 185000000000000) (p := 3) (q := 8) (p' := 71) (q' := 176)
      (by norm_num) (by decide) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
    rw [show (185000000000000 : ℝ)/2 = 92500000000000 by norm_num]
    exact_mod_cast (show (92500000000000 : ℕ)^71 ≤ 431000^176 by decide +kernel)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level7735.2
  · exact level1729.2
  · exact level7735.1.le
  · exact level1729.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · intro L hL
    exact (square_budget_of_length_and_window n L 2215000000000 13800000 (by omega) (by decide) hL).trans
      (by norm_num [Goldbach.PrimeWheel.squareBudget])
  · exact fun L hL => scaled_common_residual_budget n L (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num)

theorem centered_185e12_to_186e12 {n : ℕ} (hn : 185000000000000 ≤ n)
    (hu : n ≤ 186000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 2226000000000)
    (x := 7735) (y := 1729) (mx := 1451) (my := 531)
    (K := 1041/1000) (Jx := 92617/100000) (Jy := 85916/100000)
    (Sq := 134/10000) (Common := 26/10000)
    (by omega) hu he (by norm_num)
    (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · apply endpoint_logs (T := 186000000000000) (p := 3) (q := 8) (p' := 48) (q' := 119)
      (by norm_num) (by decide) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
    rw [show (186000000000000 : ℝ)/2 = 93000000000000 by norm_num]
    exact_mod_cast (show (93000000000000 : ℕ)^48 ≤ 431000^119 by decide +kernel)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level7735.2
  · exact level1729.2
  · exact level7735.1.le
  · exact level1729.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · intro L hL
    exact (square_budget_of_length_and_window n L 2226000000000 13800000 (by omega) (by decide) hL).trans
      (by norm_num [Goldbach.PrimeWheel.squareBudget])
  · exact fun L hL => scaled_common_residual_budget n L (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num)

theorem centered_186e12_to_190e12 {n : ℕ} (hn : 186000000000000 ≤ n)
    (hu : n ≤ 190000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 2237000000000)
    (x := 7735) (y := 1729) (mx := 1451) (my := 531)
    (K := 103846/100000) (Jx := 92617/100000) (Jy := 85916/100000)
    (Sq := 1118/100000) (Common := 26/10000)
    (by omega) hu he (by norm_num)
    (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · apply endpoint_logs (T := 190000000000000) (p := 3) (q := 8) (p' := 52) (q' := 129)
      (by norm_num) (by decide) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
    rw [show (190000000000000 : ℝ)/2 = 95000000000000 by norm_num]
    exact_mod_cast (show (95000000000000 : ℕ)^52 ≤ 431000^129 by decide +kernel)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level7735.2
  · exact level1729.2
  · exact level7735.1.le
  · exact level1729.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · intro L hL
    exact (square_budget_of_length_and_window_1050 n L 2237000000000 13800000 (by omega) (by decide) hL).trans
      (by norm_num [Goldbach.PrimeWheel.squareBudget])
  · exact fun L hL => scaled_common_residual_budget n L (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num)

theorem centered_190e12_to_1904e11 {n : ℕ} (hn : 190000000000000 ≤ n)
    (hu : n ≤ 190400000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 2281000000000)
    (x := 7735) (y := 1729) (mx := 1451) (my := 531)
    (K := 103816/100000) (Jx := 92617/100000) (Jy := 85916/100000)
    (Sq := 1115/100000) (Common := 26/10000)
    (by omega) hu he (by norm_num)
    (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · apply endpoint_logs (T := 190400000000000) (p := 3) (q := 8) (p' := 131) (q' := 325)
      (by norm_num) (by decide) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
    rw [show (190400000000000 : ℝ)/2 = 95200000000000 by norm_num]
    exact_mod_cast (show (95200000000000 : ℕ)^131 ≤ 431000^325 by decide +kernel)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level7735.2
  · exact level1729.2
  · exact level7735.1.le
  · exact level1729.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · intro L hL
    exact (square_budget_of_length_and_window_1050 n L 2281000000000 13810000 (by omega) (by decide) hL).trans
      (by norm_num [Goldbach.PrimeWheel.squareBudget])
  · exact fun L hL => scaled_common_residual_budget n L (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num)

theorem centered_1904e11_to_1906e11 {n : ℕ} (hn : 190400000000000 ≤ n)
    (hu : n ≤ 190600000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  apply centered_witness_bounded_with_square (m := 2286000000000)
    (x := 7735) (y := 1729) (mx := 1451) (my := 531)
    (K := 103801/100000) (Jx := 92617/100000) (Jy := 85916/100000)
    (Sq := 1115/100000) (Common := 26/10000)
    (by omega) hu he (by norm_num)
    (centered_width_of_nat_power hn (by norm_num1)) (by norm_num)
  · apply endpoint_logs (T := 190600000000000) (p := 3) (q := 8) (p' := 684) (q' := 1697)
      (by norm_num) (by decide) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
    rw [show (190600000000000 : ℝ)/2 = 95300000000000 by norm_num]
    exact_mod_cast (show (95300000000000 : ℕ)^684 ≤ 431000^1697 by decide +kernel)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact level7735.2
  · exact level1729.2
  · exact level7735.1.le
  · exact level1729.1.le
  · norm_num [richertRate,levelError,nearLinearRate,min_def]
  · intro L hL
    exact (square_budget_of_length_and_window_1050 n L 2286000000000 13820000 (by omega) (by decide) hL).trans
      (by norm_num [Goldbach.PrimeWheel.squareBudget])
  · exact fun L hL => scaled_common_residual_budget n L (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num)

end Rung10Extended

theorem centered_92_le_15000000000000 {n : ℕ} (hn : 38950080 ≤ n)
    (hu : n ≤ 15000000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  by_cases h : n ≤ 3000000000000
  · exact centered_92_le_3000000000000 hn h he
  · exact Rung10Extended.centered_between (by omega) hu he

/-- The full manuscript midpoint witness on the joined finite interval. -/
theorem midpoint_92_16_to_15000000000000 {n : ℕ} (he : Even n)
    (hn : 16 ≤ n) (hu : n ≤ 15000000000000) : MidpointWitness n := by
  by_cases hl : n ≤ 3000000000000
  · exact midpoint_92_16_to_3000000000000 he hn hl
  · have hstart : 38950080 ≤ n := by omega
    obtain ⟨a,b,hpair,hcaps,h6,hgap⟩ := centered_92_le_15000000000000 hstart hu he
    have hnt := centered_witness_is_nontrivial hstart hpair hgap
    exact ⟨a,b,hnt.1,hnt.2,hpair,h6,hcaps,hgap⟩

theorem midpoint_92_16_to_21000000000000 {n : ℕ} (he : Even n)
    (hn : 16 ≤ n) (hu : n ≤ 21000000000000) : MidpointWitness n := by
  by_cases hl : n ≤ 15000000000000
  · exact midpoint_92_16_to_15000000000000 he hn hl
  · obtain ⟨a,b,hpair,hcaps,h6,hgap⟩ := Rung10Extended.centered_15e12_to_21e12 (by omega) hu he
    have hnt := centered_witness_is_nontrivial (by omega) hpair hgap
    exact ⟨a,b,hnt.1,hnt.2,hpair,h6,hcaps,hgap⟩

theorem midpoint_92_16_to_26000000000000 {n : ℕ} (he : Even n)
    (hn : 16 ≤ n) (hu : n ≤ 26000000000000) : MidpointWitness n := by
  by_cases hl : n ≤ 21000000000000
  · exact midpoint_92_16_to_21000000000000 he hn hl
  · obtain ⟨a,b,hpair,hcaps,h6,hgap⟩ := Rung10Extended.centered_21e12_to_26e12 (by omega) hu he
    have hnt := centered_witness_is_nontrivial (by omega) hpair hgap
    exact ⟨a,b,hnt.1,hnt.2,hpair,h6,hcaps,hgap⟩

theorem midpoint_92_16_to_41000000000000 {n : ℕ} (he : Even n)
    (hn : 16 ≤ n) (hu : n ≤ 41000000000000) : MidpointWitness n := by
  by_cases h26 : n ≤ 26000000000000
  · exact midpoint_92_16_to_26000000000000 he hn h26
  have hpair :
      ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
        |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
    by_cases h36 : n ≤ 36000000000000
    · exact Rung10Extended.centered_26e12_to_36e12 (by omega) h36 he
    by_cases h40 : n ≤ 40000000000000
    · exact Rung10Extended.centered_36e12_to_40e12 (by omega) h40 he
    · exact Rung10Extended.centered_40e12_to_41e12 (by omega) hu he
  obtain ⟨a,b,hpair,hcaps,h6,hgap⟩ := hpair
  have hnt := centered_witness_is_nontrivial (by omega) hpair hgap
  exact ⟨a,b,hnt.1,hnt.2,hpair,h6,hcaps,hgap⟩

theorem midpoint_92_16_to_74000000000000 {n : ℕ} (he : Even n)
    (hn : 16 ≤ n) (hu : n ≤ 74000000000000) : MidpointWitness n := by
  by_cases h41 : n ≤ 41000000000000
  · exact midpoint_92_16_to_41000000000000 he hn h41
  have hpair :
      ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
        |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
    by_cases h67 : n ≤ 67000000000000
    · exact Rung10Extended.centered_41e12_to_67e12 (by omega) h67 he
    by_cases h73 : n ≤ 73000000000000
    · exact Rung10Extended.centered_67e12_to_73e12 (by omega) h73 he
    · exact Rung10Extended.centered_73e12_to_74e12 (by omega) hu he
  obtain ⟨a,b,hpair,hcaps,h6,hgap⟩ := hpair
  have hnt := centered_witness_is_nontrivial (by omega) hpair hgap
  exact ⟨a,b,hnt.1,hnt.2,hpair,h6,hcaps,hgap⟩

theorem midpoint_92_16_to_186000000000000 {n : ℕ} (he : Even n)
    (hn : 16 ≤ n) (hu : n ≤ 186000000000000) : MidpointWitness n := by
  by_cases h74 : n ≤ 74000000000000
  · exact midpoint_92_16_to_74000000000000 he hn h74
  have hpair :
      ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
        |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
    by_cases h169 : n ≤ 169000000000000
    · exact Rung10Extended.centered_74e12_to_169e12 (by omega) h169 he
    by_cases h184 : n ≤ 184000000000000
    · exact Rung10Extended.centered_169e12_to_184e12 (by omega) h184 he
    by_cases h185 : n ≤ 185000000000000
    · exact Rung10Extended.centered_184e12_to_185e12 (by omega) h185 he
    · exact Rung10Extended.centered_185e12_to_186e12 (by omega) hu he
  obtain ⟨a,b,hpair,hcaps,h6,hgap⟩ := hpair
  have hnt := centered_witness_is_nontrivial (by omega) hpair hgap
  exact ⟨a,b,hnt.1,hnt.2,hpair,h6,hcaps,hgap⟩

theorem midpoint_92_16_to_190600000000000 {n : ℕ} (he : Even n)
    (hn : 16 ≤ n) (hu : n ≤ 190600000000000) : MidpointWitness n := by
  by_cases h186 : n ≤ 186000000000000
  · exact midpoint_92_16_to_186000000000000 he hn h186
  have hpair :
      ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 ∧
        |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
    by_cases h190 : n ≤ 190000000000000
    · exact Rung10Extended.centered_186e12_to_190e12 (by omega) h190 he
    by_cases h1904 : n ≤ 190400000000000
    · exact Rung10Extended.centered_190e12_to_1904e11 (by omega) h1904 he
    · exact Rung10Extended.centered_1904e11_to_1906e11 (by omega) hu he
  obtain ⟨a,b,hpair,hcaps,h6,hgap⟩ := hpair
  have hnt := centered_witness_is_nontrivial (by omega) hpair hgap
  exact ⟨a,b,hnt.1,hnt.2,hpair,h6,hcaps,hgap⟩

end Goldbach.MidpointSift
