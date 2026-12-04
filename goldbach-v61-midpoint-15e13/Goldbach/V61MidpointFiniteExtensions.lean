import Goldbach.V61MidpointRungs67

noncomputable section
open scoped BigOperators

namespace Goldbach.MidpointSift
open ArithmeticSupports SelbergCounting SourcePower ProductCRT LogGridDP LogGridDP.Rung0

/-- A checked reciprocal-prime sum and a uniform linear remainder give the
normalized common-prime debit. -/
theorem common_debit_of_reciprocals {N L : ℕ} {P Q : Finset ℕ} {W : ℕ → ℝ}
    {R E : ℝ} {count : ℕ}
    (hcost : ∀ q ∈ Q, cappedPrimePowerBound N P L q 1 (W q) /
      ((L : ℝ) * goldbachDensity N P) ≤ 1/(q : ℝ) + E)
    (hrecip : (∑ q ∈ Q, 1/(q : ℝ)) ≤ R) (hcard : Q.card ≤ count) (hE : 0 ≤ E) :
    (∑ q ∈ Q, cappedPrimePowerBound N P L q 1 (W q)) /
      ((L : ℝ) * goldbachDensity N P) ≤ R + count * E := by
  rw [Finset.sum_div]
  have h := Finset.sum_le_sum hcost
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
  exact h.trans (add_le_add hrecip
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hE))

/-- Combine the verified small-prime table with a uniform upper bound on
all square deletions above its last row. -/
theorem sum_le_table_and_tail {Q table : Finset ℕ} {term cost : ℕ → ℝ}
    {cut top : ℕ} {B E : ℝ}
    (hsmall : ∀ q ∈ Q, q < cut → q ∈ table ∧ term q ≤ cost q)
    (hcost : ∀ q ∈ table, 0 ≤ cost q) (hB : (∑ q ∈ table, cost q) ≤ B)
    (hlarge : ∀ q ∈ Q, cut ≤ q → q < top ∧ term q ≤ E) (hE : 0 ≤ E) :
    (∑ q ∈ Q, term q) ≤ B + ((top - cut : ℕ) : ℝ) * E := by
  classical
  let low := Q.filter (· < cut)
  let high := Q.filter (fun q => ¬ q < cut)
  have hlo : low ⊆ table := fun q hq =>
    let h := Finset.mem_filter.mp hq
    (hsmall q h.1 h.2).1
  have hlow : (∑ q ∈ low, term q) ≤ B := by
    have h := Finset.sum_le_sum (s := low) (f := term) (g := cost) (by
      intro q hq
      have hm := Finset.mem_filter.mp hq
      exact (hsmall q hm.1 hm.2).2)
    exact h.trans ((Finset.sum_le_sum_of_subset_of_nonneg hlo (fun q hq _ => hcost q hq)).trans hB)
  have htail : high ⊆ Finset.Ico cut top := by
    intro q hq
    have hm := Finset.mem_filter.mp hq
    have hqcut := Nat.le_of_not_gt hm.2
    exact Finset.mem_Ico.mpr ⟨hqcut, (hlarge q hm.1 hqcut).1⟩
  have hcard : high.card ≤ top - cut := by
    simpa using Finset.card_le_card htail
  have hhigh : (∑ q ∈ high, term q) ≤ ((top - cut : ℕ) : ℝ) * E := by
    have hs := Finset.sum_le_sum (s := high) (f := term) (g := fun _ => E) (by
      intro q hq
      have hm := Finset.mem_filter.mp hq
      exact (hlarge q hm.1 (Nat.le_of_not_gt hm.2)).2)
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hE)
  have hs := Finset.sum_filter_add_sum_filter_not Q (· < cut) term
  change (∑ q ∈ low, term q) + (∑ q ∈ high, term q) = (∑ q ∈ Q, term q) at hs
  rw [← hs]
  exact add_le_add hlow hhigh

theorem product_debit_of_normalized_parts (N r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    (hw : ∀ t < L, 1*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-1*(6*t+r))
    {S C : ℝ}
    (hs : (∑ q ∈ (squarePrimeWindow N P).filter (fun q => ¬ q ∣ N),
        2 * cappedPrimePowerBound N P L q 2 1) / ((L : ℝ) * goldbachDensity N P) ≤ S)
    (hc : (∑ q ∈ commonPrimeWindow N 1 P, cappedPrimePowerBound N P L q 1 1) /
      ((L : ℝ) * goldbachDensity N P) ≤ C) :
    (∑ t ∈ survivorSet (Finset.range L) P (productBad N 1 6 r),
      productSquarePenalty (deletionPrimeWindow N P) (6*t+r) (N-1*(6*t+r))) /
      ((L : ℝ) * goldbachDensity N P) ≤ S + C := by
  have hd : (0 : ℝ) ≤ (L : ℝ) * goldbachDensity N P :=
    mul_nonneg (Nat.cast_nonneg L) (goldbachDensity_pos N (fun p hp => (hP p hp).2)).le
  have hQ : ∀ p ∈ deletionPrimeWindow N P, p.Prime ∧ 5 ≤ p :=
    fun p hp => ⟨(mem_deletionPrimeWindow.mp hp).2.1,(mem_deletionPrimeWindow.mp hp).2.2.1⟩
  have h := phase_product_penalty_sum_bound N 1 6 r L (by decide)
    hP (fun _ => 1) (fun _ => 1) (by simp) (by simp)
    (fun p _ => Nat.coprime_one_left p)
    (fun p hp => six_coprime_prime (hQ p hp).1 (hQ p hp).2)
    (fun p _ => Nat.coprime_one_left p)
    (fun p hp => six_coprime_prime (hP p hp).1 (hP p hp).2)
    hw ha hb
  apply (div_le_div_of_nonneg_right h hd).trans
  apply (div_le_div_of_nonneg_right
    (phaseProductBudget_le_previous N 1 6 r L P (fun _ => 1) (fun _ => 1)) hd).trans
  rw [localizedProductBudget, add_div]
  exact add_le_add hs hc

theorem square_cost_of_cut_length {N L q cut len : ℕ} {P : Finset ℕ} {d E W : ℝ}
    (hP : ∀ p ∈ P, 5 ≤ p) (hd : 0 < d) (hdens : d ≤ goldbachDensity N P)
    (hlen : 0 < len) (hL : len ≤ L) (hcut : 0 < cut) (hq : cut ≤ q)
    (hE : 2 * (1/(cut : ℝ)^2 + 1/(len : ℝ))/d ≤ E) :
    2 * cappedPrimePowerBound N P L q 2 W / ((L : ℝ)*goldbachDensity N P) ≤ E := by
  have hqpos := hcut.trans_le hq
  have hLpos := hlen.trans_le hL
  have hpow : (cut : ℝ)^2 ≤ ((q^2 : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg cut) (by exact_mod_cast hq) 2
  have hpowpos : (0 : ℝ) < (cut : ℝ)^2 := by positivity
  have hqi := one_div_le_one_div_of_le hpowpos hpow
  have hLi : (1 : ℝ)/(L : ℝ) ≤ 1/(len : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hlen) (by exact_mod_cast hL)
  let base := 1/(cut : ℝ)^2 + 1/(len : ℝ)
  have hbase : 0 ≤ base := by dsimp [base]; positivity
  have hmain := (capped_bare_normalized N L q 2 hP hLpos hqpos W).trans
    (div_le_div_of_nonneg_right (add_le_add hqi hLi) (lt_of_lt_of_le hd hdens).le)
  have hmain' := hmain.trans (div_le_div_of_nonneg_left hbase hd hdens)
  rw [mul_div_assoc]
  calc
    _ ≤ 2 * (base / d) := mul_le_mul_of_nonneg_left hmain' (by norm_num)
    _ = 2 * base / d := (mul_div_assoc _ _ _).symm
    _ ≤ E := hE

theorem log_le_mul_of_nat_powers {x u : ℝ} (hx : 0 < x) {p q : ℕ} (hp : 0 < p)
    (h : x ^ p ≤ u ^ q) (_hu : 0 < u) :
    Real.log x ≤ ((q : ℝ) / p) * Real.log u := by
  have hh := Real.log_le_log (pow_pos hx _) h
  rw [Real.log_pow, Real.log_pow] at hh
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  calc
    Real.log x ≤ ((q : ℝ) * Real.log u) / p :=
      (le_div_iff₀ hp').mpr (by simpa only [mul_comm] using hh)
    _ = ((q : ℝ) / p) * Real.log u := by ring

/-- The endpoint inequalities control both individual factor caps and the
joint cap over every complementary pair in the interval. -/
theorem source_caps_of_endpoint {T A K : ℝ} {a b : ℕ}
    (hT : 0 < T) (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hs : (a : ℝ) + b ≤ T)
    (hc : Real.log T ≤ (4-K)*A) (ht : 2*Real.log (T/2) ≤ (6-K)*A) :
    K ≤ 6 - (Real.log (a : ℝ) + Real.log (b : ℝ))/A ∧
    K ≤ 4 - Real.log (a : ℝ)/A ∧ K ≤ 4 - Real.log (b : ℝ)/A := by
  have har : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hb
  have hl := Real.log_le_log har (show (a : ℝ) ≤ T by linarith)
  have hr := Real.log_le_log hbr (show (b : ℝ) ≤ T by linarith)
  have hp : (a : ℝ) * b ≤ (T/2)^2 := by
    nlinarith only [sq_nonneg ((a : ℝ)-b), mul_nonneg (sub_nonneg.mpr hs)
      (show (0 : ℝ) ≤ T + ((a : ℝ)+b) by positivity)]
  have hp' := Real.log_le_log (mul_pos har hbr) hp
  rw [Real.log_mul har.ne' hbr.ne', Real.log_pow] at hp'
  norm_num only [Nat.cast_ofNat] at hp'
  constructor
  · have hdiv : (Real.log (a : ℝ) + Real.log (b : ℝ))/A ≤ 6-K :=
      (div_le_iff₀ hA).mpr (hp'.trans ht)
    linarith only [hdiv]
  · constructor
    · have hdiv : Real.log (a : ℝ)/A ≤ 4-K := (div_le_iff₀ hA).mpr (hl.trans hc)
      linarith only [hdiv]
    · have hdiv : Real.log (b : ℝ)/A ≤ 4-K := (div_le_iff₀ hA).mpr (hr.trans hc)
      linarith only [hdiv]

end Goldbach.MidpointSift
