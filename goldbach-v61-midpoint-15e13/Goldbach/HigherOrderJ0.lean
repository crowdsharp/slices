import Goldbach.RelaxedJ0Denominator

/-! Global inclusive J0 cofactors in the higher-order finite relaxation.
All repeated-prime errors remain governed by the proved square correction. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem missingPrimes_valid (P : Finset ℕ) (W : ℝ) :
    ∀ q ∈ missingPrimes P W, q.Prime ∧ 5 ≤ q := by
  intro q hq
  have h := mem_roughPrimes.mp (Finset.mem_sdiff.mp hq).1
  exact ⟨h.2.2,h.2.1⟩

theorem removalProduct_pos {P d : Finset ℕ} {W : ℝ}
    (hd : d ⊆ missingPrimes P W) : 0 < primeProduct d :=
  primeProduct_pos (fun p hp => (missingPrimes_valid P W p (hd hp)).1)

theorem J0Inclusive_eq_zero_of_lt_one {W : ℝ} (hW : W < 1) : J0Inclusive W = 0 := by
  have hf : ⌊W⌋₊ = 0 := Nat.floor_eq_zero.mpr hW
  simp [J0Inclusive,hf]

theorem J_eq_zero_of_lt_one {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : W < 1) : J P W = 0 := by
  rw [J, ← supportSum_eq_divisorSum (fun p hp => (hP p hp).1)]
  exact LogDP.supportSum_eq_zero_of_lt_one (fun p hp => by have := (hP p hp).2; omega) _ hW

/-- The completed support also covers every smaller cofactor cutoff. -/
theorem J_union_missing_cofactor {P d : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 0 ≤ W)
    (hd : d ⊆ missingPrimes P W) :
    J (P ∪ missingPrimes P W) (W/(primeProduct d : ℝ)) =
      J0Inclusive (W/(primeProduct d : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ primeProduct d := by exact_mod_cast removalProduct_pos hd
  have hc := div_le_self hW hd1
  apply J_eq_J0Inclusive_of_cover (missingPrimes_union_valid hP W)
    (div_nonneg hW (by linarith))
  intro p hp h5 hpW
  by_cases hm : p ∈ P
  · exact Finset.mem_union_left _ hm
  · exact Finset.mem_union_right _ ((mem_missingPrimes hW).mpr ⟨hp,h5,hpW.trans hc,hm⟩)

def higherJ0Sum (P : Finset ℕ) (W : ℝ) : ℝ :=
  ∑ d ∈ (missingPrimes P W).powerset, (-1 : ℝ)^d.card *
    (∏ p ∈ d, LogDP.jWeight p) * J0Inclusive (W/(primeProduct d : ℝ))

def activeRemovalSupports (P : Finset ℕ) (W : ℝ) : Finset (Finset ℕ) :=
  (missingPrimes P W).powerset.filter (fun d => (primeProduct d : ℝ) ≤ W)

def firstOrderJ0Sum (P : Finset ℕ) (W : ℝ) : ℝ :=
  J0Inclusive W - ∑ p ∈ missingPrimes P W, LogDP.jWeight p*J0Inclusive (W/p)

theorem higherJ0Sum_eq_unrestrictedIE {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 0 ≤ W) :
    higherJ0Sum P W = LogDP.unrestrictedIE (P ∪ missingPrimes P W)
      (missingPrimes P W) LogDP.jWeight W := by
  unfold higherJ0Sum LogDP.unrestrictedIE
  apply Finset.sum_congr rfl
  intro d hd
  have he := J_union_missing_cofactor hP hW (Finset.mem_powerset.mp hd)
  rw [← he]
  simp only [LogDP.jWeight, J,
    supportSum_eq_divisorSum (fun p hp => (missingPrimes_union_valid hP W p hp).1),
    primeProduct, Nat.cast_prod]
  rfl

theorem higherJ0Sum_eq_active (P : Finset ℕ) (W : ℝ) :
    higherJ0Sum P W = ∑ d ∈ activeRemovalSupports P W, (-1 : ℝ)^d.card *
      (∏ p ∈ d, LogDP.jWeight p) * J0Inclusive (W/(primeProduct d : ℝ)) := by
  unfold higherJ0Sum activeRemovalSupports
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hc : (primeProduct d : ℝ) ≤ W
  · rw [if_pos hc]
  · rw [if_neg hc, J0Inclusive_eq_zero_of_lt_one]
    · ring
    · have hd0 : (0 : ℝ) < primeProduct d := by exact_mod_cast removalProduct_pos (Finset.mem_powerset.mp hd)
      exact (div_lt_one hd0).mpr (lt_of_not_ge hc)

theorem activeRemovalSupports_cofactor_ge_one {P d : Finset ℕ} {W : ℝ}
    (hd : d ∈ activeRemovalSupports P W) : 1 ≤ W/(primeProduct d : ℝ) := by
  obtain ⟨hd,hcut⟩ := Finset.mem_filter.mp hd
  have hd0 : (0 : ℝ) < primeProduct d := by exact_mod_cast removalProduct_pos (Finset.mem_powerset.mp hd)
  exact (one_le_div hd0).mpr hcut

theorem activeRemovalSupports_card_le {P d : Finset ℕ} {W z : ℝ} {R : ℕ}
    (hd : d ∈ activeRemovalSupports P W) (hz : 1 ≤ z)
    (hmissing : ∀ p ∈ missingPrimes P W, z ≤ (p : ℝ)) (hcut : W < z^(R+1)) :
    d.card ≤ R := by
  obtain ⟨hd,hW⟩ := Finset.mem_filter.mp hd
  have hsub := Finset.mem_powerset.mp hd
  have hp : z^d.card ≤ (primeProduct d : ℝ) := by
    simp only [primeProduct, Nat.cast_prod]
    calc
      z^d.card = ∏ p ∈ d, z := by simp
      _ ≤ ∏ p ∈ d, (p : ℝ) := Finset.prod_le_prod (fun _ _ => by linarith)
        (fun p hp => hmissing p (hsub hp))
  by_contra hcard
  have hpow := pow_le_pow_right₀ hz (show R+1 ≤ d.card by omega)
  linarith

theorem higherJ0Sum_depth {P : Finset ℕ} {W z : ℝ} {R : ℕ}
    (hz : 1 ≤ z) (hmissing : ∀ p ∈ missingPrimes P W, z ≤ (p : ℝ))
    (hcut : W < z^(R+1)) :
    higherJ0Sum P W =
      ∑ d ∈ (activeRemovalSupports P W).filter (fun d => d.card ≤ R),
        (-1 : ℝ)^d.card * (∏ p ∈ d, LogDP.jWeight p)*J0Inclusive (W/(primeProduct d : ℝ)) := by
  rw [higherJ0Sum_eq_active]
  congr 1
  symm
  exact Finset.filter_eq_self.mpr (fun d hd => activeRemovalSupports_card_le hd hz hmissing hcut)

/-- No overlap correction is subtracted strictly below the fourth power. -/
theorem higherJ0Sum_le_J_below_fourth {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W z : ℝ} (hW : 0 ≤ W) (hz : 1 ≤ z)
    (hmissing : ∀ p ∈ missingPrimes P W, z ≤ (p : ℝ)) (hcut : W < z^4) :
    higherJ0Sum P W ≤ J P W := by
  rw [higherJ0Sum_eq_unrestrictedIE hP hW]
  have hU := missingPrimes_union_valid hP W
  have h := LogDP.unrestrictedIE_lower_below_fourth (P := P ∪ missingPrimes P W)
    (B := missingPrimes P W) (h := LogDP.jWeight) Finset.subset_union_right
    (fun p hp => by have := (hU p hp).2; omega) hz hmissing hcut
    (fun p hp => LogDP.jWeight_nonneg (by have := (hU p hp).2; omega))
  rw [Finset.union_sdiff_cancel_right (missingPrimes_disjoint P W),
    supportSum_eq_divisorSum (fun p hp => (hP p hp).1)] at h
  exact h

/-- Exact repeated-prime correction in the range used by the uncorrected
higher-order branch. This also permits evaluation without enumerating subsets. -/
theorem higherJ0Sum_square_formula {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W z : ℝ} (hW : 0 ≤ W) (hz : 1 ≤ z)
    (hmissing : ∀ p ∈ missingPrimes P W, z ≤ (p : ℝ)) (hcut : W < z^4) :
    higherJ0Sum P W = J P W -
      ∑ p ∈ missingPrimes P W, (LogDP.jWeight p)^2*J P (W/(p : ℝ)^2) := by
  rw [higherJ0Sum_eq_unrestrictedIE hP hW]
  have h := LogDP.unrestrictedIE_below_fourth (P := P ∪ missingPrimes P W)
    (B := missingPrimes P W) Finset.subset_union_right
    (fun p hp => by have := (missingPrimes_union_valid hP W p hp).2; omega)
    hz hmissing hcut LogDP.jWeight
  rw [Finset.union_sdiff_cancel_right (missingPrimes_disjoint P W)] at h
  simpa only [supportSum_eq_divisorSum (fun p hp => (hP p hp).1), J, LogDP.jWeight] using h

/-- For all levels the normalized overlap error is explicitly bounded. -/
theorem higherJ0Sum_normalized_error {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 0 ≤ W) {z : ℕ} (hz : 8 ≤ z)
    (hmissing : ∀ p ∈ missingPrimes P W, z ≤ p) :
    |LogDP.normalizedJ P W-LogDP.sieveDensity P*higherJ0Sum P W| ≤ 4/((z : ℝ)-7) := by
  rw [higherJ0Sum_eq_unrestrictedIE hP hW]
  have h := LogDP.normalized_overlap_rational (P := P ∪ missingPrimes P W)
    (B := missingPrimes P W) Finset.subset_union_right
    (fun p hp => by have := (missingPrimes_union_valid hP W p hp).2; omega)
    hz hmissing hW
  simpa only [Finset.union_sdiff_cancel_right (missingPrimes_disjoint P W)] using h

theorem activeRemovalSupports_low_layers (P : Finset ℕ) {W : ℝ} (hW : 1 ≤ W) :
    (activeRemovalSupports P W).filter (fun d => d.card ≤ 1) =
      (missingPrimes P W).powerset.filter (fun d => d.card ≤ 1) := by
  ext d
  simp only [activeRemovalSupports, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hd,_⟩,hc⟩
    exact ⟨hd,hc⟩
  · intro hd
    refine ⟨⟨hd.1,?_⟩,hd.2⟩
    have hl : d ∈ insert ∅ ((missingPrimes P W).image (fun p => {p})) := by
      rw [← LogDP.powerset_le_one]
      exact Finset.mem_filter.mpr hd
    rcases Finset.mem_insert.mp hl with rfl | hm
    · simpa [primeProduct] using hW
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
      simpa [primeProduct] using ((mem_missingPrimes (by linarith : 0 ≤ W)).mp hp).2.2.1

theorem firstOrderJ0Sum_eq_low_layers (P : Finset ℕ) (W : ℝ) :
    firstOrderJ0Sum P W =
      ∑ d ∈ (missingPrimes P W).powerset.filter (fun d => d.card ≤ 1),
        (-1 : ℝ)^d.card*(∏ p ∈ d, LogDP.jWeight p)*J0Inclusive (W/(primeProduct d : ℝ)) := by
  rw [LogDP.powerset_le_one, Finset.sum_insert (by simp), Finset.sum_image]
  · simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one,
      Finset.prod_empty, Finset.prod_singleton, primeProduct, Nat.cast_one,
      Nat.cast_prod, div_one, one_mul, neg_one_mul, neg_mul, Finset.sum_neg_distrib]
    rfl
  · intro a _ b _ hab
    simpa only [Finset.singleton_inj] using hab

/-- Below z^3, the second-order relaxation adds a nonnegative pair layer
to the first-order expression. No subset enumeration is needed. -/
theorem higherJ0Sum_depth_two {P : Finset ℕ} {W z : ℝ}
    (hW : 1 ≤ W) (hz : 1 ≤ z)
    (hmissing : ∀ p ∈ missingPrimes P W, z ≤ (p : ℝ)) (hcut : W < z^3) :
    higherJ0Sum P W = firstOrderJ0Sum P W +
      ∑ d ∈ (activeRemovalSupports P W).filter (fun d => d.card = 2),
        (∏ p ∈ d, LogDP.jWeight p)*J0Inclusive (W/(primeProduct d : ℝ)) := by
  rw [higherJ0Sum_eq_active]
  rw [← Finset.sum_filter_add_sum_filter_not (activeRemovalSupports P W) (fun d => d.card ≤ 1)]
  rw [activeRemovalSupports_low_layers P hW, ← firstOrderJ0Sum_eq_low_layers]
  congr 1
  have he : (activeRemovalSupports P W).filter (fun d => ¬ d.card ≤ 1) =
      (activeRemovalSupports P W).filter (fun d => d.card = 2) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd,hc⟩
      have h2 := activeRemovalSupports_card_le (R := 2) hd hz hmissing hcut
      exact ⟨hd,by omega⟩
    · rintro ⟨hd,hc⟩
      exact ⟨hd,by omega⟩
  rw [he]
  apply Finset.sum_congr rfl
  intro d hd
  rw [(Finset.mem_filter.mp hd).2]
  ring

/-- Any one feasible pair supplies a certified improvement over the
first-order expression in the two-layer range. -/
theorem higherJ0Sum_ge_first_order_pair {P : Finset ℕ} {W z : ℝ}
    (hW : 1 ≤ W) (hz : 1 ≤ z)
    (hmissing : ∀ p ∈ missingPrimes P W, z ≤ (p : ℝ)) (hcut : W < z^3)
    {p q : ℕ} (hp : p ∈ missingPrimes P W) (hq : q ∈ missingPrimes P W)
    (hpq : p ≠ q) (hprod : (p : ℝ)*q ≤ W) :
    firstOrderJ0Sum P W + LogDP.jWeight p*LogDP.jWeight q*J0Inclusive (W/((p : ℝ)*q)) ≤
      higherJ0Sum P W := by
  rw [higherJ0Sum_depth_two hW hz hmissing hcut]
  apply add_le_add_left
  have hpair : ({p,q} : Finset ℕ) ∈ (activeRemovalSupports P W).filter (fun d => d.card = 2) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩,?_⟩
    · intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact hp
      · have hnq : n = q := Finset.mem_singleton.mp hn
        simpa only [hnq] using hq
    · simpa [primeProduct,hpq] using hprod
    · simp [hpq]
  have h := Finset.single_le_sum
    (f := fun d => (∏ p ∈ d, LogDP.jWeight p)*J0Inclusive (W/(primeProduct d : ℝ)))
    (fun d hd => mul_nonneg (Finset.prod_nonneg (fun p hp => LogDP.jWeight_nonneg (by
      have h5 := (missingPrimes_valid P W p
        (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1 hp)).2
      omega))) (J0Inclusive_nonneg _)) hpair
  simpa [primeProduct,hpq] using h

end ArithmeticSupports
end Goldbach
