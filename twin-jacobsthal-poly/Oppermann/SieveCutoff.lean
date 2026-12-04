import Oppermann.GammaCancellation
import Oppermann.IntervalRemainders
import Oppermann.SieveDomain

/-! Error-function monotonicity and the cutoff change used in Proposition 4.4. -/
namespace Oppermann
open scoped BigOperators

theorem sieveH_antitone_upto_three {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 3) :
    sieveH t ≤ sieveH s := by
  have htpos := hs.trans_le hst
  have hs3 := hst.trans ht
  have he : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  have he2 : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
  unfold sieveH
  rw [if_pos ht, if_pos hs3]
  split_ifs with ht1 ht2 hs1 hs2
  all_goals first
    | (exfalso; linarith)
    | exact le_rfl
    | exact div_le_div_of_nonneg_left he2.le hs hst
    | exact he
    | (apply (le_div_iff₀ hs).mpr; nlinarith)
    | (have hte : Real.exp (-t) ≤ Real.exp (-2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
       first | exact hte | (apply (le_div_iff₀ hs).mpr; nlinarith))

theorem sieveH_three : sieveH 3 = Real.exp (-3 : ℝ) := by norm_num [sieveH]

theorem sieveH_tail_le_three {t : ℝ} (ht : 3 ≤ t) : sieveH t ≤ sieveH 3 := by
  by_cases heq : t = 3
  · subst t; exact le_rfl
  have ht3 : 3 < t := lt_of_le_of_ne ht (Ne.symm heq)
  rw [sieveH_three]
  unfold sieveH
  rw [if_neg (by linarith : ¬t ≤ 1), if_neg (by linarith : ¬t ≤ 2), if_neg (by linarith : ¬t ≤ 3)]
  calc
    3 * Real.exp (-t) / t ≤ Real.exp (-t) := by
      apply (div_le_iff₀ (by linarith : 0 < t)).mpr
      nlinarith [Real.exp_pos (-t)]
    _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)

theorem sieveH_antitone : AntitoneOn sieveH (Set.Ioi 0) := by
  intro s hs t _ hst
  by_cases ht3 : t ≤ 3
  · exact sieveH_antitone_upto_three hs hst ht3
  by_cases hs3 : s ≤ 3
  · exact (sieveH_tail_le_three (by linarith)).trans (sieveH_antitone_upto_three hs hs3 le_rfl)
  have hspos : 0 < s := hs
  unfold sieveH
  rw [if_neg (by linarith : ¬t ≤ 1), if_neg (by linarith : ¬t ≤ 2), if_neg ht3,
    if_neg (by linarith : ¬s ≤ 1), if_neg (by linarith : ¬s ≤ 2), if_neg hs3]
  exact div_le_div₀ (by positivity) (by nlinarith [Real.exp_le_exp.mpr (show -t ≤ -s by linarith)])
    hspos hst

theorem scaled_sieveH_small {s : ℝ} (hs : s ≤ 1) :
    Real.exp 2 * sieveH s = 1/s := by
  rw [sieveH, if_pos hs, Real.exp_neg]
  rw [← mul_div_assoc, mul_inv_cancel₀ (Real.exp_ne_zero 2)]

theorem primeWindow_mono_upper {z u v : ℝ} (huv : u ≤ v) :
    primeWindow z u ⊆ primeWindow z v := by
  intro p hp
  obtain ⟨hprime,hlo,hhi⟩ := mem_primeWindow.mp hp
  exact mem_primeWindow.mpr ⟨hprime,hlo,hhi.trans_le huv⟩

theorem siftedSet_antitone_cutoff {A : Finset ℕ} {u z : ℝ} (huz : u ≤ z) :
    siftedSet A z ⊆ siftedSet A u := by
  classical
  intro a ha
  obtain ⟨haA,hs⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨haA, fun p hp hpu => hs p hp (hpu.trans_le huz)⟩

theorem sieveProduct_dvd_of_le {u z : ℝ} (huz : u ≤ z) : sieveProduct u ∣ sieveProduct z := by
  exact Finset.prod_dvd_prod_of_subset _ _ _ (primeWindow_mono_upper huz)

theorem remainderDivisors_mono_cutoff {u z L : ℝ} (huz : u ≤ z) :
    remainderDivisors u L ⊆ remainderDivisors z L := by
  intro d hd
  obtain ⟨hdv,hdL⟩ := mem_remainderDivisors.mp hd
  exact mem_remainderDivisors.mpr ⟨hdv.trans (sieveProduct_dvd_of_le huz),hdL⟩

theorem sieveRemainder_sum_mono_cutoff {A : Finset ℕ} {p : ℕ} {u z L : ℝ} (huz : u ≤ z) :
    (∑ d ∈ remainderDivisors u L, |sieveRemainder A p d|) ≤
      ∑ d ∈ remainderDivisors z L, |sieveRemainder A p d| := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (remainderDivisors_mono_cutoff huz)
    (fun _ _ _ => abs_nonneg _)

theorem prime_coprime_sieveProduct {p : ℕ} (hp : p.Prime) {z : ℝ} (hzp : z ≤ p) :
    Nat.Coprime p (sieveProduct z) := by
  rw [sieveProduct, Nat.coprime_prod_right_iff]
  intro q hq
  obtain ⟨hqprime,_,hqz⟩ := mem_primeWindow.mp hq
  apply (Nat.coprime_primes hp hqprime).mpr
  intro heq
  subst q
  exact (not_lt_of_ge hzp) hqz

theorem divisibleSet_nested_of_coprime {A : Finset ℕ} {p d : ℕ} (hpd : Nat.Coprime p d) :
    divisibleSet (divisibleSet A p) d = divisibleSet A (p*d) := by
  ext a
  simp only [divisibleSet, Finset.mem_filter]
  constructor
  · rintro ⟨⟨ha,hp⟩,hd⟩
    exact ⟨ha,hpd.mul_dvd_of_dvd_of_dvd hp hd⟩
  · rintro ⟨ha,hpd⟩
    exact ⟨⟨ha,(dvd_mul_right p d).trans hpd⟩,(dvd_mul_left d p).trans hpd⟩

noncomputable def basicRemainder (B : Finset ℕ) (d : ℕ) : ℝ :=
  (divisibleSet B d).card - (B.card : ℝ) / d

theorem basicRemainder_divisibleSet {A : Finset ℕ} {p d : ℕ} {z L : ℝ}
    (hp : p.Prime) (hzp : z ≤ p) (hd : d ∈ remainderDivisors z L) :
    basicRemainder (divisibleSet A p) d = sieveRemainder A p d := by
  have hpd := (prime_coprime_sieveProduct hp hzp).of_dvd_right (mem_remainderDivisors.mp hd).1
  simp only [basicRemainder, sieveRemainder, divisibleSet_nested_of_coprime hpd]

noncomputable def mertensCorrection (u : ℝ) : ℝ := 1 + 1 / (2 * (Real.log u)^2)

theorem mertensCorrection_pos (u : ℝ) : 0 < mertensCorrection u := by
  dsimp [mertensCorrection]
  positivity

theorem mertensCorrection_antitone {t u : ℝ} (ht : 1 < t) (htu : t ≤ u) :
    mertensCorrection u ≤ mertensCorrection t := by
  have htlog := Real.log_pos ht
  have hlog := Real.log_le_log (by linarith : 0 < t) htu
  have hpow : (Real.log t)^2 ≤ (Real.log u)^2 := pow_le_pow_left₀ htlog.le hlog 2
  have hd : 0 < 2*(Real.log t)^2 := by positivity
  have he := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hd
    (show 2*(Real.log t)^2 ≤ 2*(Real.log u)^2 by linarith)
  exact add_le_add_left he 1

noncomputable def upperKernel (c D z : ℝ) : ℝ :=
  1 / Real.log z * (2 / (Real.log D / Real.log z) +
    c * Real.exp 2 * sieveH (Real.log D / Real.log z))

theorem upperKernel_nonneg {c D z : ℝ} (hc : 0 ≤ c) (hD : 1 < D) (hz : 1 < z) :
    0 ≤ upperKernel c D z := by
  have hzlog := Real.log_pos hz
  have hs := div_pos (Real.log_pos hD) hzlog
  have hh := (sieveH_pos hs).le
  dsimp [upperKernel]
  positivity

/-- The smaller-cutoff expression is exactly the same kernel when D <= z. -/
theorem upperKernel_small {c D z : ℝ} (hD : 1 < D) (hz : 1 < z) (hDz : D ≤ z) :
    upperKernel c D z = (2+c) / Real.log D := by
  have hdl := Real.log_pos hD
  have hzl := Real.log_pos hz
  have hs : Real.log D / Real.log z ≤ 1 := (div_le_one hzl).mpr
    (Real.log_le_log (by linarith) hDz)
  unfold upperKernel
  rw [mul_assoc c (Real.exp 2), scaled_sieveH_small hs]
  field_simp
  ring

theorem upperKernel_min {c D z : ℝ} (hD : 1 < D) (hz : 1 < z) :
    upperKernel c D (min z D) = upperKernel c D z := by
  by_cases hzD : z ≤ D
  · rw [min_eq_left hzD]
  · rw [min_eq_right (le_of_not_ge hzD), upperKernel_small hD hD le_rfl,
      upperKernel_small hD hz (le_of_not_ge hzD)]

/-- The effective cutoff always lies in the published 1 <= s <= 3 range. -/
theorem effective_sieve_ratio_domain {D z : ℝ} (hD : 1 < D) (hz : 1 < z)
    (hcap : Real.log D / Real.log z ≤ 3) :
    1 ≤ Real.log D / Real.log (min z D) ∧ Real.log D / Real.log (min z D) ≤ 3 := by
  by_cases hzD : z ≤ D
  · rw [min_eq_left hzD]
    exact ⟨(one_le_div (Real.log_pos hz)).mpr (Real.log_le_log (by linarith) hzD), hcap⟩
  · rw [min_eq_right (le_of_not_ge hzD), div_self (Real.log_pos hD).ne']
    norm_num

noncomputable def sieveDensity (u : ℝ) : ℝ :=
  ∏ p ∈ primeWindow 0 u, (1 - 1 / (p : ℝ))

/-- The instantiated closed-form upper-sieve input before gamma cancellation.
Non-strict form deliberately includes empty finite sets. -/
def RawUpperSieveBound (B : Finset ℕ) (u D L γ ε C : ℝ) : Prop :=
  ((siftedSet B u).card : ℝ) ≤ (B.card : ℝ) * sieveDensity u *
    (2 * Real.exp γ / (Real.log D / Real.log u) +
      ε*C*Real.exp 2*sieveH (Real.log D / Real.log u)) +
    ∑ d ∈ remainderDivisors u L, |basicRemainder B d|

def MertensUpperAt (γ u : ℝ) : Prop :=
  sieveDensity u < Real.exp (-γ) / Real.log u * mertensCorrection u

/-- Cutoff extension from the original upper-sieve and Mertens inputs at min(z,D).
This is a non-strict local bound, valid even when B is empty. -/
theorem cutoff_upper_from_raw {B : Finset ℕ} {z D T L γ ε C : ℝ}
    (hT : 1 < T) (hTz : T ≤ z) (hTD : T ≤ D) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hV : MertensUpperAt γ (min z D))
    (hraw : RawUpperSieveBound B (min z D) D L γ ε C) :
    ((siftedSet B z).card : ℝ) ≤ (B.card : ℝ) * mertensCorrection T *
      upperKernel (Real.exp (-γ)*ε*C) D z +
      ∑ d ∈ remainderDivisors z L, |basicRemainder B d| := by
  have hmin : T ≤ min z D := le_min hTz hTD
  have hu : 1 < min z D := hT.trans_le hmin
  have hD : 1 < D := hT.trans_le hTD
  have hz : 1 < z := hT.trans_le hTz
  have hs : 0 < Real.log D / Real.log (min z D) := div_pos (Real.log_pos hD) (Real.log_pos hu)
  have hcancel := gamma_cancellation_upper (γ := γ) (ε := ε) (C := C)
    (s := Real.log D / Real.log (min z D)) hs hε hC rfl hV
  have hmul := mul_le_mul_of_nonneg_left hcancel.le (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)
  have hcard : ((siftedSet B z).card : ℝ) ≤ (siftedSet B (min z D)).card := by
    exact_mod_cast Finset.card_le_card (siftedSet_antitone_cutoff (min_le_left z D))
  have hc : 0 ≤ Real.exp (-γ)*ε*C := by positivity
  have hk := upperKernel_nonneg hc hD hu
  have hm := mul_le_mul_of_nonneg_left (mertensCorrection_antitone hT hmin)
    (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)
  have hr : (∑ d ∈ remainderDivisors (min z D) L, |basicRemainder B d|) ≤
      ∑ d ∈ remainderDivisors z L, |basicRemainder B d| :=
    Finset.sum_le_sum_of_subset_of_nonneg (remainderDivisors_mono_cutoff (min_le_left z D))
      (fun _ _ _ => abs_nonneg _)
  have hmain : ((siftedSet B (min z D)).card : ℝ) ≤ (B.card : ℝ) *
      mertensCorrection (min z D) * upperKernel (Real.exp (-γ)*ε*C) D (min z D) +
        ∑ d ∈ remainderDivisors (min z D) L, |basicRemainder B d| := by
    dsimp [RawUpperSieveBound] at hraw
    dsimp [upperKernel, mertensCorrection]
    nlinarith [hmul]
  calc
    _ ≤ _ := hcard.trans hmain
    _ ≤ (B.card : ℝ) * mertensCorrection T * upperKernel (Real.exp (-γ)*ε*C) D (min z D) +
        ∑ d ∈ remainderDivisors z L, |basicRemainder B d| :=
      add_le_add (mul_le_mul_of_nonneg_right hm hk) hr
    _ = _ := by rw [upperKernel_min hD hz]

/-- The same bound for the actual A_p sets, with exactly the paper's r_p(d). -/
theorem pointwise_upper_from_raw {A : Finset ℕ} {p : ℕ} {z D T L γ ε C : ℝ}
    (hp : p.Prime) (hzp : z ≤ p)
    (hT : 1 < T) (hTz : T ≤ z) (hTD : T ≤ D) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hV : MertensUpperAt γ (min z D))
    (hraw : RawUpperSieveBound (divisibleSet A p) (min z D) D L γ ε C) :
    ((siftedSet (divisibleSet A p) z).card : ℝ) ≤ ((divisibleSet A p).card : ℝ) *
      mertensCorrection T * upperKernel (Real.exp (-γ)*ε*C) D z +
      ∑ d ∈ remainderDivisors z L, |sieveRemainder A p d| := by
  have h := cutoff_upper_from_raw hT hTz hTD hε hC hV hraw
  have he : (∑ d ∈ remainderDivisors z L, |basicRemainder (divisibleSet A p) d|) =
      ∑ d ∈ remainderDivisors z L, |sieveRemainder A p d| := by
    exact Finset.sum_congr rfl (fun _ hd => congrArg abs (basicRemainder_divisibleSet hp hzp hd))
  rwa [he] at h

theorem upperKernel_rpow_normalization {X k c D : ℝ} (hX : 0 < X) (_hk : k ≠ 0) :
    upperKernel c D (X ^ (1/k)) = 1 / Real.log X *
      (2*k / (Real.log D / Real.log (X ^ (1/k))) +
        k*c*Real.exp 2*sieveH (Real.log D / Real.log (X ^ (1/k)))) := by
  unfold upperKernel
  rw [Real.log_rpow hX]
  have he : 1 / ((1/k)*Real.log X) = k / Real.log X := by field_simp
  rw [he]
  ring

/-- The exact error-function comparison used after equation (25). -/
theorem sieveH_logarithmic_domain_bound {X p k₁ k₂ α : ℝ}
    (hX : 1 < X) (hk₁ : 0 < k₁)
    (hα : α < 1/2 - 1/k₂) (hcap : k₁*(1/2-α) ≤ 4)
    (hpLo : X ^ (1/k₁) ≤ p) (hpHi : p ≤ X ^ (1/k₂)) :
    sieveH (Real.log (X ^ (1/2-α)/p) / Real.log (X ^ (1/k₁))) ≤
      sieveH (k₁*(1/2-1/k₂-α)) := by
  obtain ⟨hpos,hlo,_⟩ := logarithmic_sieve_domain hX hk₁ hα hcap hpLo hpHi
  exact sieveH_antitone hpos (hpos.trans_le hlo) hlo

/-- The universally strict local version cannot hold for an empty sequence. -/
theorem empty_strict_upper_impossible (u D L γ ε C : ℝ) :
    ¬ (((siftedSet (∅ : Finset ℕ) u).card : ℝ) <
      ((∅ : Finset ℕ).card : ℝ) * sieveDensity u *
        (2 * Real.exp γ / (Real.log D / Real.log u) + ε*C*Real.exp 2*sieveH (Real.log D/Real.log u)) +
      ∑ d ∈ remainderDivisors u L, |basicRemainder ∅ d|) := by
  simp [siftedSet, basicRemainder, divisibleSet]

theorem rawUpperSieveBound_empty (u D L γ ε C : ℝ) :
    RawUpperSieveBound ∅ u D L γ ε C := by
  simp [RawUpperSieveBound, siftedSet, basicRemainder, divisibleSet]

theorem sieve_level_lower_bound {X p k₂ α : ℝ} (hX : 0 < X) (hp : 0 < p)
    (hpy : p ≤ X ^ (1/k₂)) : X ^ (1/2-α-1/k₂) ≤ X ^ (1/2-α) / p := by
  rw [Real.rpow_sub hX]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hX.le _) hp hpy

/-- The effective cutoff is at least D-tilde and its ratio is in [1,3]. -/
theorem proposition44_effective_cutoff_domain {X p k₁ k₂ α : ℝ}
    (hX : 1 < X) (hk₁ : 0 < k₁) (hα : α < 1/2-1/k₂) (hcap : k₁*(1/2-α) ≤ 4)
    (hpLo : X ^ (1/k₁) ≤ p) (hpHi : p ≤ X ^ (1/k₂))
    (hT : 1 < min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁))) :
    min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁)) ≤ min (X ^ (1/k₁)) (X ^ (1/2-α)/p) ∧
    1 ≤ Real.log (X ^ (1/2-α)/p) / Real.log (min (X ^ (1/k₁)) (X ^ (1/2-α)/p)) ∧
    Real.log (X ^ (1/2-α)/p) / Real.log (min (X ^ (1/k₁)) (X ^ (1/2-α)/p)) ≤ 3 := by
  have hXpos : 0 < X := by linarith
  have hp : 0 < p := (Real.rpow_pos_of_pos hXpos _).trans_le hpLo
  have hDL := sieve_level_lower_bound (α := α) hXpos hp hpHi
  have hTz := min_le_right (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁))
  have hTD := (min_le_left (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁))).trans hDL
  have hs := (logarithmic_sieve_domain hX hk₁ hα hcap hpLo hpHi).2.2
  exact ⟨le_min hTz hTD, effective_sieve_ratio_domain (hT.trans_le hTD) (hT.trans_le hTz) hs⟩

/-- Equation (25) with non-strict local inequality, actual A_p and r_p(d),
and the paper's X,k1 normalization. The raw inputs are at the effective cutoff. -/
theorem proposition44_pointwise_from_raw {A : Finset ℕ} {p : ℕ} {X k₁ k₂ α Q γ ε C : ℝ}
    (hX : 1 < X) (hk₁ : 0 < k₁) (hp : p.Prime)
    (hpLo : X ^ (1/k₁) ≤ (p : ℝ)) (hpHi : (p : ℝ) ≤ X ^ (1/k₂))
    (hT : 1 < min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁))) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hV : MertensUpperAt γ (min (X ^ (1/k₁)) (X ^ (1/2-α)/p)))
    (hraw : RawUpperSieveBound (divisibleSet A p)
      (min (X ^ (1/k₁)) (X ^ (1/2-α)/p)) (X ^ (1/2-α)/p) (Q*(X ^ (1/2-α)/p)) γ ε C) :
    ((siftedSet (divisibleSet A p) (X ^ (1/k₁))).card : ℝ) ≤
      ((divisibleSet A p).card : ℝ) / Real.log X *
        mertensCorrection (min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁))) *
        (2*k₁ / (Real.log (X ^ (1/2-α)/p) / Real.log (X ^ (1/k₁))) +
          k₁*Real.exp (-γ)*ε*C*Real.exp 2*sieveH (Real.log (X ^ (1/2-α)/p) / Real.log (X ^ (1/k₁)))) +
      ∑ d ∈ remainderDivisors (X ^ (1/k₁)) (Q*(X ^ (1/2-α)/p)), |sieveRemainder A p d| := by
  have hXpos : 0 < X := by linarith
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hTD := (min_le_left (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁))).trans
    (sieve_level_lower_bound hXpos hpR hpHi)
  have h := pointwise_upper_from_raw hp hpLo hT (min_le_right _ _) hTD hε hC hV hraw
  rw [upperKernel_rpow_normalization hXpos hk₁.ne'] at h
  convert h using 1
  ring

end Oppermann
