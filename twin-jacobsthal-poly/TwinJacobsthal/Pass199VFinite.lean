import Pass122.Ledger20000000
import TwinJacobsthal.Pass100VGlobal

namespace TwinJacobsthal.Pass199
open scoped BigOperators
noncomputable section

/-- The donor and TwinJacobsthal use the same strict prime cutoff. -/
theorem mertens_eq_donor_density (z : ℝ) : mertensProduct z = Oppermann.sieveDensity z := by
  classical
  simp only [mertensProduct, mertensPartialProduct, mertensFactorNat, Oppermann.sieveDensity]
  rw [← Finset.prod_filter]
  congr 1
  ext p
  simp [Oppermann.primeWindow, Nat.cast_nonneg]

private theorem density_eq_of_no_prime {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ p : ℕ, p.Prime → x ≤ (p : ℝ) → y ≤ (p : ℝ)) :
    Oppermann.sieveDensity x = Oppermann.sieveDensity y := by
  unfold Oppermann.sieveDensity
  congr 1
  ext p
  rw [Oppermann.mem_primeWindow, Oppermann.mem_primeWindow]
  constructor
  · rintro ⟨hp,hp₀,hpx⟩
    exact ⟨hp,hp₀,hpx.trans_le hxy⟩
  · rintro ⟨hp,hp₀,hpy⟩
    exact ⟨hp,hp₀,lt_of_not_ge (fun hp' => (not_le_of_gt hpy) (h p hp hp'))⟩

/-- The certified Mertens-product bound extends from prime endpoints to
every real cutoff, with a separate check at the ledger endpoint. -/
theorem mertens_log_le_20000000 {z : ℝ} (hz : 200000 ≤ z) (hZ : z ≤ 20000000) :
    mertensProduct z * Real.log z ≤ 561485/10^6 := by
  classical
  let ledger := Subcubic.Pass122.ledger20000000.coarse
  have hp0 (x : ℝ) : 0 ≤ Oppermann.sieveDensity x := (Oppermann.sieveDensity_pos _).le
  rw [mertens_eq_donor_density]
  by_cases hex : ∃ p : ℕ, p.Prime ∧ z ≤ (p : ℝ) ∧ p < 20000000
  · let p := Nat.find hex
    obtain ⟨hp,hzp,hpZ⟩ := Nat.find_spec hex
    have hgap (q : ℕ) (hq : q.Prime) (hzq : z ≤ (q : ℝ)) : (p : ℝ) ≤ q := by
      by_cases hqZ : q < 20000000
      · exact_mod_cast Nat.find_min' hex ⟨hq,hzq,hqZ⟩
      · exact_mod_cast (show p ≤ q by omega)
    have he := density_eq_of_no_prime hzp hgap
    rw [he]
    refine (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hzp) (hp0 p)).trans ?_
    have hp3 : 3 ≤ p := by
      exact_mod_cast (show (3 : ℝ) ≤ p by linarith only [hz,hzp])
    have h := ledger.prefixBound p hp hp3 hpZ
    exact h.trans (by norm_num [Subcubic.Pass110.productVal, Subcubic.Pass110.precision])
  · have he : Oppermann.sieveDensity z = Oppermann.sieveDensity 20000000 := by
      apply density_eq_of_no_prime hZ
      intro p hp hzp
      by_contra! h
      exact hex ⟨p,hp,hzp,by exact_mod_cast h⟩
    rw [he]
    have hl : Real.log (20000000 : ℝ) ≤ (16811242831760577698 : ℝ)/10^18 := by
      have h := ledger.lhi
      norm_num [Subcubic.Pass110.val, Subcubic.Pass110.precision] at h ⊢
      exact h
    have hd : Oppermann.sieveDensity 20000000 ≤ (33397381610285149 : ℝ)/10^18 := by
      have h := ledger.dhi
      norm_num [Subcubic.Pass110.val, Subcubic.Pass110.precision] at h ⊢
      exact h
    have hL := (Real.log_le_log (by linarith) hZ).trans hl
    exact (mul_le_mul hd hL (Real.log_nonneg (by linarith)) (by positivity)).trans (by norm_num)

/-- Both conventions for the twin sieve product satisfy the sharper upper
constant through the end of the certified middle range. -/
theorem v_upper_200000_to_20000000 {z : ℝ} (hz : 200000 ≤ z) (hZ : z ≤ 20000000) :
    sieveV z*(Real.log z)^2 ≤ 249752/100000 ∧
      sieveVInclusive z*(Real.log z)^2 ≤ 249752/100000 := by
  have hM := mertens_log_le_20000000 hz hZ
  have hM₀ : 0 ≤ mertensProduct z * Real.log z :=
    mul_nonneg (mertensPartialProduct_pos _).le (Real.log_nonneg (by linarith))
  have ht := (Pass99.normalized_twin_large (N:=⌈z⌉₊) (by
    exact_mod_cast (show (40000:ℝ) ≤ z by linarith).trans (Nat.le_ceil z))).2
  have hU : sieveV z*(Real.log z)^2 ≤ (249752:ℝ)/100000 := calc
    _ = 12*twinPrimePartialProduct ⌈z⌉₊*(mertensProduct z * Real.log z)^2 := by
      rw [sieveV_factorization (by linarith : 3 < z)]
      ring
    _ ≤ 12*(66016325/100000000:ℝ)*(561485/10^6)^2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num))
        (pow_le_pow_left₀ hM₀ hM 2) (sq_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num
  exact ⟨hU, (mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).2 (sq_nonneg _)).trans hU⟩

private theorem donor_density_antitone : Antitone Oppermann.sieveDensity := by
  intro x y hxy
  rw [← mertens_eq_donor_density, ← mertens_eq_donor_density]
  unfold mertensProduct mertensPartialProduct
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.ceil_mono hxy)
  rw [hk, Finset.prod_range_add]
  apply mul_le_of_le_one_right (mertensPartialProduct_pos _).le
  exact Finset.prod_le_one (fun p _ => (mertensFactorNat_pos _).le) (fun p _ => mertensFactorNat_le_one _)

private theorem log_anchor : (11512/1000:ℝ) ≤ Real.log 99991 := by
  have h1 : (11512925417847249512:ℝ)/10^18 ≤ Real.log 100000 := by
    have h := Subcubic.Pass111.fine_initial.coarse.llo
    norm_num [Subcubic.Pass110.val, Subcubic.Pass110.precision] at h ⊢
    exact h
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 99991/100000)
  rw [Real.log_div (by norm_num) (by norm_num)] at h2
  norm_num at h2
  linarith only [h1,h2]

private theorem ledger_anchor (q : ℕ) (hq : q.Prime) (hq₀ : 100003 ≤ q)
    (hq₁ : q < 20000000) : (561/1000:ℝ) ≤
      Oppermann.sieveDensity ((q+1:ℕ):ℝ)*Real.log q := by
  have hm := Subcubic.Pass122.ledger20000000.jumps rfl q hq (by omega) hq₁
    99991 (by norm_num) (by norm_num) (by omega)
  have hd : (48752917547197623:ℝ)/10^18 ≤ Oppermann.sieveDensity 99991 := by
    have h := Subcubic.Pass111.fine_initial.coarse.dlo
    norm_num [Subcubic.Pass110.val, Subcubic.Pass110.precision] at h ⊢
    exact h.trans (donor_density_antitone (by norm_num))
  have h := mul_le_mul hd log_anchor (by norm_num) (Oppermann.sieveDensity_pos _).le
  push_cast at hm ⊢
  linarith only [hm,h]

/-- A lower bound on the Mertens product with the prime at an integer
endpoint included. The final ledger entry need not itself be prime. -/
theorem mertens_log_inclusive_ge_20000000 {z : ℝ} (hz : 200000 ≤ z) (hZ : z ≤ 20000000) :
    (561/1000:ℝ) ≤ mertensProduct ((⌊z⌋₊+1:ℕ):ℝ)*Real.log z := by
  classical
  let S := (Finset.range (⌊z⌋₊+1)).filter Nat.Prime
  have hS (p : ℕ) : p ∈ S ↔ p.Prime ∧ (p:ℝ) ≤ z := by
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (by linarith)]
    exact and_comm
  have hP : 100003 ∈ S := (hS _).mpr ⟨by norm_num, by exact (by norm_num : ((100003:ℕ):ℝ) ≤ 200000).trans hz⟩
  let q := S.max' ⟨100003,hP⟩
  obtain ⟨hq,hqz⟩ := (hS q).mp (Finset.max'_mem _ _)
  have hq₀ : 100003 ≤ q := Finset.le_max' _ _ hP
  have hq₁ : q < 20000000 := by
    have h := hqz.trans hZ
    have hle : q ≤ 20000000 := by exact_mod_cast h
    refine lt_of_le_of_ne hle ?_
    intro hEq
    rw [hEq] at hq
    norm_num at hq
  have hQ : q ≤ ⌊z⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hqz
  have hgap : Oppermann.sieveDensity ((q+1:ℕ):ℝ) =
      Oppermann.sieveDensity ((⌊z⌋₊+1:ℕ):ℝ) := by
    apply density_eq_of_no_prime (by exact_mod_cast Nat.succ_le_succ hQ)
    intro p hp hqp
    by_cases h : ((⌊z⌋₊+1:ℕ):ℝ) ≤ p
    · exact h
    · have hn : q+1 ≤ p := by exact_mod_cast hqp
      have hn' : p < ⌊z⌋₊+1 := by exact_mod_cast lt_of_not_ge h
      have hm : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn',hp⟩
      have hmax : p ≤ q := Finset.le_max' _ _ hm
      omega
  rw [mertens_eq_donor_density, ← hgap]
  exact (ledger_anchor q hq hq₀ hq₁).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hq.pos) hqz) (Oppermann.sieveDensity_pos _).le)

/-- Both conventions also admit the stronger lower coefficient 2.49 throughout
the middle band. -/
theorem v_lower_200000_to_20000000 {z : ℝ} (hz : 200000 ≤ z) (hZ : z ≤ 20000000) :
    (249/100:ℝ) ≤ sieveVInclusive z*(Real.log z)^2 ∧
      (249/100:ℝ) ≤ sieveV z*(Real.log z)^2 := by
  have hM := mertens_log_inclusive_ge_20000000 hz hZ
  let N := ⌊z⌋₊+1
  have hN : 40000 ≤ N := by
    have hB := Nat.lt_floor_add_one z
    have hB' : z < (N:ℝ) := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using hB
    exact_mod_cast (show (40000:ℝ) ≤ (N:ℝ) by linarith only [hB',hz])
  have hM' : (561/1000:ℝ) ≤ mertensPartialProduct N * Real.log z := by
    simpa only [mertensProduct, Nat.ceil_natCast] using hM
  have hL : (249/100:ℝ) ≤ sieveVInclusive z*(Real.log z)^2 := calc
    _ ≤ 12*(6601533/10000000:ℝ)*(561/1000)^2 := by norm_num
    _ ≤ 12*twinPrimePartialProduct N*(mertensPartialProduct N*Real.log z)^2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Pass99.normalized_twin_large hN).1 (by norm_num))
        (pow_le_pow_left₀ (by norm_num) hM' 2) (sq_nonneg _)
          (mul_nonneg (by norm_num) (twinPrimePartialProduct_pos N).le)
    _ = _ := by
      have hEq : sieveVInclusive z = sieveVPartialProduct N := rfl
      rw [hEq, sieveVPartialProduct_factorization (by omega : 4 ≤ N)]
      ring
  exact ⟨hL, hL.trans (mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).2 (sq_nonneg _))⟩

/-- Lemma 3.2(1) on the complete real interval from 19 to 20,000,000. -/
theorem v_band_19_to_20000000 {z : ℝ} (hz : 19 ≤ z) (hZ : z ≤ 20000000) :
    Pass96.VBand z := by
  by_cases h : z ≤ 200000
  · exact Pass96.vBand19to200000 hz h
  · have hL := (v_lower_200000_to_20000000 (le_of_not_ge h) hZ).1
    have hU := (v_upper_200000_to_20000000 (le_of_not_ge h) hZ).1
    exact ⟨(by norm_num : (2030790/1000000:ℝ) ≤ 249/100).trans hL,hU.trans (by norm_num)⟩

end
end TwinJacobsthal.Pass199
