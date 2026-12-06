import V8ElementaryPrimePowerGap

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Chebyshev

/-- The sum of Mathlib's von Mangoldt function up to the real endpoint. -/
noncomputable abbrev psi : ℝ → ℝ := JacobsthalFormal.mangoldtSummatory

/-- The sum of natural prime logarithms up to the real endpoint. -/
noncomputable abbrev theta : ℝ → ℝ := JacobsthalFormal.primeThetaSummatory

open JacobsthalFormal
open JacobsthalFormal.V5Transfer.PrimeGap JacobsthalFormal.V8Transfer.PrimeGap
open scoped BigOperators

private def GapCellsValid : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | start, (a, b) :: cs =>
      a = start ∧ a ≤ b ∧ 50 ^ 2 * (upperAt logRows b) ^ 2 < 77 ^ 2 * a * 10 ^ 36 ∧
        GapCellsValid (b + 1) cs

private theorem gapCells_cover {cs : List (ℕ × ℕ)} {start n : ℕ}
    (hc : GapCellsValid start cs) (hl : start ≤ n) (hu : n < cellsEnd start cs) :
    ∃ a b : ℕ, a ≤ n ∧ n ≤ b ∧ 50 ^ 2 * (upperAt logRows b) ^ 2 < 77 ^ 2 * a * 10 ^ 36 := by
  induction cs generalizing start with
  | nil => simp only [cellsEnd] at hu; omega
  | cons c cs ih =>
    obtain ⟨a, b⟩ := c
    obtain ⟨he, hab, hb, ht⟩ := hc
    by_cases hnb : n ≤ b
    · exact ⟨a, b, by omega, hnb, hb⟩
    · exact ih ht (by omega) hu

private theorem gapCell0 :
    50 ^ 2 * (upperAt logRows 15) ^ 2 < 77 ^ 2 * 4 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 15) validLogs (by decide)]
  decide +kernel

private theorem gapCell1 :
    50 ^ 2 * (upperAt logRows 31) ^ 2 < 77 ^ 2 * 16 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 31) validLogs (by decide)]
  decide +kernel

private theorem gapCell2 :
    50 ^ 2 * (upperAt logRows 63) ^ 2 < 77 ^ 2 * 32 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 63) validLogs (by decide)]
  decide +kernel

private theorem gapCell3 :
    50 ^ 2 * (upperAt logRows 120) ^ 2 < 77 ^ 2 * 64 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 120) validLogs (by decide)]
  decide +kernel

private theorem gapCell4 :
    50 ^ 2 * (upperAt logRows 168) ^ 2 < 77 ^ 2 * 121 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 168) validLogs (by decide)]
  decide +kernel

private theorem gapCell5 :
    50 ^ 2 * (upperAt logRows 288) ^ 2 < 77 ^ 2 * 169 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 288) validLogs (by decide)]
  decide +kernel

private theorem gapCell6 :
    50 ^ 2 * (upperAt logRows 360) ^ 2 < 77 ^ 2 * 289 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 360) validLogs (by decide)]
  decide +kernel

private theorem gapCell7 :
    50 ^ 2 * (upperAt logRows 528) ^ 2 < 77 ^ 2 * 361 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 528) validLogs (by decide)]
  decide +kernel

private theorem gapCell8 :
    50 ^ 2 * (upperAt logRows 840) ^ 2 < 77 ^ 2 * 529 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 840) validLogs (by decide)]
  decide +kernel

private theorem gapCell9 :
    50 ^ 2 * (upperAt logRows 1368) ^ 2 < 77 ^ 2 * 841 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 1368) validLogs (by decide)]
  decide +kernel

private theorem gapCell10 :
    50 ^ 2 * (upperAt logRows 2196) ^ 2 < 77 ^ 2 * 1369 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 2196) validLogs (by decide)]
  decide +kernel

private theorem gapCell11 :
    50 ^ 2 * (upperAt logRows 3480) ^ 2 < 77 ^ 2 * 2197 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 3480) validLogs (by decide)]
  decide +kernel

private theorem gapCell12 :
    50 ^ 2 * (upperAt logRows 5328) ^ 2 < 77 ^ 2 * 3481 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 5328) validLogs (by decide)]
  decide +kernel

private theorem gapCell13 :
    50 ^ 2 * (upperAt logRows 8191) ^ 2 < 77 ^ 2 * 5329 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 8191) validLogs (by decide)]
  decide +kernel

private theorem gapCell14 :
    50 ^ 2 * (upperAt logRows 12768) ^ 2 < 77 ^ 2 * 8192 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 12768) validLogs (by decide)]
  decide +kernel

private theorem gapCell15 :
    50 ^ 2 * (upperAt logRows 22200) ^ 2 < 77 ^ 2 * 12769 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 22200) validLogs (by decide)]
  decide +kernel

private theorem gapCell16 :
    50 ^ 2 * (upperAt logRows 37248) ^ 2 < 77 ^ 2 * 22201 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 37248) validLogs (by decide)]
  decide +kernel

private theorem gapCell17 :
    50 ^ 2 * (upperAt logRows 66048) ^ 2 < 77 ^ 2 * 37249 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 66048) validLogs (by decide)]
  decide +kernel

private theorem gapCell18 :
    50 ^ 2 * (upperAt logRows 121800) ^ 2 < 77 ^ 2 * 66049 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 121800) validLogs (by decide)]
  decide +kernel

private theorem gapCell19 :
    50 ^ 2 * (upperAt logRows 218088) ^ 2 < 77 ^ 2 * 121801 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 218088) validLogs (by decide)]
  decide +kernel

private theorem gapCell20 :
    50 ^ 2 * (upperAt logRows 398160) ^ 2 < 77 ^ 2 * 218089 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 398160) validLogs (by decide)]
  decide +kernel

private theorem gapCell21 :
    50 ^ 2 * (upperAt logRows 769128) ^ 2 < 77 ^ 2 * 398161 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 769128) validLogs (by decide)]
  decide +kernel

private theorem gapCell22 :
    50 ^ 2 * (upperAt logRows 1495728) ^ 2 < 77 ^ 2 * 769129 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 1495728) validLogs (by decide)]
  decide +kernel

private theorem gapCell23 :
    50 ^ 2 * (upperAt logRows 2961840) ^ 2 < 77 ^ 2 * 1495729 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 2961840) validLogs (by decide)]
  decide +kernel

private theorem gapCell24 :
    50 ^ 2 * (upperAt logRows 5958480) ^ 2 < 77 ^ 2 * 2961841 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 5958480) validLogs (by decide)]
  decide +kernel

private theorem gapCell25 :
    50 ^ 2 * (upperAt logRows 12453840) ^ 2 < 77 ^ 2 * 5958481 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 12453840) validLogs (by decide)]
  decide +kernel

private theorem gapCell26 :
    50 ^ 2 * (upperAt logRows 16777216) ^ 2 < 77 ^ 2 * 12453841 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 16777216) validLogs (by decide)]
  decide +kernel


private def gapCells : List (ℕ × ℕ) :=
  [(4, 15),
   (16, 31),
   (32, 63),
   (64, 120),
   (121, 168),
   (169, 288),
   (289, 360),
   (361, 528),
   (529, 840),
   (841, 1368),
   (1369, 2196),
   (2197, 3480),
   (3481, 5328),
   (5329, 8191),
   (8192, 12768),
   (12769, 22200),
   (22201, 37248),
   (37249, 66048),
   (66049, 121800),
   (121801, 218088),
   (218089, 398160),
   (398161, 769128),
   (769129, 1495728),
   (1495729, 2961840),
   (2961841, 5958480),
   (5958481, 12453840),
   (12453841, 16777216)]

private theorem gapCells_valid : GapCellsValid 4 gapCells := by
  refine ⟨rfl, by decide, gapCell0, ?_⟩
  refine ⟨rfl, by decide, gapCell1, ?_⟩
  refine ⟨rfl, by decide, gapCell2, ?_⟩
  refine ⟨rfl, by decide, gapCell3, ?_⟩
  refine ⟨rfl, by decide, gapCell4, ?_⟩
  refine ⟨rfl, by decide, gapCell5, ?_⟩
  refine ⟨rfl, by decide, gapCell6, ?_⟩
  refine ⟨rfl, by decide, gapCell7, ?_⟩
  refine ⟨rfl, by decide, gapCell8, ?_⟩
  refine ⟨rfl, by decide, gapCell9, ?_⟩
  refine ⟨rfl, by decide, gapCell10, ?_⟩
  refine ⟨rfl, by decide, gapCell11, ?_⟩
  refine ⟨rfl, by decide, gapCell12, ?_⟩
  refine ⟨rfl, by decide, gapCell13, ?_⟩
  refine ⟨rfl, by decide, gapCell14, ?_⟩
  refine ⟨rfl, by decide, gapCell15, ?_⟩
  refine ⟨rfl, by decide, gapCell16, ?_⟩
  refine ⟨rfl, by decide, gapCell17, ?_⟩
  refine ⟨rfl, by decide, gapCell18, ?_⟩
  refine ⟨rfl, by decide, gapCell19, ?_⟩
  refine ⟨rfl, by decide, gapCell20, ?_⟩
  refine ⟨rfl, by decide, gapCell21, ?_⟩
  refine ⟨rfl, by decide, gapCell22, ?_⟩
  refine ⟨rfl, by decide, gapCell23, ?_⟩
  refine ⟨rfl, by decide, gapCell24, ?_⟩
  refine ⟨rfl, by decide, gapCell25, ?_⟩
  refine ⟨rfl, by decide, gapCell26, ?_⟩
  trivial

private theorem gapCells_end : cellsEnd 4 gapCells = 16777217 := by decide +kernel

/-- Each interval uses the certified upper log sum at its right endpoint. -/
private theorem finiteGap {x : ℝ} (hx : 0 < x) (hxmax : x ≤ 16777216) :
    psi x - theta x < (77 / 50 : ℝ) * Real.sqrt x := by
  by_cases hs : x < 4
  · change mangoldtSummatory x - primeThetaSummatory x < _
    rw [mangoldt_primeTheta_gap_zero_below_four hs]
    positivity
  have hn : ⌊x⌋₊ ≤ 16777216 := Nat.floor_le_of_le (by exact hxmax)
  have h4 : 4 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx.le).mpr (by simpa using le_of_not_gt hs)
  obtain ⟨a, b, ha, hb, hsq⟩ := gapCells_cover gapCells_valid h4 (by rw [gapCells_end]; omega)
  have h := gap_upper_at validLogs logRows_nodup logRows_cover hn hb
  rw [← mangoldtSummatory_eq_primePowerPsi, ← primeThetaSummatory_eq_primePowerTheta] at h
  have hsqR : (50 : ℝ) ^ 2 * (upperAt logRows b : ℝ) ^ 2 < 77 ^ 2 * (a : ℝ) * 10 ^ 36 := by
    exact_mod_cast hsq
  have haR : (a : ℝ) ≤ x := (show (a : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast ha).trans
    (Nat.floor_le hx.le)
  change mangoldtSummatory x - primeThetaSummatory x < _
  by_contra! hnot
  have hup : 77 * Real.sqrt x * 10 ^ 18 ≤ 50 * (upperAt logRows b : ℝ) := by
    linarith only [h, hnot]
  have hsq' := mul_self_le_mul_self
    (by positivity : 0 ≤ 77 * Real.sqrt x * (10 : ℝ) ^ 18) hup
  nlinarith only [hsqR, hsq', haR, Real.sq_sqrt hx.le]

private theorem countCuts (l : ℕ) :
    (∑ k ∈ Finset.Icc 2 11, if k ≤ l then (1 : ℝ) else 0) = ((min 11 l - 1 : ℕ) : ℝ) := by
  have hfilter : (Finset.Icc 2 11).filter (fun k : ℕ => k ≤ l) = Finset.Icc 2 (min 11 l) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff, and_assoc]
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
  congr 1

/-- Count the powers with exponents 2 through 11 separately. The remaining
number of powers of a prime is at most `log x / log 2 - 11`. -/
private theorem gap_le_extendedCuts {x : ℝ} (hx : 1 ≤ x) :
    mangoldtSummatory x - primeThetaSummatory x ≤
      (∑ k ∈ Finset.Icc 2 11, powerCut ⌊x⌋₊ k) +
        (Real.log x / Real.log 2 - 11) * powerCut ⌊x⌋₊ 12 := by
  have hx0 : 0 ≤ x := by linarith
  have hn : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by simpa using hx)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log
    (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)) (Nat.floor_le hx0)
  let t := Real.log x / Real.log 2
  let P := (Finset.range (Nat.sqrt ⌊x⌋₊ + 1)).filter Nat.Prime
  have hterm (p : ℕ) (hp : p ∈ P) :
      ((Nat.log p ⌊x⌋₊ - 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (∑ k ∈ Finset.Icc 2 11, if k ≤ Nat.log p ⌊x⌋₊ then Real.log (p : ℝ) else 0) +
        (t - 11) * (if 12 ≤ Nat.log p ⌊x⌋₊ then Real.log (p : ℝ) else 0) := by
    have hp' := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have h2p : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
    have hm := PrimePowerSeparation.prime_log_multiplicity_le hn hp'
    have hlogp : (Nat.log p ⌊x⌋₊ : ℝ) ≤ t := by
      apply (le_div_iff₀ hl2).mpr
      exact (mul_le_mul_of_nonneg_left h2p (Nat.cast_nonneg _)).trans (hm.trans hln)
    have hweights (l : ℕ) (hl : (l : ℝ) ≤ t) : ((l - 1 : ℕ) : ℝ) ≤
        (∑ k ∈ Finset.Icc 2 11, if k ≤ l then (1 : ℝ) else 0) +
          (if 12 ≤ l then t - 11 else 0) := by
      rw [countCuts]
      by_cases h : 12 ≤ l
      · rw [if_pos h, min_eq_left (by omega : 11 ≤ l), Nat.cast_sub (by omega : 1 ≤ l)]
        norm_num
        linarith only [hl]
      · simp [h, min_eq_right (by omega : l ≤ 11)]
    simpa only [add_mul, Finset.sum_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_zero] using
      mul_le_mul_of_nonneg_right (hweights _ hlogp) hlp
  rw [mangoldtSummatory_eq_primePowerPsi, primeThetaSummatory_eq_primePowerTheta,
    PrimePowerSeparation.psi_sub_theta]
  change (∑ p ∈ P, ((Nat.log p ⌊x⌋₊ - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤ _
  apply (Finset.sum_le_sum hterm).trans_eq
  change P.sum (fun p => (Finset.Icc (2 : ℕ) 11).sum (fun k =>
      if k ≤ Nat.log p ⌊x⌋₊ then Real.log (p : ℝ) else 0) +
      (t - 11) * (if 12 ≤ Nat.log p ⌊x⌋₊ then Real.log (p : ℝ) else 0)) =
    (Finset.Icc (2 : ℕ) 11).sum (fun k =>
      (P.filter (fun p => k ≤ Nat.log p ⌊x⌋₊)).sum (fun p => Real.log (p : ℝ))) +
      (t - 11) * (P.filter (fun p => 12 ≤ Nat.log p ⌊x⌋₊)).sum (fun p => Real.log (p : ℝ))
  simp only [Finset.sum_filter, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem rootAnchorBound {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 ≤ c)
    (ht : 1 ≤ (2 : ℝ) ^ (12 * (k - 2)) * c ^ k) :
    Real.exp ((2 * (k : ℝ)⁻¹ - 1) * (12 * Real.log 2)) ≤ c := by
  by_contra! h
  have hpow := pow_lt_pow_left₀ (n := k) h hc (by omega : k ≠ 0)
  rw [← Real.exp_nat_mul] at hpow
  have he : (k : ℝ) * ((2 * (k : ℝ)⁻¹ - 1) * (12 * Real.log 2)) =
      -Real.log ((2 : ℝ) ^ (12 * (k - 2))) := by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_sub hk]
    norm_num only [Nat.cast_ofNat]
    field_simp [hk0]
    ring
  rw [he, Real.exp_neg, Real.exp_log (by positivity)] at hpow
  exact (not_lt_of_ge ((inv_le_iff_one_le_mul₀' (by positivity)).mpr ht)) hpow

private theorem shiftedLinearExpTail {w w₀ b a : ℝ} (hb : b ≤ w₀) (hw : w₀ ≤ w)
    (ha : 1 ≤ a * (w₀ - b)) :
    (w - b) * Real.exp (-a * w) ≤ (w₀ - b) * Real.exp (-a * w₀) := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a * (w - w₀))) (sub_nonneg.mpr hb)
  have hh := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hw)
  have h : w - b ≤ (w₀ - b) * Real.exp (a * (w - w₀)) := by
    nlinarith only [he, hh]
  calc
    _ ≤ ((w₀ - b) * Real.exp (a * (w - w₀))) * Real.exp (-a * w) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 1; ring

private theorem largeGap {x : ℝ} (hx : (4096 : ℝ) ^ 2 < x) :
    psi x - theta x < (77 / 50 : ℝ) * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  let z := Real.sqrt x
  let w := Real.log z
  let w₀ : ℝ := 12 * Real.log 2
  let w₁ : ℝ := (11 / 2) * Real.log 2
  let t := Real.log x / Real.log 2 - 11
  let q (k : ℝ) := Real.exp ((2 * k⁻¹ - 1) * w)
  have hz : 4096 < z := (Real.lt_sqrt (by norm_num)).mpr hx
  have hz0 : 0 < z := by linarith
  have hw : w₀ ≤ w := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4096) hz.le
    rw [show (4096 : ℝ) = 2^12 by norm_num, Real.log_pow] at h
    exact h
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxe : Real.log x = 2 * w := by dsimp [w, z]; rw [Real.log_sqrt hx0.le]; ring
  have hze : z = Real.exp w := (Real.exp_log hz0).symm
  have hroot (k : ℝ) : x ^ (k⁻¹) = z * q k := by
    dsimp [q]
    rw [Real.rpow_def_of_pos hx0, hxe, hze, ← Real.exp_add]
    congr 1
    ring
  have ht : t = (2 / Real.log 2) * (w - w₁) := by
    dsimp [t, w₁]
    rw [hxe]
    field_simp [hl2.ne'] <;> ring
  have hshift : w₁ ≤ w₀ := by dsimp [w₁, w₀]; linarith only [hl2]
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hshift.trans hw))
  have cutBound (k : ℕ) (hk : 2 ≤ k) :
      powerCut ⌊x⌋₊ k ≤ (Real.log 4 * z) * q k := by
    have hn : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0.le).mpr (by norm_num; linarith)
    have h := (powerCut_root_upper hn (by omega : 0 < k) (Nat.floor_le hx0.le)).trans
      (theta_linear_log_four (Real.rpow_nonneg hx0.le _))
    rw [hroot] at h
    exact h.trans_eq (by ring)
  have hsum := Finset.sum_le_sum (s := Finset.Icc 2 11)
    (fun k hk => cutBound k (Finset.mem_Icc.mp hk).1)
  rw [← Finset.mul_sum] at hsum
  have htail := mul_le_mul_of_nonneg_left (cutBound 12 (by decide)) ht0
  have hq (k : ℕ) (hk : 2 ≤ k) {c : ℝ} (hc : 0 ≤ c)
      (htest : 1 ≤ (2 : ℝ) ^ (12 * (k - 2)) * c ^ k) : q k ≤ c := by
    have hcoef : 2 * (k : ℝ)⁻¹ - 1 ≤ 0 := by
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hpos : (0 : ℝ) < k := by linarith
      have hi := (div_le_iff₀ hpos).mpr (show (2 : ℝ) ≤ 1 * k by simpa using hkR)
      simpa only [div_eq_mul_inv, sub_nonpos] using hi
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hw hcoef)).trans
      (rootAnchorBound hk hc htest)
  have h2 : q 2 = 1 := by norm_num [q]
  have h3 := hq 3 (by decide) (show 0 ≤ (62500 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h4 := hq 4 (by decide) (show 0 ≤ (15625 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h5 := hq 5 (by decide) (show 0 ≤ (6802 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h6 := hq 6 (by decide) (show 0 ≤ (3907 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h7 := hq 7 (by decide) (show 0 ≤ (2629 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h8 := hq 8 (by decide) (show 0 ≤ (1954 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h9 := hq 9 (by decide) (show 0 ≤ (1551 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h10 := hq 10 (by decide) (show 0 ≤ (1289 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h11 := hq 11 (by decide) (show 0 ≤ (1108 / 1000000 : ℝ) by norm_num) (by norm_num)
  have hqsum : (∑ k ∈ Finset.Icc (2 : ℕ) 11, q (k : ℝ)) ≤ 1 + 97365 / 1000000 := by
    rw [show Finset.Icc 2 11 = ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert]
    linarith only [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  have hweighted : t * q 12 ≤ 13 / 1024 := by
    have h := shiftedLinearExpTail (a := 5/6) hshift hw (by
      dsimp [w₀, w₁]; linarith only [Real.log_two_gt_d9])
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 / Real.log 2 by positivity)
    have hq12 : q 12 = Real.exp (-(5/6 : ℝ) * w) := by dsimp [q]; congr 1; ring
    have ha : Real.exp (-(5/6 : ℝ) * w₀) = 1 / 1024 := by
      dsimp [w₀]
      rw [show -(5/6 : ℝ) * (12 * Real.log 2) = -Real.log ((2 : ℝ)^10) by
        rw [Real.log_pow]; norm_num; ring, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2^10)]
      norm_num
    have hv : (2 / Real.log 2) * (w₀ - w₁) = 13 := by
      dsimp [w₀, w₁]; field_simp [hl2.ne']; ring
    rw [ht, hq12]
    calc
      _ = (2 / Real.log 2) * ((w - w₁) * Real.exp (-(5/6 : ℝ) * w)) := by ring
      _ ≤ _ := hm
      _ = _ := by rw [← mul_assoc, hv, ha]; ring
  have hlog4 : Real.log (4 : ℝ) ≤ 13863 / 10000 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have hcombined := mul_le_mul_of_nonneg_left (add_le_add hqsum hweighted)
    (show 0 ≤ Real.log 4 * z by positivity)
  have hgap := gap_le_extendedCuts (show 1 ≤ x by linarith)
  have hc : (13863 / 10000 : ℝ) * (1 + 97365 / 1000000 + 13 / 1024) < 77 / 50 := by norm_num
  have hh := mul_le_mul_of_nonneg_right hlog4
    (show 0 ≤ z * (1 + 97365 / 1000000 + 13 / 1024) by positivity)
  change mangoldtSummatory x - primeThetaSummatory x < (77 / 50 : ℝ) * z
  change mangoldtSummatory x - primeThetaSummatory x ≤
    (∑ k ∈ Finset.Icc (2 : ℕ) 11, powerCut ⌊x⌋₊ k) + t * powerCut ⌊x⌋₊ 12 at hgap
  norm_num only [Nat.cast_ofNat] at htail hsum
  calc
    _ ≤ (Real.log 4 * z) * (∑ k ∈ Finset.Icc (2 : ℕ) 11, q (k : ℝ)) +
        t * ((Real.log 4 * z) * q 12) := hgap.trans (add_le_add hsum htail)
    _ = (Real.log 4 * z) * ((∑ k ∈ Finset.Icc (2 : ℕ) 11, q (k : ℝ)) + t * q 12) := by ring
    _ ≤ (Real.log 4 * z) * (1 + 97365 / 1000000 + 13 / 1024) := hcombined
    _ ≤ (13863 / 10000 : ℝ) * z * (1 + 97365 / 1000000 + 13 / 1024) := by
      simpa only [mul_assoc] using hh
    _ < _ := by convert mul_lt_mul_of_pos_right hc hz0 using 1 <;> ring

end Chebyshev

theorem chebyshev_psi_theta_bound {x : ℝ} (hx : 0 < x) :
    0 ≤ Chebyshev.psi x - Chebyshev.theta x ∧
      Chebyshev.psi x - Chebyshev.theta x < (77 / 50 : ℝ) * Real.sqrt x := by
  refine ⟨JacobsthalFormal.mangoldt_primeTheta_gap_nonneg x, ?_⟩
  by_cases h : x ≤ 16777216
  · exact Chebyshev.finiteGap hx h
  · apply Chebyshev.largeGap
    norm_num
    exact lt_of_not_ge h

#print axioms chebyshev_psi_theta_bound

namespace SharpBounds.ChebyshevPsiTheta

noncomputable def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n

noncomputable def chebyshevTheta (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, Real.log (p : ℝ)

def HasChebyshevGapCoeff (C : ℚ) : Prop :=
  0 < C ∧
  ∀ x : ℝ, 0 < x →
    0 ≤ chebyshevPsi x - chebyshevTheta x ∧
    chebyshevPsi x - chebyshevTheta x < (C : ℝ) * Real.sqrt x

end SharpBounds.ChebyshevPsiTheta

private theorem sumRange_eq_sumIcc (n : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ i ∈ Finset.range (n + 1), f i) = ∑ i ∈ Finset.Icc 1 n, f i := by
  symm
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  · intro i hi hnot
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hi0 : i = 0 := by
      by_contra h0
      exact hnot (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
    simpa [hi0] using hf


theorem SharpBounds.target_bound : SharpBounds.ChebyshevPsiTheta.HasChebyshevGapCoeff (77 / 50 : ℚ) := by
  refine ⟨by norm_num, ?_⟩
  intro x hx
  have h := chebyshev_psi_theta_bound hx
  unfold Chebyshev.psi Chebyshev.theta JacobsthalFormal.mangoldtSummatory
    JacobsthalFormal.primeThetaSummatory at h
  unfold SharpBounds.ChebyshevPsiTheta.chebyshevPsi SharpBounds.ChebyshevPsiTheta.chebyshevTheta
  simp only [Finset.sum_filter] at h ⊢
  rw [sumRange_eq_sumIcc ⌊x⌋₊ _ (by simp), sumRange_eq_sumIcc ⌊x⌋₊ _ (by simp)] at h
  norm_num at h ⊢
  exact h

#print axioms SharpBounds.target_bound
