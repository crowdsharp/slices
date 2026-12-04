import JacobsthalFormal.MertensMod6WheelBoundsV227
import Mathlib.Data.Nat.PrimeFin

/-! Zeta-pole identification of the Selberg eta formula. The formula matches
`BrunTitchmarsh.selbergEta` in Pass45; no Lean 4.19 binary is imported here.
The decimal brackets below use only the standalone Lean 4.15 proof closure. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
namespace JacobsthalFormal
open JacobsthalLean Set Filter
open scoped BigOperators Topology
noncomputable section

/-- The prime-subtype series used in the Brun--Titchmarsh eta definition. -/
theorem mertensWeightedCorrection_tsum_primes :
    (∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1))) =
      ∑' p : ℕ, mertensWeightedCorrection p := by
  have h : Function.support mertensWeightedCorrection ⊆ {p : ℕ | p.Prime} := by
    intro p hp
    by_contra h
    have hn : ¬ p.Prime := h
    exact hp (by simp only [mertensWeightedCorrection, if_neg hn])
  have hs := tsum_subtype_eq_of_support_subset h
  convert hs using 1
  apply tsum_congr
  intro p
  simp [mertensWeightedCorrection, p.property]

/-- Literal Selberg eta formula, using the same subtype and wheel convention as Pass45. -/
def selbergEtaZeta (M : ℕ) : ℝ :=
  Real.eulerMascheroniConstant +
    (∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1))) +
    ∑ p ∈ M.primeFactors, Real.log p / (p : ℝ)

/-- Zeta-pole counterpart of the independently derived Selberg shift identity. -/
theorem selbergEtaZeta_eq_neg_D (M : ℕ) :
    selbergEtaZeta M = -mertensWeightedAnalyticConstant +
      ∑ p ∈ M.primeFactors, Real.log p / (p : ℝ) := by
  rw [selbergEtaZeta, mertensWeightedCorrection_tsum_primes,
    mertensWeightedAnalyticConstant_eq_seriesConstant, mertensWeightedConstant]
  ring

theorem selbergEtaZeta_mono_dvd {M N : ℕ} (hN : N ≠ 0) (hMN : M ∣ N) :
    selbergEtaZeta M ≤ selbergEtaZeta N := by
  rw [selbergEtaZeta_eq_neg_D, selbergEtaZeta_eq_neg_D]
  apply add_le_add_left
  apply Finset.sum_le_sum_of_subset_of_nonneg (Nat.primeFactors_mono hMN hN)
  intro p hp _
  have hp1 : (1 : ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  exact div_nonneg (Real.log_nonneg hp1) (by positivity)

theorem selbergEtaZeta_insert_prime {M p : ℕ} (hM : M ≠ 0)
    (hp : p.Prime) (hnot : ¬ p ∣ M) :
    selbergEtaZeta (p * M) = selbergEtaZeta M + Real.log p / (p : ℝ) := by
  rw [selbergEtaZeta_eq_neg_D, selbergEtaZeta_eq_neg_D,
    Nat.primeFactors_mul hp.ne_zero hM, hp.primeFactors, show {p} ∪ M.primeFactors = insert p M.primeFactors by ext q; simp,
    Finset.sum_insert (by simpa [Nat.mem_primeFactors, hp, hM] using hnot)]
  ring

private theorem rpow_1024_three_halves : (1024 : ℝ) ^ (3 / 2 : ℝ) = 32768 := by
  have h32 : (1024 : ℝ) = (32 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h32, ← Real.rpow_natCast (32 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 32)]
  norm_num

theorem eulerMascheroni_eta_bounds :
    (5772092 / 10000000 : ℝ) < Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant < (577222 / 1000000 : ℝ) := by
  have hc := gammaMid1025_checked
  unfold gammaMid1025Eval at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some'] at hc
  obtain ⟨h, hh, l, hl, s, hs, f, hf, ho⟩ := hc
  have hh' := encloses_harmonicAccEval
    (show Encloses (NIV.ofNat 0) (harmonic 0 : ℝ) by simpa using encloses_ofNat 0) hh
  simp only [Nat.zero_add] at hh'
  have hs' := encloses_sub hh' (encloses_sharpLogPosNat hl) hs
  have hmid := encloses_sub hs' (encloses_frac hf) ho
  have herr := abs_le.mp (eulerMascheroni_gammaMid_error (N := 1024) (by norm_num))
  simp only [Nat.cast_ofNat] at herr
  rw [rpow_1024_three_halves] at herr
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hmid herr
  have hlo := hmid.1
  have hhi := hmid.2
  change (577215585583673170 : ℝ) ≤
    ((harmonic 1025 : ℝ) - Real.log 1025 - 1 / 2050) * 1000000000000000000 at hlo
  change ((harmonic 1025 : ℝ) - Real.log 1025 - 1 / 2050) * 1000000000000000000 ≤
    (577215585583674817 : ℝ) at hhi
  have heq : eulerMidSeq 1025 = (harmonic 1025 : ℝ) - Real.log 1025 - 1 / 2050 := by
    simp only [eulerMidSeq, Nat.cast_ofNat, show (2 : ℝ) * 1025 = 2050 by norm_num]
  rw [← heq] at hlo hhi
  constructor <;> linarith only [hlo, hhi, herr.1, herr.2]

private theorem eta_log_2 :
    (693147180559945286 / 1000000000000000000 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (693147180559945349 / 1000000000000000000 : ℝ) := by
  have h := encloses_sharpLogPosNat
    (show sharpLogPosNat 2 = some ⟨693147180559945286, 693147180559945349⟩ by decide)
  norm_num [Encloses, ivScale] at h ⊢
  constructor <;> linarith [h.1, h.2]

private theorem eta_log_3 :
    (1098612288668109652 / 1000000000000000000 : ℝ) ≤ Real.log 3 ∧
      Real.log 3 ≤ (1098612288668109757 / 1000000000000000000 : ℝ) := by
  have h := encloses_sharpLogPosNat
    (show sharpLogPosNat 3 = some ⟨1098612288668109652, 1098612288668109757⟩ by decide)
  norm_num [Encloses, ivScale] at h ⊢
  constructor <;> linarith [h.1, h.2]

private theorem eta_log_5 :
    (1609437912434100320 / 1000000000000000000 : ℝ) ≤ Real.log 5 ∧
      Real.log 5 ≤ (1609437912434100467 / 1000000000000000000 : ℝ) := by
  have h := encloses_sharpLogPosNat
    (show sharpLogPosNat 5 = some ⟨1609437912434100320, 1609437912434100467⟩ by decide)
  norm_num [Encloses, ivScale] at h ⊢
  constructor <;> linarith [h.1, h.2]

private theorem eta_log_7 :
    (1945910149055313236 / 1000000000000000000 : ℝ) ≤ Real.log 7 ∧
      Real.log 7 ≤ (1945910149055313425 / 1000000000000000000 : ℝ) := by
  have h := encloses_sharpLogPosNat
    (show sharpLogPosNat 7 = some ⟨1945910149055313236, 1945910149055313425⟩ by decide)
  norm_num [Encloses, ivScale] at h ⊢
  constructor <;> linarith [h.1, h.2]

private theorem eta_log_11 :
    (2397895272798370460 / 1000000000000000000 : ℝ) ≤ Real.log 11 ∧
      Real.log 11 ≤ (2397895272798370691 / 1000000000000000000 : ℝ) := by
  have h := encloses_sharpLogPosNat
    (show sharpLogPosNat 11 = some ⟨2397895272798370460, 2397895272798370691⟩ by decide)
  norm_num [Encloses, ivScale] at h ⊢
  constructor <;> linarith [h.1, h.2]

private theorem eta_log_13 :
    (2564949357461536646 / 1000000000000000000 : ℝ) ≤ Real.log 13 ∧
      Real.log 13 ≤ (2564949357461536898 / 1000000000000000000 : ℝ) := by
  have h := encloses_sharpLogPosNat
    (show sharpLogPosNat 13 = some ⟨2564949357461536646, 2564949357461536898⟩ by decide)
  norm_num [Encloses, ivScale] at h ⊢
  constructor <;> linarith [h.1, h.2]

private theorem eta_log_4099 :
    (8318498320504337278 / 1000000000000000000 : ℝ) ≤ Real.log 4099 ∧
      Real.log 4099 ≤ (8318498320504338055 / 1000000000000000000 : ℝ) := by
  have h := encloses_sharpLogPosNat
    (show sharpLogPosNat 4099 = some ⟨8318498320504337278, 8318498320504338055⟩ by decide)
  norm_num [Encloses, ivScale] at h ⊢
  constructor <;> linarith [h.1, h.2]

private theorem eta_log_4111 :
    (8321421586897878128 / 1000000000000000000 : ℝ) ≤ Real.log 4111 ∧
      Real.log 4111 ≤ (8321421586897878905 / 1000000000000000000 : ℝ) := by
  have h := encloses_sharpLogPosNat
    (show sharpLogPosNat 4111 = some ⟨8321421586897878128, 8321421586897878905⟩ by decide)
  norm_num [Encloses, ivScale] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- Two positive omitted prime terms make the manuscript's inward-rounded
wheel lower endpoints rigorous without any Brun--Titchmarsh tail estimate. -/
theorem mertensWeightedCorrection_tail4095_lower :
    (946 / 1000000000 : ℝ) < ∑' k : ℕ, mertensWeightedCorrection (k + 4096) := by
  have h := sum_le_tsum ({3, 15} : Finset ℕ)
    (fun k _ => mertensWeightedCorrection_nonneg (k + 4096))
    (mertensWeightedCorrection_summable.comp_injective (fun a b h => by omega))
  have h4099 : Nat.Prime 4099 := by norm_num
  have h4111 : Nat.Prime 4111 := by norm_num
  have hh : mertensWeightedCorrection 4099 + mertensWeightedCorrection 4111 ≤
      ∑' k : ℕ, mertensWeightedCorrection (k + 4096) := by simpa using h
  have he4099 : mertensWeightedCorrection 4099 = Real.log 4099 / 16797702 := by
    norm_num [mertensWeightedCorrection, h4099]
  have he4111 : mertensWeightedCorrection 4111 = Real.log 4111 / 16896210 := by
    norm_num [mertensWeightedCorrection, h4111]
  rw [he4099, he4111] at hh
  have h1 := eta_log_4099.1
  have h2 := eta_log_4111.1
  norm_num at h1 h2
  linarith

/-- A slightly sharper base interval obtained from the existing certificates. -/
theorem mertensWeightedAnalyticConstant_eta_bounds :
    -(1333106 / 1000000 : ℝ) < mertensWeightedAnalyticConstant ∧
      mertensWeightedAnalyticConstant < -(13323348 / 10000000 : ℝ) := by
  rw [mertensWeightedAnalyticConstant_eq_seriesConstant]
  have hsplit := sum_add_tsum_nat_add 4096 mertensWeightedCorrection_summable
  have hpref := mwPrefix4096_sound
  have hp_lo := hpref.1
  have hp_hi := hpref.2
  norm_num [mwPrefix4096, mwPrefix2048, mwBlock0, mwBlock1, mwBlock2, mwBlock3,
    mwBlock4, mwBlock5, mwBlock6, mwBlock7, NIV.add, ivScale] at hp_lo hp_hi
  have htail_lo := mertensWeightedCorrection_tail4095_lower
  have htail_hi := mertensWeightedCorrection_tail4095_mod6_upper
  have hγ := eulerMascheroni_eta_bounds
  unfold mertensWeightedConstant
  rw [← hsplit]
  constructor <;> linarith

theorem selbergEtaZeta_1_bounds :
    (133233 / 100000 : ℝ) < selbergEtaZeta 1 ∧
      selbergEtaZeta 1 < (133311 / 100000 : ℝ) := by
  have hf : Nat.primeFactors 1 = ∅ := by simp
  rw [selbergEtaZeta_eq_neg_D, hf]
  norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hd := mertensWeightedAnalyticConstant_eta_bounds
  constructor <;> linarith

theorem selbergEtaZeta_30_bounds :
    (236700 / 100000 : ℝ) < selbergEtaZeta 30 ∧
      selbergEtaZeta 30 < (236778 / 100000 : ℝ) := by
  have hf : Nat.primeFactors 30 = {2, 3, 5} := by
    have h15 : Nat.primeFactors 15 = (Nat.primeFactors 3) ∪ (Nat.primeFactors 5) := Nat.primeFactors_mul (a := 3) (b := 5) (by norm_num) (by norm_num)
    have h30 : Nat.primeFactors 30 = (Nat.primeFactors 2) ∪ (Nat.primeFactors 15) := Nat.primeFactors_mul (a := 2) (b := 15) (by norm_num) (by norm_num)
    rw [h30, h15, (show Nat.Prime 2 by norm_num).primeFactors, (show Nat.Prime 3 by norm_num).primeFactors, (show Nat.Prime 5 by norm_num).primeFactors]
    decide
  rw [selbergEtaZeta_eq_neg_D, hf]
  norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hd := mertensWeightedAnalyticConstant_eta_bounds
  have h2 := eta_log_2
  have h3 := eta_log_3
  have h5 := eta_log_5
  constructor <;> linarith

theorem selbergEtaZeta_210_bounds :
    (264498 / 100000 : ℝ) < selbergEtaZeta 210 ∧
      selbergEtaZeta 210 < (264576 / 100000 : ℝ) := by
  have hf : Nat.primeFactors 210 = {2, 3, 5, 7} := by
    have h35 : Nat.primeFactors 35 = (Nat.primeFactors 5) ∪ (Nat.primeFactors 7) := Nat.primeFactors_mul (a := 5) (b := 7) (by norm_num) (by norm_num)
    have h105 : Nat.primeFactors 105 = (Nat.primeFactors 3) ∪ (Nat.primeFactors 35) := Nat.primeFactors_mul (a := 3) (b := 35) (by norm_num) (by norm_num)
    have h210 : Nat.primeFactors 210 = (Nat.primeFactors 2) ∪ (Nat.primeFactors 105) := Nat.primeFactors_mul (a := 2) (b := 105) (by norm_num) (by norm_num)
    rw [h210, h105, h35, (show Nat.Prime 2 by norm_num).primeFactors, (show Nat.Prime 3 by norm_num).primeFactors, (show Nat.Prime 5 by norm_num).primeFactors, (show Nat.Prime 7 by norm_num).primeFactors]
    decide
  rw [selbergEtaZeta_eq_neg_D, hf]
  norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hd := mertensWeightedAnalyticConstant_eta_bounds
  have h2 := eta_log_2
  have h3 := eta_log_3
  have h5 := eta_log_5
  have h7 := eta_log_7
  constructor <;> linarith

theorem selbergEtaZeta_30030_bounds :
    (306028 / 100000 : ℝ) < selbergEtaZeta 30030 ∧
      selbergEtaZeta 30030 < (306106 / 100000 : ℝ) := by
  have hf : Nat.primeFactors 30030 = {2, 3, 5, 7, 11, 13} := by
    have h143 : Nat.primeFactors 143 = (Nat.primeFactors 11) ∪ (Nat.primeFactors 13) := Nat.primeFactors_mul (a := 11) (b := 13) (by norm_num) (by norm_num)
    have h1001 : Nat.primeFactors 1001 = (Nat.primeFactors 7) ∪ (Nat.primeFactors 143) := Nat.primeFactors_mul (a := 7) (b := 143) (by norm_num) (by norm_num)
    have h5005 : Nat.primeFactors 5005 = (Nat.primeFactors 5) ∪ (Nat.primeFactors 1001) := Nat.primeFactors_mul (a := 5) (b := 1001) (by norm_num) (by norm_num)
    have h15015 : Nat.primeFactors 15015 = (Nat.primeFactors 3) ∪ (Nat.primeFactors 5005) := Nat.primeFactors_mul (a := 3) (b := 5005) (by norm_num) (by norm_num)
    have h30030 : Nat.primeFactors 30030 = (Nat.primeFactors 2) ∪ (Nat.primeFactors 15015) := Nat.primeFactors_mul (a := 2) (b := 15015) (by norm_num) (by norm_num)
    rw [h30030, h15015, h5005, h1001, h143, (show Nat.Prime 2 by norm_num).primeFactors, (show Nat.Prime 3 by norm_num).primeFactors, (show Nat.Prime 5 by norm_num).primeFactors, (show Nat.Prime 7 by norm_num).primeFactors, (show Nat.Prime 11 by norm_num).primeFactors, (show Nat.Prime 13 by norm_num).primeFactors]
    decide
  rw [selbergEtaZeta_eq_neg_D, hf]
  norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hd := mertensWeightedAnalyticConstant_eta_bounds
  have h2 := eta_log_2
  have h3 := eta_log_3
  have h5 := eta_log_5
  have h7 := eta_log_7
  have h11 := eta_log_11
  have h13 := eta_log_13
  constructor <;> linarith

end
end JacobsthalFormal
