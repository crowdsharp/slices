import CoordinatorV40Denominator112
import Pass90ExactMajorant
import Pass90EnclosureRefined
import Pass70Strict

namespace TwinBrunSieve.Certificate112Counts
open Certificate112V40
open Certificate53 Certificate68 Certificate69 Certificate76 Certificate111Quarter
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem v40_interval_majorants : IntervalFourierMajorants (89870714/10^8) :=
  intervalFourierMajorants_of_actual_energy
    (actualMajorantEnergyBound_mono Certificate90Vaaler.sharp_global_energy
      Certificate90Vaaler.refined_vaaler_energy_interval.2.le)

noncomputable def v40IntervalSieveBound (Q y : ℝ) : ℝ :=
  1 / fiveRoughCostSum Q (fun q => y/6+(89870714/10^8)/fareyRadiusStar Q q)

theorem v40_cutoff_positive {y : ℝ} (hy : 0 < y) : 0 < v40Cutoff y :=
  Real.rpow_pos_of_pos (div_pos hy v40_scale_positive) _

/-- The explicit sum is definitionally the manuscript's weightedFiveRoughJ at θ = 1.11. -/
noncomputable abbrev v40KernelSum (y : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 ⌊v40Cutoff y⌋₊,
    (fiveRoughSieve q : ℝ) * linearWeight (111/100) ((q : ℝ)/v40Cutoff y)

theorem cost_positive {Q L : ℝ} (hQ : 1 ≤ Q) (hL : 0 ≤ L) {q : ℕ}
    (hq : q ∈ fiveRoughModuli Q) : 0 < L + (89870714/10^8)/fareyRadiusStar Q q := by
  have hpos := fareyRadiusStar_pos
    (by exact_mod_cast (Nat.succ_le_iff.mp (mem_fiveRoughModuli.mp hq).1) : (0:ℝ) < q)
    (fiveRoughModuli_le_cutoff (by linarith) hq)
  positivity

theorem v40IntervalSieveBound_pos {Q y : ℝ} (hQ : 1 ≤ Q) (hy : 0 ≤ y) :
    0 < v40IntervalSieveBound Q y := by
  apply one_div_pos.mpr
  exact fiveRoughCostSum_positive hQ _ (fun _ h => cost_positive hQ (by positivity) h)

theorem fareyCost_inverse {y : ℝ} (hy : 0 < y) {q : ℕ}
    (hq : (q:ℝ) ≤ v40Cutoff y) :
    1/(y/6 + (89870714/10^8)/fareyRadiusStar (v40Cutoff y) q) =
      (6/y)*linearWeight (111/100) ((q:ℝ)/v40Cutoff y) := by
  have hQ := v40_cutoff_positive hy
  have hD : 0 < 2*v40Cutoff y - q := by linarith
  have hqv : (q:ℝ)/v40Cutoff y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hQ.le,(div_le_one hQ).mpr hq⟩
  have hs : y = v40Scale*(v40Cutoff y)^2 := by
    have hs : (v40Cutoff y)^2=y/v40Scale := by
      rw [v40Cutoff,← Real.rpow_mul_natCast (div_nonneg hy.le v40_scale_positive.le)]
      norm_num
    rw [hs]
    norm_num [v40Scale]
    field_simp [v40_scale_positive.ne']
    <;> ring
  have hr : 2*((q:ℝ)/v40Cutoff y)/((111/100)*(2-(q:ℝ)/v40Cutoff y)) =
      2*q/((111/100)*(2*v40Cutoff y-q)) := by
    generalize v40Cutoff y = R at hQ hD ⊢
    have hz : 2-(q:ℝ)/R ≠ 0 := by
      intro hz
      have : 2*R = q := (eq_div_iff hQ.ne').mp (by linarith)
      linarith
    field_simp
    <;> ring
  rw [linearWeight_eq_inverse (by norm_num) (by norm_num) hqv, hr,
    div_eq_mul_inv (89870714/10^8), fareyRadiusStar_inv]
  have hcost : y/6+(89870714/10^8)*(2*(q:ℝ)*(v40Cutoff y)^2/(2*v40Cutoff y-q)) =
      (y/6)*(1+2*q/((111/100)*(2*v40Cutoff y-q))) := by
    generalize v40Cutoff y = R at hs hD ⊢
    rw [hs]
    norm_num [v40Scale]
    field_simp
    <;> ring
  rw [hcost, one_div, mul_inv_rev, inv_div, mul_comm]

theorem normalized_sum_eq {y : ℝ} (hy : 0 < y) :
    fiveRoughCostSum (v40Cutoff y) (fun q => y/6+(89870714/10^8)/fareyRadiusStar (v40Cutoff y) q)
      = (6/y)*v40KernelSum y := by
  unfold fiveRoughCostSum v40KernelSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hu : (q:ℝ) ≤ v40Cutoff y :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le (v40_cutoff_positive hy).le)
  rw [div_eq_mul_one_div (fiveRoughSieve q : ℝ), fareyCost_inverse hy hu]
  ring

theorem v40KernelSum_pos {y : ℝ} (hy : v40Scale ≤ y) : 0 < v40KernelSum y := by
  have hy0 := v40_scale_positive.trans_le hy
  have hQ := v40_cutoff_ge_one hy
  have hp := fiveRoughCostSum_positive hQ _ (fun q h => cost_positive hQ (by positivity : 0 ≤ y/6) h)
  rw [normalized_sum_eq hy0] at hp
  exact pos_of_mul_pos_right hp (by positivity)

theorem v40IntervalSieveBound_eq_kernel {y : ℝ} (hy : 0 < y) :
    v40IntervalSieveBound (v40Cutoff y) y = y/(6*v40KernelSum y) := by
  rw [v40IntervalSieveBound, normalized_sum_eq hy]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
  ring

theorem strict_reciprocal_cost {Q L y : ℝ} (hQ : 1 ≤ Q) (hL : 0 ≤ L) (hLy : L < y/6) :
    1/fiveRoughCostSum Q (fun q => L+(89870714/10^8)/fareyRadiusStar Q q) < v40IntervalSieveBound Q y := by
  have hy : 0 ≤ y/6 := hL.trans hLy.le
  apply one_div_lt_one_div_of_lt (fiveRoughCostSum_positive hQ _ (fun q h => cost_positive hQ hy h))
  rw [fiveRoughCostSum_eq_filtered, fiveRoughCostSum_eq_filtered]
  apply Finset.sum_lt_sum_of_nonempty ⟨1,one_mem_fiveRoughModuli hQ⟩
  intro q hq
  exact div_lt_div_of_pos_left (fiveRoughSieve_positive_on_moduli hq)
    (cost_positive hQ hL hq) (add_lt_add_right hLy _)

theorem large_interval_card_strict {x y Q : ℝ} (hy : 0 ≤ y) (hQ : 3 ≤ Q) :
    ((largeTwinPrimeInterval x y Q).card : ℝ) < v40IntervalSieveBound Q y := by
  classical
  let s := largeTwinPrimeInterval x y Q
  have hQ1 : 1 ≤ Q := by linarith
  by_cases hs : s.Nonempty
  · have hp : ∀ p ∈ s, p.Prime ∧ (p+2).Prime ∧ 3 < p := by
      intro p hps
      obtain ⟨hmem,habove⟩ := mem_largeTwinPrimeInterval.mp hps
      obtain ⟨hp,hp2,_,_⟩ := mem_twinPrimeInterval.mp hmem
      exact ⟨hp,hp2,by exact_mod_cast hQ.trans_lt habove⟩
    have hL := twinCenterSpan_nonneg hQ hs
    have h := fixedCutoff_interval_card_of_majorants v40_interval_majorants (by norm_num) hQ1
      hL (s.image twinPrimeCenter)
      (by
        intro n hn
        obtain ⟨p,hps,rfl⟩ := Finset.mem_image.mp hn
        exact twinPrimeCenter_mem_compressed (mem_largeTwinPrimeInterval.mp hps).1 (hp p hps).2.2)
      (by
        intro n hn
        obtain ⟨p,hps,rfl⟩ := Finset.mem_image.mp hn
        exact twinPrimeCenter_sifted (hp p hps).1 (hp p hps).2.1 (hp p hps).2.2
          (mem_largeTwinPrimeInterval.mp hps).2)
    rw [twinPrimeCenters_card s hp] at h
    exact h.trans_lt (strict_reciprocal_cost hQ1 hL (twinCenterSpan_lt x y))
  · change (s.card : ℝ) < _
    rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.cast_zero]
    exact v40IntervalSieveBound_pos hQ1 hy

theorem all_starts_exact_correction {x y Q : ℝ} (hy : 0 ≤ y) (hQ : 3 ≤ Q) :
    ((twinPrimeInterval x y).card : ℝ) < v40IntervalSieveBound Q y +
      (if x < 3 ∧ 3 ≤ x+y then (1:ℝ) else 0) + ((smallTwinPrimeInterval x y Q).card : ℝ) := by
  have h := large_interval_card_strict (x:=x) hy hQ
  rw [twinPrimeInterval_card_partition hQ]
  push_cast
  split_ifs <;> norm_num at * <;> linarith

theorem v40_kernel_sum_eq (y : ℝ) :
    v40KernelSum y = weightedFiveRoughJ (111/100) (v40Cutoff y) := rfl

end TwinBrunSieve.Certificate112Counts
