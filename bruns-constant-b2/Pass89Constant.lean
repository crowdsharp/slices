import Pass74Eta
import Pass73Bounds

namespace TwinBrunSieve.Certificate89
open Certificate70 Certificate73 JacobsthalFormal JacobsthalLean BrunTitchmarsh Filter Topology
attribute [local irreducible] twinPrefix eulerConstant primePowerCorrection coprimeBasePrimes

private theorem loss_le {n : ℕ} (hn : 3001999≤n) :
    twinPrefix n - twinPrefix (n+1) ≤ mertensWeightedCorrection (n+1)/18 := by
  rw [twinPrefix_step,mertensWeightedCorrection]
  split_ifs with hp
  · let x : ℝ := ((n+1:ℕ):ℝ)
    have hx : 3002000 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 3002000≤n+1)
    have hx0 : 0<x := by linarith
    have hx1 : 0<x-1 := by linarith
    have hl : 14 ≤ Real.log x := by
      have hb : (2:ℝ)^21 ≤ x := by norm_num; linarith
      have h := Real.log_le_log (by positivity : 0<(2:ℝ)^21) hb
      rw [Real.log_pow] at h
      norm_num at h
      linarith only [h,Real.log_two_gt_d9]
    have hprod := mul_le_mul_of_nonneg_right hl hx1.le
    have he : (3/4:ℝ)*18*x ≤ Real.log x*(x-1) := by linarith
    have hu : twinPrefix n ≤ 3/4 := (twinPrefix_antitone (by omega : 3≤n)).trans (by linarith only [initial_prefix])
    rw [prefixFactor,if_neg (by omega : n+1≠2)]
    change twinPrefix n-twinPrefix n*(x*(x-2)/(x-1)^2) ≤ Real.log x/(x*(x-1))/18
    calc
      _ = twinPrefix n/(x-1)^2 := by field_simp; ring
      _ ≤ (3/4)/(x-1)^2 := div_le_div_of_nonneg_right hu (sq_nonneg _)
      _ = ((3/4)*18*x/(x-1))/(x*(x-1))/18 := by field_simp; ring
      _ ≤ _ := by gcongr; exact (div_le_iff₀ hx1).2 he
  · simp

private theorem bounded_loss (k : ℕ) :
    twinPrefix 3001999 - twinPrefix (3001999+k) ≤
      (primePowerCorrection (3001999+k)-primePowerCorrection 3001999)/18 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let n := 3001999+k
    have h := loss_le (n:=n) (by dsimp [n]; omega)
    have he : primePowerCorrection (n+1)=primePowerCorrection n + mertensWeightedCorrection (n+1) := by
      rw [← mertensWeightedCorrection_prefix,Finset.sum_range_succ,mertensWeightedCorrection_prefix]
    change twinPrefix 3001999-twinPrefix (n+1) ≤ (primePowerCorrection (n+1)-primePowerCorrection 3001999)/18
    change twinPrefix 3001999-twinPrefix n ≤ (primePowerCorrection n-primePowerCorrection 3001999)/18 at ih
    rw [he]
    linarith only [ih,h]

theorem sharp_prefix_tail :
    twinPrefix 3001999 - twinConstant/2 ≤ weightedPrimeCorrectionTail 3001999/18 := by
  have hl : Tendsto (fun n : ℕ => twinPrefix 3001999 - twinPrefix n) atTop
      (𝓝 (twinPrefix 3001999 - twinConstant/2)) := by
    rw [← eulerConstant_eq_manuscript]
    exact tendsto_const_nhds.sub twinPrefix_tendsto
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop 3001999] with n hn
  have he := bounded_loss (n-3001999)
  rw [Nat.add_sub_of_le hn] at he
  have ht := weightedPrimeCorrectionTail_nonneg (n:ℝ)
  simp only [weightedPrimeCorrectionTail,Nat.floor_natCast,Nat.floor_ofNat] at ht ⊢
  linarith only [ht,he]

theorem manuscript_constant_interval :
    (132032359:ℝ)/10^8 < twinConstant ∧ twinConstant < (132032366:ℝ)/10^8 := by
  have hp := donor_prefix_lower (N:=3001999) (by decide)
  rw [floored_all] at hp
  norm_num only [Nat.cast_ofNat] at hp
  exact ⟨by linarith only [hp,sharp_prefix_tail,Certificate74.prime_tail_upper],constant_upper_v31⟩
end TwinBrunSieve.Certificate89
