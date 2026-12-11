/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ju/b45-jurkat-richert-linear-sieve-f3-parity-ratio/ (exclude .lake/) -/

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B19LpwExpGammaWidthBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B19LpwExpGammaWidthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lp/b19-lpw-exp-gamma-width/ (exclude .lake/) -/

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.ExponentialBounds

/- @donor: rational-scaled-log-enclosure | Two-sided rational bounds for logarithms via the atanh series and powers of two. -/
section CrowdSharpDonor
namespace CrowdSharpRationalLog

/-- The first `terms` terms of the atanh expansion of the logarithm. -/
def lower (q : ℚ) (terms : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range terms, ((q - 1) / (q + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℕ)

/-- The lower sum plus a geometric majorant of the remaining terms. -/
def upper (q : ℚ) (terms : ℕ) : ℚ :=
  lower q terms + 2 * ((q - 1) / (q + 1)) ^ (2 * terms + 1) /
    (1 - ((q - 1) / (q + 1)) ^ 2)

private theorem transform {q : ℚ} (hq : 1 ≤ q) :
    let z : ℝ := ((q : ℝ) - 1) / ((q : ℝ) + 1)
    0 ≤ z ∧ z < 1 ∧ (1 + z) / (1 - z) = (q : ℝ) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  refine ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).2 (by linarith), ?_⟩
  field_simp
  ring

theorem lower_le_log {q : ℚ} (hq : 1 ≤ q) (terms : ℕ) :
    (lower q terms : ℝ) ≤ Real.log (q : ℝ) := by
  obtain ⟨hz₀, hz₁, ratio⟩ := transform hq
  have h := Real.sum_range_le_log_div hz₀ hz₁ terms
  rw [ratio] at h
  unfold lower
  push_cast
  linarith only [h]

theorem log_le_upper {q : ℚ} (hq : 1 ≤ q) (terms : ℕ) :
    Real.log (q : ℝ) ≤ (upper q terms : ℝ) := by
  obtain ⟨hz₀, hz₁, ratio⟩ := transform hq
  have h := Real.log_div_le_sum_range_add hz₀ hz₁ terms
  rw [ratio] at h
  unfold upper lower
  push_cast
  rw [mul_div_assoc]
  linarith only [h]

theorem scaled_bounds (k terms : ℕ) {q lo hi : ℚ} (hq : 1 ≤ q)
    (hlo : lo ≤ k * lower 2 terms + lower q terms)
    (hhi : k * upper 2 terms + upper q terms ≤ hi) :
    (lo : ℝ) ≤ Real.log ((2 : ℝ) ^ k * q) ∧ Real.log ((2 : ℝ) ^ k * q) ≤ hi := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) hq)
  rw [Real.log_mul (by positivity) hq₀.ne', Real.log_pow]
  have hlo' := (Rat.cast_le (K := ℝ)).2 hlo
  have hhi' := (Rat.cast_le (K := ℝ)).2 hhi
  push_cast at hlo' hhi'
  have h₂ : (1 : ℚ) ≤ 2 := by norm_num
  exact ⟨hlo'.trans (add_le_add
      (mul_le_mul_of_nonneg_left (lower_le_log h₂ terms) (Nat.cast_nonneg k))
      (lower_le_log hq terms)),
    (add_le_add (mul_le_mul_of_nonneg_left (log_le_upper h₂ terms) (Nat.cast_nonneg k))
      (log_le_upper hq terms)).trans hhi'⟩

example : (0.69314718055994 : ℝ) ≤ Real.log 2 := by
  have h : (69314718055994 / 10^14 : ℚ) ≤ lower 2 18 := by decide +kernel
  have h' := ((Rat.cast_le (K := ℝ)).2 h).trans
    (lower_le_log (by norm_num : (1 : ℚ) ≤ 2) 18)
  norm_num at h' ⊢
  exact h'

end CrowdSharpRationalLog
end CrowdSharpDonor
/- @end_donor -/

/- @donor: scaled-harmonic-block-enclosure | Bounds any finite harmonic block by a structural sum of rounded reciprocals. -/
section CrowdSharpDonor
namespace CrowdSharpHarmonicBlocks

def floorSum (scale start : ℕ) : ℕ → ℕ
  | 0 => 0
  | count + 1 => floorSum scale start count + scale / (start + count + 1)

theorem floorSum_bounds (scale start count : ℕ) :
    (floorSum scale start count : ℝ) ≤
        (scale : ℝ) * ((harmonic (start + count) : ℝ) - (harmonic start : ℝ)) ∧
      (scale : ℝ) * ((harmonic (start + count) : ℝ) - (harmonic start : ℝ)) ≤
        (floorSum scale start count : ℝ) + count := by
  induction count with
  | zero => simp [floorSum]
  | succ count ih =>
    let k := start + count + 1
    have hk : 0 < k := by dsimp [k]; omega
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hlo : (↑(scale / k) : ℝ) ≤ (scale : ℝ) / k := by
      apply (le_div_iff₀ hk').2
      exact_mod_cast Nat.div_mul_le_self scale k
    have hceil : scale < (scale / k + 1) * k := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm (scale / k) k]
      have hd := Nat.div_add_mod scale k
      have hm := Nat.mod_lt scale hk
      omega
    have hhi : (scale : ℝ) / k ≤ (↑(scale / k) : ℝ) + 1 := by
      apply (div_le_iff₀ hk').2
      exact_mod_cast hceil.le
    rw [show start + (count + 1) = start + count + 1 by omega, harmonic_succ, floorSum]
    push_cast
    rw [div_eq_mul_inv] at hlo hhi
    dsimp only [k] at hlo hhi
    push_cast at hlo hhi
    exact ⟨by linarith only [hlo, ih.1], by linarith only [hhi, ih.2]⟩

example : floorSum 100 1 2 = 83 := rfl

end CrowdSharpHarmonicBlocks
end CrowdSharpDonor
/- @end_donor -/


-- Accelerated Euler bounds adapted from the accepted Oppermann Pass 17 proof.
namespace BrunTitchmarsh
open Filter Topology

noncomputable def gammaStep (t : ℝ) : ℝ :=
  t/2+(1/2)*(t/(1+t))+(1/12)*(t/(1+t))^2-t^2/12
noncomputable def gammaErrorUpper (t : ℝ) : ℝ := Real.log (1+t)-gammaStep t
noncomputable def gammaErrorLower (t : ℝ) : ℝ :=
  (t^4-(t/(1+t))^4)/120-gammaErrorUpper t

theorem gammaErrorUpper_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt gammaErrorUpper (t^4/(6*(1+t)^3)) t := by
  have hn : 1+t ≠ 0 := by positivity
  have hi := hasDerivAt_id t
  have ha := hi.const_add 1
  have hr := hi.div ha hn
  have hs := (((hi.div_const 2).add (hr.const_mul (1/2))).add
    ((hr.pow 2).const_mul (1/12))).sub ((hi.pow 2).div_const 12)
  convert (ha.log hn).sub hs using 1
  · funext x
    rfl
  · simp only [id_eq, Pi.pow_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply]
    norm_num
    field_simp [hn] <;> ring

theorem gammaErrorLower_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt gammaErrorLower (t^6*(t^2+5*t+5)/(30*(1+t)^5)) t := by
  have hn : 1+t ≠ 0 := by positivity
  have hi := hasDerivAt_id t
  have hr := hi.div (hi.const_add 1) hn
  convert (((hi.pow 4).sub (hr.pow 4)).div_const 120).sub (gammaErrorUpper_deriv ht) using 1
  · funext x
    rfl
  · simp only [id_eq, Pi.pow_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply]
    norm_num
    field_simp [hn] <;> ring

theorem gammaErrorUpper_pos {t : ℝ} (ht : 0 < t) : 0 < gammaErrorUpper t := by
  have hmono : StrictMonoOn gammaErrorUpper (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro x hx
      exact (gammaErrorUpper_deriv hx).continuousAt.continuousWithinAt
    · intro x hx
      have hxpos : 0 < x := by simpa using hx
      rw [(gammaErrorUpper_deriv hxpos.le).deriv]
      positivity
  have h := hmono (by simp) ht.le ht
  simpa [gammaErrorUpper, gammaStep] using h

theorem gammaErrorLower_pos {t : ℝ} (ht : 0 < t) : 0 < gammaErrorLower t := by
  have hmono : StrictMonoOn gammaErrorLower (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro x hx
      exact (gammaErrorLower_deriv hx).continuousAt.continuousWithinAt
    · intro x hx
      have hxpos : 0 < x := by simpa using hx
      rw [(gammaErrorLower_deriv hxpos.le).deriv]
      positivity
  have h := hmono (by simp) ht.le ht
  simpa [gammaErrorLower, gammaErrorUpper, gammaStep] using h

noncomputable def gammaUpper (n : ℕ) : ℝ :=
  (harmonic n : ℝ)-Real.log n-(1/2)*(n : ℝ)⁻¹+(1/12)*((n : ℝ)⁻¹)^2
noncomputable def gammaLower (n : ℕ) : ℝ :=
  gammaUpper n-(1/120)*((n : ℝ)⁻¹)^4

theorem gammaUpper_step {n : ℕ} (hn : 0 < n) : gammaUpper (n+1) < gammaUpper n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (n : ℝ)+1 ≠ 0 := by positivity
  have h := gammaErrorUpper_pos (inv_pos.mpr hnR)
  have he : Real.log (1+(n : ℝ)⁻¹) = Real.log ((n : ℝ)+1)-Real.log n := by
    rw [← Real.log_div hp hnR.ne']
    congr 1
    field_simp
  dsimp [gammaErrorUpper, gammaStep] at h
  rw [he] at h
  unfold gammaUpper
  rw [harmonic_succ]
  push_cast
  have hrat : (n : ℝ)⁻¹/(1+(n : ℝ)⁻¹) = ((n : ℝ)+1)⁻¹ := by field_simp
  rw [hrat] at h
  nlinarith

theorem gammaLower_step {n : ℕ} (hn : 0 < n) : gammaLower n < gammaLower (n+1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (n : ℝ)+1 ≠ 0 := by positivity
  have h := gammaErrorLower_pos (inv_pos.mpr hnR)
  have he : Real.log (1+(n : ℝ)⁻¹) = Real.log ((n : ℝ)+1)-Real.log n := by
    rw [← Real.log_div hp hnR.ne']
    congr 1
    field_simp
  dsimp [gammaErrorLower, gammaErrorUpper, gammaStep] at h
  rw [he] at h
  unfold gammaLower gammaUpper
  rw [harmonic_succ]
  push_cast
  have hrat : (n : ℝ)⁻¹/(1+(n : ℝ)⁻¹) = ((n : ℝ)+1)⁻¹ := by field_simp
  rw [hrat] at h
  nlinarith

theorem gammaUpper_tendsto : Tendsto gammaUpper atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (Real.tendsto_harmonic_sub_log.sub (hi.const_mul (1/2))).add
    ((hi.pow 2).const_mul (1/12))
  convert h using 1 <;> first | rfl | (funext t; rfl) | norm_num

theorem gammaLower_tendsto : Tendsto gammaLower atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  convert gammaUpper_tendsto.sub ((hi.pow 4).const_mul (1/120)) using 1 <;> first | rfl | (funext t; rfl) | norm_num

theorem gamma_accelerated_squeeze (n : ℕ) :
    gammaLower (n+1) ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ gammaUpper (n+1) := by
  have hm : StrictMono (fun n : ℕ => gammaLower (n+1)) :=
    strictMono_nat_of_lt_succ (fun n => gammaLower_step (Nat.succ_pos n))
  have ha : StrictAnti (fun n : ℕ => gammaUpper (n+1)) :=
    strictAnti_nat_of_succ_lt (fun n => gammaUpper_step (Nat.succ_pos n))
  exact ⟨hm.monotone.ge_of_tendsto (gammaLower_tendsto.comp (tendsto_add_atTop_nat 1)) n,
    ha.antitone.le_of_tendsto (gammaUpper_tendsto.comp (tendsto_add_atTop_nat 1)) n⟩

set_option maxRecDepth 20000 in
private theorem harmonicBlock0 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000 0 1024 = 750917567227813383337223 := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem harmonicBlock1 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000 1024 1024 = 69290309953958297937875 := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem harmonicBlock2 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000 2048 1024 = 40538373893772784914167 := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem harmonicBlock3 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000 3072 1024 = 28764138621087821002372 := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem harmonicBlock4 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000 4096 1024 = 22311913903984908154373 := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem harmonicBlock5 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000 5120 1024 = 18230528172362290515676 := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem harmonicBlock6 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000 6144 1024 = 15413905466889502274535 := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem harmonicBlock7 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000 7168 1024 = 13352267369661857065753 := by
  decide +kernel

private theorem harmonic8192_bounds :
    (958819004609530845201974/100000000000000000000000 : ℝ) ≤ (harmonic 8192 : ℝ) ∧
      (harmonic 8192 : ℝ) ≤ (958819004609530845210166/100000000000000000000000 : ℝ) := by
  have h0 := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000 0 1024
  rw [harmonicBlock0] at h0
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, harmonic_zero, Rat.cast_zero, sub_zero] at h0
  have h1 := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000 1024 1024
  rw [harmonicBlock1] at h1
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, harmonic_zero, Rat.cast_zero, sub_zero] at h1
  have h2 := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000 2048 1024
  rw [harmonicBlock2] at h2
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, harmonic_zero, Rat.cast_zero, sub_zero] at h2
  have h3 := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000 3072 1024
  rw [harmonicBlock3] at h3
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, harmonic_zero, Rat.cast_zero, sub_zero] at h3
  have h4 := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000 4096 1024
  rw [harmonicBlock4] at h4
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, harmonic_zero, Rat.cast_zero, sub_zero] at h4
  have h5 := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000 5120 1024
  rw [harmonicBlock5] at h5
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, harmonic_zero, Rat.cast_zero, sub_zero] at h5
  have h6 := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000 6144 1024
  rw [harmonicBlock6] at h6
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, harmonic_zero, Rat.cast_zero, sub_zero] at h6
  have h7 := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000 7168 1024
  rw [harmonicBlock7] at h7
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, harmonic_zero, Rat.cast_zero, sub_zero] at h7
  constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]

theorem euler_gamma_bounds50 :
    (0.577215664901532860 : ℝ) ≤ Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant ≤ 0.577215664901532863 := by
  have hlog : (9.010913347279289022424 : ℝ) ≤ Real.log 8192 ∧
      Real.log 8192 ≤ 9.010913347279289022425 := by
    have h := CrowdSharpRationalLog.scaled_bounds 13 28
      (q := 1) (lo := 9.010913347279289022424) (hi := 9.010913347279289022425)
      (by norm_num) (by decide +kernel) (by decide +kernel)
    convert h using 1 <;> norm_num
  have hg : gammaLower 8192 ≤ Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant ≤ gammaUpper 8192 := gamma_accelerated_squeeze 8191
  dsimp only [gammaLower, gammaUpper] at hg
  have hH := harmonic8192_bounds
  norm_num only [Nat.cast_ofNat] at hg
  constructor <;> linarith only [hlog.1, hlog.2, hg.1, hg.2, hH.1, hH.2]

end BrunTitchmarsh

namespace CrowdSharpExpGamma
open Real

theorem exp_gamma_endpoints :
    1.781072417990197984 ≤ exp eulerMascheroniConstant ∧ exp eulerMascheroniConstant ≤ 1.781072417990197990 := by
  obtain ⟨hl, hu⟩ := BrunTitchmarsh.euler_gamma_bounds50
  constructor
  · apply le_trans _ (exp_le_exp.mpr hl)
    have h := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.577215664901532860) 20
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  · apply le_trans (exp_le_exp.mpr hu) _
    have h := exp_bound' (x := 0.577215664901532863) (by norm_num) (by norm_num) (n := 20) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]

end CrowdSharpExpGamma

namespace SharpBounds

/-- Jurkat–Richert Linear Sieve Upper Function F(3) = 2 e^γ / 3 ≤ C (Exact Parity-Barrier Factor ≈ 1.187382) (`2 * exp(gamma) / 3 <= C  (6/5 -> sharp 1.187381612...)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := 2 * Real.exp Real.eulerMascheroniConstant / 3
  u ≤ C

theorem target_bound : target_pred (178107241799019799/150000000000000000) := by
  unfold target_pred
  linarith only [CrowdSharpExpGamma.exp_gamma_endpoints.2]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
