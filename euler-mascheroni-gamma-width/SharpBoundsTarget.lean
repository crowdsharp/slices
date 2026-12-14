import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring



/- Sharpened from ChubbyChaCha CrowdSharp record 47191 using the accelerated squeeze and harmonic block helpers. -/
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

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Euler–Mascheroni constant `γ = lim (H_n - log n)` lies in
    a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def EulerMascheroniGammaWidthBound (W : ℝ) : Prop :=
  ∃ (γ : ℝ) (lo hi : ℚ),
    Filter.Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1)) - Real.log (n + 1))
      Filter.atTop (nhds γ) ∧
    (lo : ℝ) ≤ γ ∧ γ ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

end SharpBounds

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

private theorem combine_harmonic_bounds {a b : ℕ} {x y u v : ℝ}
    (h : x ≤ (100000000000000000000000000000 : ℝ) * (harmonic a : ℝ) ∧ (100000000000000000000000000000 : ℝ) * (harmonic a : ℝ) ≤ y)
    (h' : u ≤ (100000000000000000000000000000 : ℝ) * ((harmonic (a+b) : ℝ) - (harmonic a : ℝ)) ∧
      (100000000000000000000000000000 : ℝ) * ((harmonic (a+b) : ℝ) - (harmonic a : ℝ)) ≤ v) :
    x + u ≤ (100000000000000000000000000000 : ℝ) * (harmonic (a+b) : ℝ) ∧
      (100000000000000000000000000000 : ℝ) * (harmonic (a+b) : ℝ) ≤ y+v := by
  constructor <;> linarith only [h.1, h.2, h'.1, h'.2]

private theorem harmonicPrefix0 :
    (0 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 0 : ℝ) ∧ 100000000000000000000000000000 * (harmonic 0 : ℝ) ≤ 0 := by
  norm_num [harmonic]

set_option maxRecDepth 16000 in
private theorem harmonicBlock0 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 0 1024 = 750917567227813383337707283266 := rfl

private theorem harmonicPrefix1 :
    (750917567227813383337707283266 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 1024 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 1024 : ℝ) ≤ 750917567227813383337707284290 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 0 1024
  rw [harmonicBlock0] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 0) (b := 1024) harmonicPrefix0 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock1 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 1024 1024 = 69290309953958297938388764380 := rfl

private theorem harmonicPrefix2 :
    (820207877181771681276096047646 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 2048 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 2048 : ℝ) ≤ 820207877181771681276096049694 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 1024 1024
  rw [harmonicBlock1] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 1024) (b := 1024) harmonicPrefix1 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock2 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 2048 1024 = 40538373893772784914687894332 := rfl

private theorem harmonicPrefix3 :
    (860746251075544466190783941978 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 3072 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 3072 : ℝ) ≤ 860746251075544466190783945050 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 2048 1024
  rw [harmonicBlock2] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 2048) (b := 1024) harmonicPrefix2 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock3 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 3072 1024 = 28764138621087821002885250752 := rfl

private theorem harmonicPrefix4 :
    (889510389696632287193669192730 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 4096 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 4096 : ℝ) ≤ 889510389696632287193669196826 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 3072 1024
  rw [harmonicBlock3] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 3072) (b := 1024) harmonicPrefix3 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock4 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 4096 1024 = 22311913903984908154866315557 := rfl

private theorem harmonicPrefix5 :
    (911822303600617195348535508287 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 5120 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 5120 : ℝ) ≤ 911822303600617195348535513407 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 4096 1024
  rw [harmonicBlock4] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 4096) (b := 1024) harmonicPrefix4 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock5 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 5120 1024 = 18230528172362290516179846609 := rfl

private theorem harmonicPrefix6 :
    (930052831772979485864715354896 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 6144 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 6144 : ℝ) ≤ 930052831772979485864715361040 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 5120 1024
  rw [harmonicBlock5] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 5120) (b := 1024) harmonicPrefix5 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock6 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 6144 1024 = 15413905466889502275040256456 := rfl

private theorem harmonicPrefix7 :
    (945466737239868988139755611352 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 7168 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 7168 : ℝ) ≤ 945466737239868988139755618520 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 6144 1024
  rw [harmonicBlock6] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 6144) (b := 1024) harmonicPrefix6 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock7 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 7168 1024 = 13352267369661857066270718900 := rfl

private theorem harmonicPrefix8 :
    (958819004609530845206026330252 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 8192 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 8192 : ℝ) ≤ 958819004609530845206026338444 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 7168 1024
  rw [harmonicBlock7] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 7168) (b := 1024) harmonicPrefix7 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock8 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 8192 1024 = 11777625423297269283064783686 := rfl

private theorem harmonicPrefix9 :
    (970596630032828114489091113938 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 9216 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 9216 : ℝ) ≤ 970596630032828114489091123154 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 8192 1024
  rw [harmonicBlock8] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 8192) (b := 1024) harmonicPrefix8 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock9 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 9216 1024 = 10535509049702189765861748427 := rfl

private theorem harmonicPrefix10 :
    (981132139082530304254952862365 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 10240 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 10240 : ℝ) ≤ 981132139082530304254952872605 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 9216 1024
  rw [harmonicBlock9] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 9216) (b := 1024) harmonicPrefix9 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock10 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 10240 1024 = 9530574102179841796163285302 := rfl

private theorem harmonicPrefix11 :
    (990662713184710146051116147667 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 11264 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 11264 : ℝ) ≤ 990662713184710146051116158931 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 10240 1024
  rw [harmonicBlock10] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 10240) (b := 1024) harmonicPrefix10 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock11 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 11264 1024 = 8700767799415661249815875944 := rfl

private theorem harmonicPrefix12 :
    (999363480984125807300932023611 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 12288 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 12288 : ℝ) ≤ 999363480984125807300932035899 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 11264 1024
  rw [harmonicBlock11] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 11264) (b := 1024) harmonicPrefix11 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock12 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 12288 1024 = 8003957774716485654682319805 := rfl

private theorem harmonicPrefix13 :
    (1007367438758842292955614343416 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 13312 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 13312 : ℝ) ≤ 1007367438758842292955614356728 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 12288 1024
  rw [harmonicBlock12] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 12288) (b := 1024) harmonicPrefix12 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock13 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 13312 1024 = 7410528935449072310317343524 := rfl

private theorem harmonicPrefix14 :
    (1014777967694291365265931686940 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 14336 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 14336 : ℝ) ≤ 1014777967694291365265931701276 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 13312 1024
  rw [harmonicBlock13] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 13312) (b := 1024) harmonicPrefix13 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock14 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 14336 1024 = 6899054639040299181847273207 := rfl

private theorem harmonicPrefix15 :
    (1021677022333331664447778960147 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 15360 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 15360 : ℝ) ≤ 1021677022333331664447778975507 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 14336 1024
  rw [harmonicBlock14] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 14336) (b := 1024) harmonicPrefix14 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock15 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 15360 1024 = 6453648667513468988046083451 := rfl

private theorem harmonicPrefix16 :
    (1028130671000845133435825043598 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 16384 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 16384 : ℝ) ≤ 1028130671000845133435825059982 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 15360 1024
  rw [harmonicBlock15] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 15360) (b := 1024) harmonicPrefix15 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock16 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 16384 1024 = 6062282670022869487670737998 := rfl

private theorem harmonicPrefix17 :
    (1034192953670868002923495781596 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 17408 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 17408 : ℝ) ≤ 1034192953670868002923495799004 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 16384 1024
  rw [harmonicBlock16] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 16384) (b := 1024) harmonicPrefix16 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock17 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 17408 1024 = 5715681817929512492095453657 := rfl

private theorem harmonicPrefix18 :
    (1039908635488797515415591235253 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 18432 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 18432 : ℝ) ≤ 1039908635488797515415591253685 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 17408 1024
  rw [harmonicBlock17] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 17408) (b := 1024) harmonicPrefix17 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock18 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 18432 1024 = 5406579357246272966373212701 := rfl

private theorem harmonicPrefix19 :
    (1045315214846043788381964447954 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 19456 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 19456 : ℝ) ≤ 1045315214846043788381964467410 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 18432 1024
  rw [harmonicBlock18] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 18432) (b := 1024) harmonicPrefix18 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock19 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 19456 1024 = 5129200945835691519047973275 := rfl

private theorem harmonicPrefix20 :
    (1050444415791879479901012421229 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 20480 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 20480 : ℝ) ≤ 1050444415791879479901012441709 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 19456 1024
  rw [harmonicBlock19] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 19456) (b := 1024) harmonicPrefix19 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock20 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 20480 1024 = 4878900161349882418918312443 := rfl

private theorem harmonicPrefix21 :
    (1055323315953229362319930733672 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 21504 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 21504 : ℝ) ≤ 1055323315953229362319930755176 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 20480 1024
  rw [harmonicBlock20] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 20480) (b := 1024) harmonicPrefix20 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock21 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 21504 1024 = 4651895876508078901559930554 := rfl

private theorem harmonicPrefix22 :
    (1059975211829737441221490664226 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 22528 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 22528 : ℝ) ≤ 1059975211829737441221490686754 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 21504 1024
  rw [harmonicBlock21] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 21504) (b := 1024) harmonicPrefix21 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock22 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 22528 1024 = 4445079760209420182778038058 := rfl

private theorem harmonicPrefix23 :
    (1064420291589946861404268702284 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 23552 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 23552 : ℝ) ≤ 1064420291589946861404268725836 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 22528 1024
  rw [harmonicBlock22] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 22528) (b := 1024) harmonicPrefix22 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock23 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 23552 1024 = 4255872986357257898141652128 := rfl

private theorem harmonicPrefix24 :
    (1068676164576304119302410354412 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 24576 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 24576 : ℝ) ≤ 1068676164576304119302410378988 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 23552 1024
  rw [harmonicBlock23] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 23552) (b := 1024) harmonicPrefix23 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock24 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 24576 1024 = 4082118072898893545481752081 := rfl

private theorem harmonicPrefix25 :
    (1072758282649203012847892106493 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 25600 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 25600 : ℝ) ≤ 1072758282649203012847892132093 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 24576 1024
  rw [harmonicBlock24] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 24576) (b := 1024) harmonicPrefix24 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock25 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 25600 1024 = 3921996196095139294029274565 := rfl

private theorem harmonicPrefix26 :
    (1076680278845298152141921381058 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 26624 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 26624 : ℝ) ≤ 1076680278845298152141921407682 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 25600 1024
  rw [harmonicBlock25] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 25600) (b := 1024) harmonicPrefix25 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock26 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 26624 1024 = 3773963243405797984971140314 := rfl

private theorem harmonicPrefix27 :
    (1080454242088703950126892521372 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 27648 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 27648 : ℝ) ≤ 1080454242088703950126892549020 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 26624 1024
  rw [harmonicBlock26] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 26624) (b := 1024) harmonicPrefix26 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock27 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 27648 1024 = 3636699830385336253792189307 := rfl

private theorem harmonicPrefix28 :
    (1084090941919089286380684710679 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 28672 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 28672 : ℝ) ≤ 1084090941919089286380684739351 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 27648 1024
  rw [harmonicBlock27] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 27648) (b := 1024) harmonicPrefix27 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock28 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 28672 1024 = 3509071848655182720221551826 := rfl

private theorem harmonicPrefix29 :
    (1087600013767744469100906262505 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 29696 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 29696 : ℝ) ≤ 1087600013767744469100906292201 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 28672 1024
  rw [harmonicBlock28] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 28672) (b := 1024) harmonicPrefix28 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock29 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 29696 1024 = 3390099043906012841400767888 := rfl

private theorem harmonicPrefix30 :
    (1090990112811650481942307030393 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 30720 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 30720 : ℝ) ≤ 1090990112811650481942307061113 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 29696 1024
  rw [harmonicBlock29] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 29696) (b := 1024) harmonicPrefix29 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock30 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 30720 1024 = 3278929779499381240601548278 := rfl

private theorem harmonicPrefix31 :
    (1094269042591149863182908578671 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 31744 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 31744 : ℝ) ≤ 1094269042591149863182908610415 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 30720 1024
  rw [harmonicBlock30] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 30720) (b := 1024) harmonicPrefix30 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock31 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 31744 1024 = 3174820610066615549184610091 := rfl

private theorem harmonicPrefix32 :
    (1097443863201216478732093188762 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 32768 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 32768 : ℝ) ≤ 1097443863201216478732093221530 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 31744 1024
  rw [harmonicBlock31] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 31744) (b := 1024) harmonicPrefix31 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock32 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 32768 1024 = 3077119628383872183743981189 := rfl

private theorem harmonicPrefix33 :
    (1100520982829600350915837169951 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 33792 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 33792 : ℝ) ≤ 1100520982829600350915837203743 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 32768 1024
  rw [harmonicBlock32] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 32768) (b := 1024) harmonicPrefix32 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock33 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 33792 1024 = 2985252796563098088068448738 := rfl

private theorem harmonicPrefix34 :
    (1103506235626163449003905618689 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 34816 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 34816 : ℝ) ≤ 1103506235626163449003905653505 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 33792 1024
  rw [harmonicBlock33] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 33792) (b := 1024) harmonicPrefix33 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock34 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 34816 1024 = 2898712655674648347092265364 := rfl

private theorem harmonicPrefix35 :
    (1106404948281838097350997884053 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 35840 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 35840 : ℝ) ≤ 1106404948281838097350997919893 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 34816 1024
  rw [harmonicBlock34] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 34816) (b := 1024) harmonicPrefix34 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock35 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 35840 1024 = 2817048944544888745038866996 := rfl

private theorem harmonicPrefix36 :
    (1109221997226382986096036751049 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 36864 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 36864 : ℝ) ≤ 1109221997226382986096036787913 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 35840 1024
  rw [harmonicBlock35] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 35840) (b := 1024) harmonicPrefix35 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock36 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 36864 1024 = 2739860761386931854084572849 := rfl

private theorem harmonicPrefix37 :
    (1111961857987769917950121323898 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 37888 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 37888 : ℝ) ≤ 1111961857987769917950121361786 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 36864 1024
  rw [harmonicBlock36] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 36864) (b := 1024) harmonicPrefix36 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock37 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 37888 1024 = 2666789980121488563513141092 := rfl

private theorem harmonicPrefix38 :
    (1114628647967891406513634464990 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 38912 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 38912 : ℝ) ≤ 1114628647967891406513634503902 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 37888 1024
  rw [harmonicBlock37] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 37888) (b := 1024) harmonicPrefix37 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock38 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 38912 1024 = 2597515693151919829073602855 := rfl

private theorem harmonicPrefix39 :
    (1117226163661043326342708067845 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 39936 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 39936 : ℝ) ≤ 1117226163661043326342708107781 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 38912 1024
  rw [harmonicBlock38] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 38912) (b := 1024) harmonicPrefix38 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock39 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 39936 1024 = 2531749498606845689434319445 := rfl

private theorem harmonicPrefix40 :
    (1119757913159650172032142387290 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 40960 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 40960 : ℝ) ≤ 1119757913159650172032142428250 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 39936 1024
  rw [harmonicBlock39] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 39936) (b := 1024) harmonicPrefix39 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock40 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 40960 1024 = 2469231486029539365075669241 := rfl

private theorem harmonicPrefix41 :
    (1122227144645679711397218056531 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 41984 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 41984 : ℝ) ≤ 1122227144645679711397218098515 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 40960 1024
  rw [harmonicBlock40] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 40960) (b := 1024) harmonicPrefix40 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock41 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 41984 1024 = 2409726802655212422095412502 := rfl

private theorem harmonicPrefix42 :
    (1124636871448334923819313469033 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 43008 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 43008 : ℝ) ≤ 1124636871448334923819313512041 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 41984 1024
  rw [harmonicBlock41] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 41984) (b := 1024) harmonicPrefix41 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock42 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 43008 1024 = 2353022704612458100152533590 := rfl

private theorem harmonicPrefix43 :
    (1126989894152947381919466002623 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 44032 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 44032 : ℝ) ≤ 1126989894152947381919466046655 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 43008 1024
  rw [harmonicBlock42] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 43008) (b := 1024) harmonicPrefix42 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock43 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 44032 1024 = 2298926014985963128192075298 := rfl

private theorem harmonicPrefix44 :
    (1129288820167933345047658077921 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 45056 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 45056 : ℝ) ≤ 1129288820167933345047658122977 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 44032 1024
  rw [harmonicBlock43] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 44032) (b := 1024) harmonicPrefix43 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock44 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 45056 1024 = 2247260924717084949756232249 := rfl

private theorem harmonicPrefix45 :
    (1131536081092650429997414310170 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 46080 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 46080 : ℝ) ≤ 1131536081092650429997414356250 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 45056 1024
  rw [harmonicBlock44] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 45056) (b := 1024) harmonicPrefix44 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock45 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 46080 1024 = 2197867083580120148569807090 := rfl

private theorem harmonicPrefix46 :
    (1133733948176230550145984117260 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 47104 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 47104 : ℝ) ≤ 1133733948176230550145984164364 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 46080 1024
  rw [harmonicBlock45] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 46080) (b := 1024) harmonicPrefix45 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock46 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 47104 1024 = 2150597937552814847082087269 := rfl

private theorem harmonicPrefix47 :
    (1135884546113783364993066204529 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 48128 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 48128 : ℝ) ≤ 1135884546113783364993066252657 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 47104 1024
  rw [harmonicBlock46] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 47104) (b := 1024) harmonicPrefix46 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock47 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 48128 1024 = 2105319276259147189097699337 := rfl

private theorem harmonicPrefix48 :
    (1137989865390042512182163903866 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 49152 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 49152 : ℝ) ≤ 1137989865390042512182163953018 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 48128 1024
  rw [harmonicBlock47] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 48128) (b := 1024) harmonicPrefix47 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock48 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 49152 1024 = 2061907960155693100739797060 := rfl

private theorem harmonicPrefix49 :
    (1140051773350198205282903700926 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 50176 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 50176 : ℝ) ≤ 1140051773350198205282903751102 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 49152 1024
  rw [harmonicBlock48] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 49152) (b := 1024) harmonicPrefix48 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock49 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 50176 1024 = 2020250802036081668955115533 := rfl

private theorem harmonicPrefix50 :
    (1142072024152234286951858816459 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 51200 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 51200 : ℝ) ≤ 1142072024152234286951858867659 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 50176 1024
  rw [harmonicBlock49] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 50176) (b := 1024) harmonicPrefix49 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock50 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 51200 1024 = 1980243581457098697130427916 := rfl

private theorem harmonicPrefix51 :
    (1144052267733691385648989244375 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 52224 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 52224 : ℝ) ≤ 1144052267733691385648989296599 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 51200 1024
  rw [harmonicBlock50] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 51200) (b := 1024) harmonicPrefix50 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock51 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 52224 1024 = 1941790174014706423542855933 := rfl

private theorem harmonicPrefix52 :
    (1145994057907706092072532100308 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 53248 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 53248 : ℝ) ≤ 1145994057907706092072532153556 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 52224 1024
  rw [harmonicBlock51] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 52224) (b := 1024) harmonicPrefix51 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock52 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 53248 1024 = 1904801780152822822011620968 := rfl

private theorem harmonicPrefix53 :
    (1147898859687858914894543721276 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 54272 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 54272 : ℝ) ≤ 1147898859687858914894543775548 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 53248 1024
  rw [harmonicBlock52] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 53248) (b := 1024) harmonicPrefix52 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock53 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 54272 1024 = 1869196240478749269496389546 := rfl

private theorem harmonicPrefix54 :
    (1149768055928337664164040110822 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 55296 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 55296 : ℝ) ≤ 1149768055928337664164040166118 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 54272 1024
  rw [harmonicBlock53] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 54272) (b := 1024) harmonicPrefix53 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock54 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 55296 1024 = 1834897426471730297534463343 := rfl

private theorem harmonicPrefix55 :
    (1151602953354809394461574574165 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 56320 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 56320 : ℝ) ≤ 1151602953354809394461574630485 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 55296 1024
  rw [harmonicBlock54] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 55296) (b := 1024) harmonicPrefix54 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock55 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 56320 1024 = 1801834697073484693273076701 := rfl

private theorem harmonicPrefix56 :
    (1153404788051882879154847650866 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 57344 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 57344 : ℝ) ≤ 1153404788051882879154847708210 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 56320 1024
  rw [harmonicBlock55] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 56320) (b := 1024) harmonicPrefix55 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock56 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 57344 1024 = 1769942412996589890727057896 := rfl

private theorem harmonicPrefix57 :
    (1155174730464879469045574708762 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 58368 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 58368 : ℝ) ≤ 1155174730464879469045574767130 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 57344 1024
  rw [harmonicBlock56] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 57344) (b := 1024) harmonicPrefix56 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock57 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 58368 1024 = 1739159501722746783849262488 := rfl

private theorem harmonicPrefix58 :
    (1156913889966602215829423971250 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 59392 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 59392 : ℝ) ≤ 1156913889966602215829424030642 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 58368 1024
  rw [harmonicBlock57] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 58368) (b := 1024) harmonicPrefix57 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock58 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 59392 1024 = 1709429067124260943952802337 := rfl

private theorem harmonicPrefix59 :
    (1158623319033726476773376773587 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 60416 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 60416 : ℝ) ≤ 1158623319033726476773376834003 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 59392 1024
  rw [harmonicBlock58] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 59392) (b := 1024) harmonicPrefix58 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock59 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 60416 1024 = 1680698038457941084819643148 := rfl

private theorem harmonicPrefix60 :
    (1160304017072184417858196416735 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 61440 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 61440 : ℝ) ≤ 1160304017072184417858196478175 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 60416 1024
  rw [harmonicBlock59] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 60416) (b := 1024) harmonicPrefix59 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock60 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 61440 1024 = 1652916854175083207040681953 := rfl

private theorem harmonicPrefix61 :
    (1161956933926359501065237098688 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 62464 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 62464 : ℝ) ≤ 1161956933926359501065237161152 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 61440 1024
  rw [harmonicBlock60] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 61440) (b := 1024) harmonicPrefix60 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock61 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 62464 1024 = 1626039176584023628384982228 := rfl

private theorem harmonicPrefix62 :
    (1163582973102943524693622080916 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 63488 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 63488 : ℝ) ≤ 1163582973102943524693622144404 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 62464 1024
  rw [harmonicBlock61] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 62464) (b := 1024) harmonicPrefix61 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock62 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 63488 1024 = 1600021633909174552464555237 := rfl

private theorem harmonicPrefix63 :
    (1165182994736852699246086636153 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 64512 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 64512 : ℝ) ≤ 1165182994736852699246086700665 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 63488 1024
  rw [harmonicBlock62] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 63488) (b := 1024) harmonicPrefix62 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]

set_option maxRecDepth 16000 in
private theorem harmonicBlock63 :
    CrowdSharpHarmonicBlocks.floorSum 100000000000000000000000000000 64512 1024 = 1574823586725951518398862781 := rfl

private theorem harmonicPrefix64 :
    (1166757818323578650764485498934 : ℝ) ≤ 100000000000000000000000000000 * (harmonic 65536 : ℝ) ∧
    100000000000000000000000000000 * (harmonic 65536 : ℝ) ≤ 1166757818323578650764485564470 := by
  have hb := CrowdSharpHarmonicBlocks.floorSum_bounds 100000000000000000000000000000 64512 1024
  rw [harmonicBlock63] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := combine_harmonic_bounds (a := 64512) (b := 1024) harmonicPrefix63 hb
  norm_num only [Nat.reduceAdd] at hc
  constructor <;> linarith only [hc.1, hc.2]


theorem sharper_euler_gamma :
    (5772156649015328606065117/10000000000000000000000000 : ℝ) ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ (5772156649015328606069643/10000000000000000000000000 : ℝ) := by
  have hlo : (110903548889591249506757139/10000000000000000000000000 : ℚ) ≤ 16 * CrowdSharpRationalLog.lower 2 35 +
      CrowdSharpRationalLog.lower 1 35 := by decide +kernel
  have hhi : 16 * CrowdSharpRationalLog.upper 2 35 + CrowdSharpRationalLog.upper 1 35 ≤
      (110903548889591249506757140/10000000000000000000000000 : ℚ) := by decide +kernel
  have hlog : (110903548889591249506757139/10000000000000000000000000 : ℝ) ≤ Real.log 65536 ∧ Real.log 65536 ≤ (110903548889591249506757140/10000000000000000000000000 : ℝ) := by
    have h := CrowdSharpRationalLog.scaled_bounds 16 35 (by norm_num) hlo hhi
    convert h using 1 <;> norm_num
  have hg : gammaLower 65536 ≤ Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant ≤ gammaUpper 65536 := gamma_accelerated_squeeze 65535
  dsimp only [gammaLower, gammaUpper] at hg
  norm_num only [Nat.cast_ofNat] at hg
  have hH := harmonicPrefix64
  constructor <;> linarith only [hlog.1, hlog.2, hg.1, hg.2, hH.1, hH.2]

end BrunTitchmarsh

namespace SharpBounds

theorem target_bound : EulerMascheroniGammaWidthBound (2263/5000000000000000000000000 : ℝ) := by
  refine ⟨Real.eulerMascheroniConstant, 5772156649015328606065117/10000000000000000000000000, 5772156649015328606069643/10000000000000000000000000,
    ?_, ?_, ?_, ?_⟩
  · simpa [harmonic, one_div] using Real.tendsto_harmonic_sub_log_add_one
  · convert BrunTitchmarsh.sharper_euler_gamma.1 using 1 <;> norm_num
  · convert BrunTitchmarsh.sharper_euler_gamma.2 using 1 <;> norm_num
  · norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
