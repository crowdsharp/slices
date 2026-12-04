import Goldbach.Rung1JointCapData

/-! The computed source cap, not a replacement constant, controls the actual
joint-count extraction. Positivity of the full second-stage score is not asserted. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung1
open FixedPoint ArithmeticSupports SelbergCounting

def sourceK : ℝ := (jointCap.lo : ℝ)/(10^15 : ℝ)

theorem sourceK_positive : 0 < sourceK :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 19/10) jointCap_ge_nineteen_tenths

theorem computed_component_caps {N a b : ℕ} (hmax : (N : ℝ) ≤ sourceTop)
    (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ N) :
    sourceK ≤ ((5 : ℕ)+1)-(Real.log (a : ℝ)+Real.log (b : ℝ))/sourceA ∧
    sourceK ≤ ((3 : ℕ)+1)-Real.log (a : ℝ)/sourceA ∧
    sourceK ≤ ((3 : ℕ)+1)-Real.log (b : ℝ)/sourceA := by
  have hk : sourceK ≤ min (4-Real.log sourceTop/sourceA) (6-2*Real.log (sourceTop/2)/sourceA) := by
    simpa only [sourceK,Int.cast_pow,Int.cast_ofNat] using
      (contains_bounds (by norm_num : (0 : ℤ) < 10^15) jointCap_sound).1
  have hk3 := hk.trans (min_le_left _ _)
  have hk5 := hk.trans (min_le_right _ _)
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hsum : (a : ℝ)+(b : ℝ) ≤ sourceTop :=
    (by exact_mod_cast hs : (a : ℝ)+(b : ℝ) ≤ N).trans hmax
  have hla := Real.log_le_log har (show (a : ℝ) ≤ sourceTop by linarith)
  have hlb := Real.log_le_log hbr (show (b : ℝ) ≤ sourceTop by linarith)
  have hp : (a : ℝ)*(b : ℝ) ≤ (sourceTop/2)^2 := by
    nlinarith [sq_nonneg ((a : ℝ)-(b : ℝ))]
  have hprod := Real.log_le_log (mul_pos har hbr) hp
  rw [Real.log_mul har.ne' hbr.ne',Real.log_pow] at hprod
  norm_num at hprod
  have hleft := div_le_div_of_nonneg_right hla sourceA_positive.le
  have hright := div_le_div_of_nonneg_right hlb sourceA_positive.le
  have htotal := div_le_div_of_nonneg_right hprod sourceA_positive.le
  norm_num
  exact ⟨by linarith,by linarith,by linarith⟩

theorem computed_deleted_score_le_count (N c r L : ℕ) (hc : 1 ≤ c) (hmax : (N : ℝ) ≤ sourceTop)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    LogGridDP.Rung0.deletedRichertScore N c r L sourceA sourceK ≤
      (cleanJointCount N c 6 r L LogGridDP.Rung0.primes.toFinset 5 3 3 : ℝ) := by
  have hsum (t : ℕ) (ht : t < L) : (6*t+r)+(N-c*(6*t+r)) ≤ N := by
    have hl := Nat.le_mul_of_pos_left (6*t+r) hc
    have hu := hw t ht
    omega
  have hcaps (t : ℕ) (ht : t < L) := computed_component_caps hmax (ha t ht) (hb t ht) (hsum t ht)
  exact LogGridDP.Rung0.deleted_score_le_clean_count N c r L 5 3 3 hc sourceK_positive hw ha hb hcop
    (fun t ht => (hcaps t ht).1) (fun t ht => (hcaps t ht).2.1) (fun t ht => (hcaps t ht).2.2)

end Rung1
end SourcePower
end Goldbach
