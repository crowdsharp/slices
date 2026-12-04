import JacobsthalFormal.EulerGammaCertificatesV233
import JacobsthalFormal.FastSharpLogV226
import BrunTitchmarsh.AcceleratedGamma

namespace BrunTitchmarsh
open JacobsthalFormal JacobsthalLean
set_option Elab.async false
set_option maxHeartbeats 0

theorem gammaH8192_sound47 : Encloses gammaH8192Iv (harmonic 8192 : ℝ) := by
  have h0 : Encloses (NIV.ofNat 0) (harmonic 0 : ℝ) := by simpa using encloses_ofNat 0
  have h1 := encloses_harmonicAccEval (start := 0) (count := 1024) h0 gammaH8192_step0_checked
  have h2 := encloses_harmonicAccEval (start := 1024) (count := 1024) h1 gammaH8192_step1_checked
  have h3 := encloses_harmonicAccEval (start := 2048) (count := 1024) h2 gammaH8192_step2_checked
  have h4 := encloses_harmonicAccEval (start := 3072) (count := 1024) h3 gammaH8192_step3_checked
  have h5 := encloses_harmonicAccEval (start := 4096) (count := 1024) h4 gammaH8192_step4_checked
  have h6 := encloses_harmonicAccEval (start := 5120) (count := 1024) h5 gammaH8192_step5_checked
  have h7 := encloses_harmonicAccEval (start := 6144) (count := 1024) h6 gammaH8192_step6_checked
  have h8 := encloses_harmonicAccEval (start := 7168) (count := 1024) h7 gammaH8192_step7_checked
  exact h8

theorem gammaMid8192_encloses47 : Encloses gammaMid8192Iv (eulerMidSeq 8192) := by
  have hc := gammaMid8192_checked
  unfold gammaMid8192Eval at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some'] at hc
  obtain ⟨l, hl, s, hs, f, hf, ho⟩ := hc
  have hmid := encloses_sub (encloses_sub gammaH8192_sound47 (encloses_sharpLogPosNat hl) hs)
    (encloses_frac hf) ho
  simpa only [eulerMidSeq, Nat.cast_one, Nat.cast_ofNat,
    show (2 : ℝ)*8192=16384 by norm_num] using hmid

theorem euler_gamma_bounds47 :
    (577215664901523/1000000000000000 : ℝ) < Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant < (577215664901538/1000000000000000 : ℝ) := by
  have hm := gammaMid8192_encloses47
  have hg := gamma_accelerated_squeeze 8191
  change gammaLower 8192 ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ gammaUpper 8192 at hg
  dsimp only [Encloses,gammaMid8192Iv,eulerMidSeq] at hm
  dsimp only [gammaLower,gammaUpper] at hg
  generalize (harmonic 8192 : ℝ)=H at hm hg
  norm_num [ivScale] at hm hg
  constructor <;> linarith [hm.1,hm.2,hg.1,hg.2]

end BrunTitchmarsh
