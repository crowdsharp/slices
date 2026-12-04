import TwinJacobsthal.ContourLogMoments
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- A coefficient and its first logarithmic moment, in the dual-number ring. -/
def logMomentLift (f : ℕ → ℝ) (n : ℕ) : TrivSqZeroExt ℝ ℝ :=
  (f n, f n*Real.log (n:ℝ))

theorem logMomentLift_zero (f : ℕ → ℝ) (h0 : f 0=0) : logMomentLift f 0=0 := by
  apply TrivSqZeroExt.ext <;> simp [logMomentLift, h0]

theorem logMomentLift_one (f : ℕ → ℝ) (h1 : f 1=1) : logMomentLift f 1=1 := by
  apply TrivSqZeroExt.ext <;> simp [logMomentLift, h1]

/-- The logarithm's product rule makes the lifted function multiplicative. -/
theorem logMomentLift_mul (f : ℕ → ℝ) (h0 : f 0=0)
    (hmul : ∀ {m n}, m.Coprime n → f (m*n)=f m*f n)
    {m n : ℕ} (h : m.Coprime n) :
    logMomentLift f (m*n)=logMomentLift f m*logMomentLift f n := by
  by_cases hm : m=0
  · simp [hm, logMomentLift_zero f h0]
  by_cases hn : n=0
  · simp [hn, logMomentLift_zero f h0]
  have hmr : (m:ℝ)≠0 := by exact_mod_cast hm
  have hnr : (n:ℝ)≠0 := by exact_mod_cast hn
  apply TrivSqZeroExt.ext
  · simp [logMomentLift, hmul h]
  · simp only [logMomentLift, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mk,
      TrivSqZeroExt.snd_mk, op_smul_eq_smul, smul_eq_mul, hmul h, Nat.cast_mul,
      Real.log_mul hmr hnr]
    ring

theorem logMomentLift_norm_summable (f : ℕ → ℝ)
    (hf : Summable (fun n => ‖f n‖))
    (hlog : Summable (fun n => ‖kernelLogTerm f 1 n‖)) :
    Summable (fun n => ‖logMomentLift f n‖) := by
  simpa only [logMomentLift, TrivSqZeroExt.norm_def, TrivSqZeroExt.fst_mk,
    TrivSqZeroExt.snd_mk, kernelLogTerm, pow_one] using hf.add hlog

theorem logMomentLift_tsum (f : ℕ → ℝ)
    (hf : Summable (fun n => ‖f n‖))
    (hlog : Summable (fun n => ‖kernelLogTerm f 1 n‖)) :
    (∑' n, logMomentLift f n)=
      (kernelLogMoment f 0, kernelLogMoment f 1) := by
  have hs := (logMomentLift_norm_summable f hf hlog).of_norm.hasSum
  apply TrivSqZeroExt.ext
  · simpa only [logMomentLift, TrivSqZeroExt.fst_mk, kernelLogMoment_zero] using
      (TrivSqZeroExt.hasSum_fst ℝ hs).tsum_eq.symm
  · simpa only [logMomentLift, TrivSqZeroExt.snd_mk, kernelLogMoment, kernelLogTerm, pow_one] using
      (TrivSqZeroExt.hasSum_snd ℝ hs).tsum_eq.symm

/-- The ordinary and logarithmic Euler products are one convergent dual-number product. -/
theorem logMomentLift_eulerProduct (f : ℕ → ℝ) (h0 : f 0=0) (h1 : f 1=1)
    (hmul : ∀ {m n}, m.Coprime n → f (m*n)=f m*f n)
    (hf : Summable (fun n => ‖f n‖))
    (hlog : Summable (fun n => ‖kernelLogTerm f 1 n‖)) :
    HasProd (fun p : Nat.Primes => ∑' k : ℕ, logMomentLift f ((p:ℕ)^k))
      (kernelLogMoment f 0, kernelLogMoment f 1) := by
  rw [← logMomentLift_tsum f hf hlog]
  exact EulerProduct.eulerProduct_hasProd (logMomentLift_one f h1)
    (fun h => logMomentLift_mul f h0 hmul h) (logMomentLift_norm_summable f hf hlog)
    (logMomentLift_zero f h0)

/-- Cubic kernels have a finite local dual-number factor. -/
theorem logMomentLift_cubic_sum (f : ℕ → ℝ) (p : ℕ) (h1 : f 1=1)
    (hz : ∀ k, f (p^(k+4))=0) :
    (∑' k : ℕ, logMomentLift f (p^k))=
      1+logMomentLift f p+logMomentLift f (p^2)+logMomentLift f (p^3) := by
  have h : HasSum (fun k : ℕ => logMomentLift f (p^k))
      (∑ k ∈ Finset.range 4, logMomentLift f (p^k)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    have hk4 : 4≤k := by simpa using hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk4
    apply TrivSqZeroExt.ext <;> simp [logMomentLift, Nat.add_comm 4 j, hz j]
  simpa [Finset.sum_range_succ, logMomentLift_one f h1] using h.tsum_eq

end
end TwinJacobsthal
