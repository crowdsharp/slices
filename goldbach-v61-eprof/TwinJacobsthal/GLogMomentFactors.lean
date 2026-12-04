import TwinJacobsthal.QLogMomentFactors
import TwinJacobsthal.GLeadingPartialProducts

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- The positive prime-sum term controlling the first G-kernel logarithmic moment. -/
def gPrimeLogWeight (x : ℝ) : ℝ := 2*Real.log x/(x*(x-1))

def gPrimeLogTerm (n : ℕ) : ℝ :=
  if n.Prime ∧ 5≤n then gPrimeLogWeight (n:ℝ) else 0

def gPrimeLogPartial (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, gPrimeLogTerm n

def gLogMomentPrimeFactor (n : ℕ) : TrivSqZeroExt ℝ ℝ :=
  (gLeadingPrimeFactorNat n,-gLeadingPrimeFactorNat n*gPrimeLogTerm n)

theorem gPrimeLogWeight_nonneg {x : ℝ} (hx : 5≤x) : 0≤gPrimeLogWeight x := by
  exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
    (mul_nonneg (by linarith) (by linarith))

theorem gPrimeLogTerm_nonneg (n : ℕ) : 0≤gPrimeLogTerm n := by
  unfold gPrimeLogTerm
  split_ifs with h
  · exact gPrimeLogWeight_nonneg (by exact_mod_cast h.2)
  · rfl

/-- Exact cancellation of the G local factor in its logarithmic derivative. -/
theorem gPrimeLogWeight_factor {x : ℝ} (hx : 5≤x) :
    -gLeadingLocalFactor x*gPrimeLogWeight x=
      -2*(x-1)*Real.log x/(x^2*(x-2)) := by
  have h0 : x≠0 := by linarith
  have h1 : x-1≠0 := by linarith
  have h2 : x-2≠0 := by linarith
  unfold gLeadingLocalFactor gPrimeLogWeight
  field_simp
  ring

/-- The actual finite prime-power moment has the announced rational logarithmic factor. -/
theorem gLogMomentLift_prime_sum {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, logMomentLift gContourCorrection (p^k))=gLogMomentPrimeFactor p := by
  rw [logMomentLift_cubic_sum gContourCorrection p gContourCorrection_one
    (fun k => by simp [gContourCorrection_prime_pow_ge_four hp k])]
  by_cases h5 : 5≤p
  · have hpr : (5:ℝ)≤p := by exact_mod_cast h5
    have h0 : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
    have h2 : (p:ℝ)-2≠0 := by linarith
    have hfirst : gLeadingPrimeFactorNat p=gLeadingLocalFactor (p:ℝ) := by
      simp [gLeadingPrimeFactorNat, hp, h5]
    have hterm : gPrimeLogTerm p=gPrimeLogWeight (p:ℝ) := by
      simp [gPrimeLogTerm, hp, h5]
    apply TrivSqZeroExt.ext
    · simp only [logMomentLift, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one,
        TrivSqZeroExt.fst_mk, gLogMomentPrimeFactor, hfirst,
        gContourCorrection_prime hp h5, gContourCorrection_prime_square hp h5,
        gContourCorrection_prime_cube hp h5, Nat.cast_pow, gLeadingLocalFactor]
      field_simp
      ring
    · simp only [logMomentLift, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one,
        TrivSqZeroExt.snd_mk, gLogMomentPrimeFactor, hfirst, hterm,
        gPrimeLogWeight_factor hpr, gContourCorrection_prime hp h5,
        gContourCorrection_prime_square hp h5, gContourCorrection_prime_cube hp h5,
        Nat.cast_pow, Real.log_pow]
      field_simp
      ring
  · have hs := prime_lt_five_cases hp h5
    have h1 := gContourCorrection_small_prime_pow (k:=1) hs (by decide)
    simp only [pow_one] at h1
    apply TrivSqZeroExt.ext <;>
      simp [logMomentLift, gLogMomentPrimeFactor, gLeadingPrimeFactorNat, gPrimeLogTerm,
        hp, h5, h1,
        gContourCorrection_small_prime_pow (k:=2) hs (by decide),
        gContourCorrection_small_prime_pow (k:=3) hs (by decide)]

theorem gLogMomentPrimeFactor_of_not_prime {n : ℕ} (hn : ¬n.Prime) :
    gLogMomentPrimeFactor n=1 := by
  apply TrivSqZeroExt.ext <;>
    simp [gLogMomentPrimeFactor, gLeadingPrimeFactorNat, gPrimeLogTerm, hn]

/-- Both moment coordinates of the finite Euler product are explicit. -/
theorem gLogMomentPrimeFactor_prod (N : ℕ) :
    (∏ n ∈ Finset.range N, gLogMomentPrimeFactor n)=
      ((gLeadingPartialProduct N,-gLeadingPartialProduct N*gPrimeLogPartial N):TrivSqZeroExt ℝ ℝ) := by
  have h := logMomentPair_prod (Finset.range N) gLeadingPrimeFactorNat (fun n => -gPrimeLogTerm n)
  simpa only [logMomentPair, gLogMomentPrimeFactor, mul_neg, neg_mul, Finset.sum_neg_distrib,
    gLeadingPartialProduct, gPrimeLogPartial] using h

end
end TwinJacobsthal
