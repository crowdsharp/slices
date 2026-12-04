import TwinJacobsthal.LogMomentEulerProduct
import TwinJacobsthal.QCoefficientPartialProducts

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- A dual-number factor with scalar and relative logarithmic coordinates. -/
def logMomentPair (a b : ℝ) : TrivSqZeroExt ℝ ℝ := (a,a*b)

/-- Multiplication adds the relative logarithmic coordinates. -/
theorem logMomentPair_mul (a b c d : ℝ) :
    logMomentPair a b*logMomentPair c d=logMomentPair (a*c) (b+d) := by
  apply TrivSqZeroExt.ext
  · rfl
  · simp only [TrivSqZeroExt.snd_mul, logMomentPair, TrivSqZeroExt.fst_mk,
      TrivSqZeroExt.snd_mk, op_smul_eq_smul, smul_eq_mul]
    ring

theorem logMomentPair_prod {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∏ i ∈ s, logMomentPair (a i) (b i))=
      logMomentPair (∏ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply TrivSqZeroExt.ext <;> simp [logMomentPair]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, logMomentPair_mul, Finset.prod_insert hi,
      Finset.sum_insert hi]

/-- The positive prime-sum term controlling the first Q-kernel logarithmic moment. -/
def qPrimeLogWeight (x : ℝ) : ℝ := 6*Real.log x/((x-1)*(x^2+2))

def qPrimeLogTerm (n : ℕ) : ℝ :=
  if n.Prime ∧ 5≤n then qPrimeLogWeight (n:ℝ) else 0

def qPrimeLogPartial (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, qPrimeLogTerm n

def qLogMomentPrimeFactor (n : ℕ) : TrivSqZeroExt ℝ ℝ :=
  (qLeadingPrimeFactorNat n,-qLeadingPrimeFactorNat n*qPrimeLogTerm n)

theorem qPrimeLogWeight_nonneg {x : ℝ} (hx : 5≤x) : 0≤qPrimeLogWeight x := by
  exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
    (mul_nonneg (by linarith) (by positivity))

theorem qPrimeLogTerm_nonneg (n : ℕ) : 0≤qPrimeLogTerm n := by
  unfold qPrimeLogTerm
  split_ifs with h
  · exact qPrimeLogWeight_nonneg (by exact_mod_cast h.2)
  · rfl

/-- Exact cancellation of the Q local factor in its logarithmic derivative. -/
theorem qPrimeLogWeight_factor {x : ℝ} (hx : 5≤x) :
    -qLeadingLocalFactor x*qPrimeLogWeight x=
      -6*(x-1)*Real.log x/(x^3*(x-2)) := by
  have h0 : x≠0 := by linarith
  have h1 : x-1≠0 := by linarith
  have h2 : x-2≠0 := by linarith
  have hs : x^2+2≠0 := by positivity
  unfold qLeadingLocalFactor qPrimeLogWeight
  field_simp
  ring

/-- The actual finite prime-power moment has the announced rational logarithmic factor. -/
theorem qLogMomentLift_prime_sum {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, logMomentLift qContourNormalized (p^k))=qLogMomentPrimeFactor p := by
  rw [logMomentLift_cubic_sum qContourNormalized p qContourNormalized_one
    (fun k => by simp [qContourNormalized, qContourCorrection_prime_pow_ge_four hp k])]
  by_cases h5 : 5≤p
  · have hpr : (5:ℝ)≤p := by exact_mod_cast h5
    have h0 : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
    have h2 : (p:ℝ)-2≠0 := by linarith
    have hfirst : qLeadingPrimeFactorNat p=qLeadingLocalFactor (p:ℝ) := by
      simp [qLeadingPrimeFactorNat, hp, h5]
    have hterm : qPrimeLogTerm p=qPrimeLogWeight (p:ℝ) := by
      simp [qPrimeLogTerm, hp, h5]
    apply TrivSqZeroExt.ext
    · simp only [logMomentLift, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one,
        TrivSqZeroExt.fst_mk, qLogMomentPrimeFactor, hfirst, qContourNormalized,
        qContourCorrection_prime hp h5, qContourCorrection_prime_square hp h5,
        qContourCorrection_prime_cube hp h5, Nat.cast_pow, qLeadingLocalFactor]
      field_simp
      ring
    · simp only [logMomentLift, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one,
        TrivSqZeroExt.snd_mk, qLogMomentPrimeFactor, hfirst, hterm,
        qPrimeLogWeight_factor hpr, qContourNormalized, qContourCorrection_prime hp h5,
        qContourCorrection_prime_square hp h5, qContourCorrection_prime_cube hp h5,
        Nat.cast_pow, Real.log_pow]
      field_simp
      ring
  · have hs := prime_lt_five_cases hp h5
    have h1 := qContourCorrection_small_prime_pow (k:=1) hs (by decide)
    simp only [pow_one] at h1
    apply TrivSqZeroExt.ext <;>
      simp [logMomentLift, qLogMomentPrimeFactor, qLeadingPrimeFactorNat, qPrimeLogTerm,
        hp, h5, qContourNormalized, h1,
        qContourCorrection_small_prime_pow (k:=2) hs (by decide),
        qContourCorrection_small_prime_pow (k:=3) hs (by decide)]

theorem qLogMomentPrimeFactor_of_not_prime {n : ℕ} (hn : ¬n.Prime) :
    qLogMomentPrimeFactor n=1 := by
  apply TrivSqZeroExt.ext <;>
    simp [qLogMomentPrimeFactor, qLeadingPrimeFactorNat, qPrimeLogTerm, hn]

/-- Both moment coordinates of the finite Euler product are explicit. -/
theorem qLogMomentPrimeFactor_prod (N : ℕ) :
    (∏ n ∈ Finset.range N, qLogMomentPrimeFactor n)=
      ((qLeadingPartialProduct N,-qLeadingPartialProduct N*qPrimeLogPartial N):TrivSqZeroExt ℝ ℝ) := by
  have h := logMomentPair_prod (Finset.range N) qLeadingPrimeFactorNat (fun n => -qPrimeLogTerm n)
  simpa only [logMomentPair, qLogMomentPrimeFactor, mul_neg, neg_mul, Finset.sum_neg_distrib,
    qLeadingPartialProduct, qPrimeLogPartial] using h

end
end TwinJacobsthal
