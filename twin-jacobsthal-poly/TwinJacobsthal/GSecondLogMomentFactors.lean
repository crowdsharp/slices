import TwinJacobsthal.SecondLogMomentEulerProduct
import TwinJacobsthal.GLogCoefficientPrimeSum

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section
attribute [local instance 2000] Semiring.toModule Semiring.toOppositeModule
set_option maxHeartbeats 0
local instance : NormedCommRing (TrivSqZeroExt ℝ ℝ) := TrivSqZeroExt.instL1NormedCommRing
local instance : Module (TrivSqZeroExt ℝ ℝ) (TrivSqZeroExt ℝ ℝ) := Semiring.toModule
local instance : Module (TrivSqZeroExt ℝ ℝ)ᵐᵒᵖ (TrivSqZeroExt ℝ ℝ) := Semiring.toOppositeModule
local instance : CommRing SecondLogMomentRing := TrivSqZeroExt.commRing
local instance : NormedCommRing SecondLogMomentRing := TrivSqZeroExt.instL1NormedCommRing


/-- The second relative coordinate has its squared first coordinate removed. -/
def secondLogMomentPair (a b c : ℝ) : SecondLogMomentRing :=
  ((a,a*b),(a*b,a*(b^2+c)))

theorem secondLogMomentPair_mul (a b c d e f : ℝ) :
    secondLogMomentPair a b c*secondLogMomentPair d e f=
      secondLogMomentPair (a*d) (b+e) (c+f) := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp only [secondLogMomentPair,TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk,TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add,op_smul_eq_smul,smul_eq_mul] <;> ring

theorem secondLogMomentPair_prod {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) :
    (∏ i ∈ s,secondLogMomentPair (a i) (b i) (c i))=
      secondLogMomentPair (∏ i ∈ s,a i) (∑ i ∈ s,b i) (∑ i ∈ s,c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [secondLogMomentPair]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,ih,secondLogMomentPair_mul,Finset.prod_insert hi,
      Finset.sum_insert hi,Finset.sum_insert hi]

def gPrimeSecondLogWeight (x : ℝ) : ℝ :=
  2*(Real.log x)^2*(4*x^2-5*x+2)/(x^2*(x-1)^2)
def gPrimeSecondLogTerm (n : ℕ) : ℝ :=
  if n.Prime ∧ 5≤n then gPrimeSecondLogWeight (n:ℝ) else 0
def gPrimeSecondLogPartial (N : ℕ) : ℝ := ∑ n ∈ Finset.range N,gPrimeSecondLogTerm n

def gSecondLogMomentPrimeFactor (n : ℕ) : SecondLogMomentRing :=
  secondLogMomentPair (gLeadingPrimeFactorNat n) (-gPrimeLogTerm n) (-gPrimeSecondLogTerm n)

theorem gPrimeSecondLogWeight_nonneg {x : ℝ} (hx : 5≤x) : 0≤gPrimeSecondLogWeight x := by
  unfold gPrimeSecondLogWeight
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (by positivity)
  nlinarith

theorem gPrimeSecondLogTerm_nonneg (n : ℕ) : 0≤gPrimeSecondLogTerm n := by
  unfold gPrimeSecondLogTerm
  split_ifs with h
  · exact gPrimeSecondLogWeight_nonneg (by exact_mod_cast h.2)
  · rfl

theorem gPrimeSecondLogWeight_factor {x : ℝ} (hx : 5≤x) :
    gLeadingLocalFactor x*((gPrimeLogWeight x)^2-gPrimeSecondLogWeight x)=
      -2*(4*x-5)*(Real.log x)^2/(x^2*(x-2)) := by
  have h0 : x≠0 := by linarith
  have h1 : x-1≠0 := by linarith
  have h2 : x-2≠0 := by linarith
  unfold gLeadingLocalFactor gPrimeLogWeight gPrimeSecondLogWeight
  field_simp
  ring

theorem gSecondLogMomentLift_prime_sum {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ,secondLogMomentLift gContourCorrection (p^k))=gSecondLogMomentPrimeFactor p := by
  rw [secondLogMomentLift_cubic_sum gContourCorrection p gContourCorrection_one
    (fun k => by simp [gContourCorrection_prime_pow_ge_four hp k])]
  by_cases h5 : 5≤p
  · have hpr : (5:ℝ)≤p := by exact_mod_cast h5
    have h0 : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
    have h1 : (p:ℝ)-1≠0 := by linarith
    have h2 : (p:ℝ)-2≠0 := by linarith
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
      simp only [secondLogMomentLift,gSecondLogMomentPrimeFactor,secondLogMomentPair,
        TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_one,
        TrivSqZeroExt.snd_one,TrivSqZeroExt.fst_zero,TrivSqZeroExt.snd_zero,
        TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk,gLeadingPrimeFactorNat,
        gPrimeLogTerm,gPrimeSecondLogTerm,if_pos (show p.Prime ∧ 5≤p from ⟨hp,h5⟩),
        gContourCorrection_prime hp h5,gContourCorrection_prime_square hp h5,
        gContourCorrection_prime_cube hp h5,Nat.cast_pow,Real.log_pow,
        gLeadingLocalFactor,gPrimeLogWeight,gPrimeSecondLogWeight] <;> field_simp <;> ring
  · have hs := prime_lt_five_cases hp h5
    have h1 := gContourCorrection_small_prime_pow (k:=1) hs (by decide)
    simp only [pow_one] at h1
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
      simp [secondLogMomentLift,gSecondLogMomentPrimeFactor,secondLogMomentPair,
        gLeadingPrimeFactorNat,gPrimeLogTerm,gPrimeSecondLogTerm,hp,h5,h1,
        gContourCorrection_small_prime_pow (k:=2) hs (by decide),
        gContourCorrection_small_prime_pow (k:=3) hs (by decide)]

theorem gSecondLogMomentPrimeFactor_of_not_prime {n : ℕ} (hn : ¬n.Prime) :
    gSecondLogMomentPrimeFactor n=1 := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [gSecondLogMomentPrimeFactor,secondLogMomentPair,gLeadingPrimeFactorNat,
      gPrimeLogTerm,gPrimeSecondLogTerm,hn]

theorem gSecondLogMomentPrimeFactor_prod (N : ℕ) :
    (∏ n ∈ Finset.range N,gSecondLogMomentPrimeFactor n)=
      secondLogMomentPair (gLeadingPartialProduct N) (-gPrimeLogPartial N)
        (-gPrimeSecondLogPartial N) := by
  have h := secondLogMomentPair_prod (Finset.range N) gLeadingPrimeFactorNat
    (fun n => -gPrimeLogTerm n) (fun n => -gPrimeSecondLogTerm n)
  simpa only [gSecondLogMomentPrimeFactor,Finset.sum_neg_distrib,gLeadingPartialProduct,
    gPrimeLogPartial,gPrimeSecondLogPartial] using h

end
end TwinJacobsthal
