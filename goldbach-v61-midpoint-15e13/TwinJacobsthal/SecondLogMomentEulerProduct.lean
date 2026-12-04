import TwinJacobsthal.LogMomentEulerProduct

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section
attribute [local instance 2000] Semiring.toModule Semiring.toOppositeModule
set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 200000

abbrev SecondLogMomentRing := TrivSqZeroExt (TrivSqZeroExt ℝ ℝ) (TrivSqZeroExt ℝ ℝ)

local instance : NormedCommRing (TrivSqZeroExt ℝ ℝ) := TrivSqZeroExt.instL1NormedCommRing
local instance : Module (TrivSqZeroExt ℝ ℝ) (TrivSqZeroExt ℝ ℝ) := Semiring.toModule
local instance : Module (TrivSqZeroExt ℝ ℝ)ᵐᵒᵖ (TrivSqZeroExt ℝ ℝ) := Semiring.toOppositeModule
local instance : CommRing SecondLogMomentRing := TrivSqZeroExt.commRing
local instance : NormedCommRing SecondLogMomentRing := TrivSqZeroExt.instL1NormedCommRing


/-- Two commuting square-zero directions retain the second logarithmic moment. -/
def secondLogMomentLift (f : ℕ → ℝ) (n : ℕ) : SecondLogMomentRing :=
  ((f n,f n*Real.log (n:ℝ)),(f n*Real.log (n:ℝ),f n*(Real.log (n:ℝ))^2))

def secondLogMomentValue (f : ℕ → ℝ) : SecondLogMomentRing :=
  ((kernelLogMoment f 0,kernelLogMoment f 1),(kernelLogMoment f 1,kernelLogMoment f 2))

theorem secondLogMomentLift_zero (f : ℕ → ℝ) (h0 : f 0=0) :
    secondLogMomentLift f 0=0 := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [secondLogMomentLift,h0]

theorem secondLogMomentLift_one (f : ℕ → ℝ) (h1 : f 1=1) :
    secondLogMomentLift f 1=1 := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [secondLogMomentLift,h1]

theorem secondLogMomentLift_mul (f : ℕ → ℝ) (h0 : f 0=0)
    (hmul : ∀ {m n}, m.Coprime n → f (m*n)=f m*f n)
    {m n : ℕ} (h : m.Coprime n) :
    secondLogMomentLift f (m*n)=secondLogMomentLift f m*secondLogMomentLift f n := by
  by_cases hm : m=0
  · simp [hm,secondLogMomentLift_zero f h0]
  by_cases hn : n=0
  · simp [hn,secondLogMomentLift_zero f h0]
  have hmr : (m:ℝ)≠0 := by exact_mod_cast hm
  have hnr : (n:ℝ)≠0 := by exact_mod_cast hn
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp only [secondLogMomentLift,TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk,TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add,op_smul_eq_smul,smul_eq_mul,hmul h,Nat.cast_mul,
      Real.log_mul hmr hnr] <;> ring

theorem secondLogMomentLift_norm_summable (f : ℕ → ℝ)
    (hf : Summable (fun n => ‖f n‖))
    (h1 : Summable (fun n => ‖kernelLogTerm f 1 n‖))
    (h2 : Summable (fun n => ‖kernelLogTerm f 2 n‖)) :
    Summable (fun n => ‖secondLogMomentLift f n‖) := by
  simpa only [secondLogMomentLift,TrivSqZeroExt.norm_def,TrivSqZeroExt.fst_mk,
    TrivSqZeroExt.snd_mk,kernelLogTerm,pow_one] using (hf.add h1).add (h1.add h2)

theorem secondLogMomentLift_tsum (f : ℕ → ℝ)
    (hf : Summable (fun n => ‖f n‖))
    (h1 : Summable (fun n => ‖kernelLogTerm f 1 n‖))
    (h2 : Summable (fun n => ‖kernelLogTerm f 2 n‖)) :
    (∑' n,secondLogMomentLift f n)=secondLogMomentValue f := by
  have hs := (secondLogMomentLift_norm_summable f hf h1 h2).of_norm.hasSum
  have hfst := TrivSqZeroExt.hasSum_fst (TrivSqZeroExt ℝ ℝ) hs
  have hsnd := TrivSqZeroExt.hasSum_snd (TrivSqZeroExt ℝ ℝ) hs
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · simpa only [secondLogMomentLift,secondLogMomentValue,TrivSqZeroExt.fst_mk,
      kernelLogMoment_zero] using (TrivSqZeroExt.hasSum_fst ℝ hfst).tsum_eq.symm
  · simpa only [secondLogMomentLift,secondLogMomentValue,TrivSqZeroExt.fst_mk,
      TrivSqZeroExt.snd_mk,kernelLogMoment,kernelLogTerm,pow_one] using
      (TrivSqZeroExt.hasSum_snd ℝ hfst).tsum_eq.symm
  · simpa only [secondLogMomentLift,secondLogMomentValue,TrivSqZeroExt.fst_mk,
      TrivSqZeroExt.snd_mk,kernelLogMoment,kernelLogTerm,pow_one] using
      (TrivSqZeroExt.hasSum_fst ℝ hsnd).tsum_eq.symm
  · simpa only [secondLogMomentLift,secondLogMomentValue,TrivSqZeroExt.snd_mk,
      kernelLogMoment,kernelLogTerm] using (TrivSqZeroExt.hasSum_snd ℝ hsnd).tsum_eq.symm

theorem secondLogMomentLift_eulerProduct (f : ℕ → ℝ) (h0 : f 0=0) (h1 : f 1=1)
    (hmul : ∀ {m n}, m.Coprime n → f (m*n)=f m*f n)
    (hf : Summable (fun n => ‖f n‖))
    (hlog1 : Summable (fun n => ‖kernelLogTerm f 1 n‖))
    (hlog2 : Summable (fun n => ‖kernelLogTerm f 2 n‖)) :
    HasProd (fun p : Nat.Primes => ∑' k : ℕ,secondLogMomentLift f ((p:ℕ)^k))
      (secondLogMomentValue f) := by
  rw [← secondLogMomentLift_tsum f hf hlog1 hlog2]
  exact EulerProduct.eulerProduct_hasProd (secondLogMomentLift_one f h1)
    (fun h => secondLogMomentLift_mul f h0 hmul h)
    (secondLogMomentLift_norm_summable f hf hlog1 hlog2) (secondLogMomentLift_zero f h0)

theorem secondLogMomentLift_cubic_sum (f : ℕ → ℝ) (p : ℕ) (h1 : f 1=1)
    (hz : ∀ k, f (p^(k+4))=0) :
    (∑' k : ℕ,secondLogMomentLift f (p^k))=
      1+secondLogMomentLift f p+secondLogMomentLift f (p^2)+secondLogMomentLift f (p^3) := by
  have h : HasSum (fun k : ℕ => secondLogMomentLift f (p^k))
      (∑ k ∈ Finset.range 4,secondLogMomentLift f (p^k)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    have hk4 : 4≤k := by simpa using hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk4
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
      simp [secondLogMomentLift,Nat.add_comm 4 j,hz j]
  simpa [Finset.sum_range_succ,secondLogMomentLift_one f h1] using h.tsum_eq

end
end TwinJacobsthal
