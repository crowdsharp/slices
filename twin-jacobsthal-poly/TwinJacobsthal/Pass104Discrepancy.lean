import TwinJacobsthal.Pass104Window
open Goldbach Goldbach.ArithmeticSupports Set
namespace TwinJacobsthal.Pass104
noncomputable section

private theorem inclusive_error {t : ℝ} (ht : Real.exp 6000≤t) :
    |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+Pass100Replay.primeReciprocalSeriesConstant)| ≤
      139/1000000 := by
  have hbig : 1000000000 ≤ t-1 := by
    have h := Real.sum_le_exp_of_nonneg (x:=(6000:ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at h; linarith
  have hlog : 5999≤Real.log (t-1) := by
    apply (Real.le_log_iff_exp_le (by linarith)).mpr
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos 5999).le
    rw [← Real.exp_add] at he
    norm_num at he
    linarith [Real.add_one_le_exp (5999:ℝ)]
  have h := Pass101.reciprocal_error (z:=t) (by linarith)
  have he := h.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ)<5999) hlog)
  unfold Pass100Replay.primeReciprocalError at he
  have hu : PrimeReciprocalTail.harmonic t = primeReciprocalPartial (⌊t⌋₊+1) := by
    unfold PrimeReciprocalTail.harmonic AbelTail.partialSum primeReciprocalPartial
    rw [Nat.range_succ_eq_Icc_zero]
    rfl
  rw [hu]; unfold primeReciprocalSum at he
  have hl := Nat.floor_le_ceil t
  have hc : ⌈t⌉₊≤⌊t⌋₊+1 := Nat.ceil_le.mpr (by simpa using (Nat.lt_floor_add_one t).le)
  have ht0 : 0<t := by linarith
  have h1 : 0≤primeReciprocalTerm ⌈t⌉₊ := by unfold primeReciprocalTerm; split_ifs <;> positivity
  have h2 : primeReciprocalTerm ⌈t⌉₊≤1/1000000000 := by
    unfold primeReciprocalTerm
    split_ifs
    · exact one_div_le_one_div_of_le (by norm_num) ((show 1000000000≤t by linarith).trans (Nat.le_ceil t))
    · norm_num
  have inc : primeReciprocalPartial (⌊t⌋₊+1)=primeReciprocalPartial ⌈t⌉₊ ∨
    primeReciprocalPartial (⌊t⌋₊+1)=primeReciprocalPartial ⌈t⌉₊+primeReciprocalTerm ⌈t⌉₊ := by
    by_cases hz : ⌊t⌋₊+1=⌈t⌉₊
    · exact Or.inl (congrArg _ hz)
    · have hh : ⌊t⌋₊=⌈t⌉₊ := by omega
      right; rw [hh,primeReciprocalPartial,Finset.sum_range_succ]; rfl
  rcases inc with a|a <;> rw [a] <;> apply abs_le.mpr <;> constructor <;>
    linarith only [(abs_le.mp he).1,(abs_le.mp he).2,h1,h2]

theorem mass_error {z U : ℝ} (hz : Real.exp 6000≤z) (hU : z≤U) :
    |firstMass (primeJWindow z U) LogDP.jWeight-jWindowModel z U| ≤ 557/1000000 := by
  have hbig : 1000000000 ≤ z-3 := by
    have h := Real.sum_le_exp_of_nonneg (x:=(6000:ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at h; linarith
  have A := abs_le.mp (inclusive_error hz)
  have B := abs_le.mp (inclusive_error (hz.trans hU))
  have hv := fun p (hp : p∈primeJWindow z U) => (mem_primeJWindow (by linarith : 0≤U)).mp hp
  have lo := primeJWindow_firstMass_ge_difference (by linarith : 3≤z) hU
  have hi := firstMass_le_harmonic_difference (by linarith : 3<z) hU
    (fun p hp => (hv p hp).1) (fun p hp => (hv p hp).2.1) (fun p hp => (hv p hp).2.2)
  have tail := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4) (by norm_num) hbig
  unfold jWindowModel
  exact abs_le.mpr ⟨by linarith only [A.2,B.1,lo],by linarith only [A.1,B.2,hi,tail]⟩

end
end TwinJacobsthal.Pass104
