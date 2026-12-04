import TwinJacobsthal.Pass100Finish
import TwinJacobsthal.Pass100Replay
namespace TwinJacobsthal.Pass100
noncomputable section

theorem reciprocal_error {z : ℝ} (hz : 200000≤z) :
    |Pass100Replay.primeReciprocalError z| ≤ (61/50)/Real.log (z-1) := by
  have hc : 200000≤⌈z⌉₊ := by exact_mod_cast hz.trans (Nat.le_ceil z)
  let N : ℕ := ⌈z⌉₊-3+2
  have hN : 180000≤N := by dsimp [N]; omega
  have he : N+1=⌈z⌉₊ := by dsimp [N]; omega
  have hNr : (1000:ℝ)≤N := by exact_mod_cast (show 1000≤N by omega)
  have hNz : z-1≤(N:ℝ) := by
    have h := Nat.le_ceil z
    rw [← he] at h
    push_cast at h
    linarith
  have hl : 0<Real.log (z-1) := Real.log_pos (by linarith)
  have hlog : Real.log (z-1)≤Real.log N := Real.log_le_log (by linarith) hNz
  have hi : (1/(N:ℝ))≤1/1000 := one_div_le_one_div_of_le (by norm_num) hNr
  have hn : (-(109/200):ℝ)-(-(44/25))+1/(N:ℝ)≤61/50 := by linarith
  have h := Pass100Replay.primeReciprocalError_ceil_of_log_bounds (a:=-(44/25:ℝ)) (b:=(-(109/200):ℝ))
    (by linarith : 3≤z) (by
      intro k hk
      have h180 := hN.trans hk
      unfold Pass100Replay.primeLogError Pass100Replay.primeLogPartial
      constructor <;> linarith only [Pass100Replay.prime_log_div_sum_lower_tighter (N:=k) (by omega),
        prime_log_mass_upper h180])
  exact h.trans ((div_le_div_of_nonneg_right hn (hl.trans_le hlog).le).trans
    (div_le_div_of_nonneg_left (by norm_num) hl hlog))

theorem lower_both_after_200000 {z : ℝ} (hz : 200000≤z) :
    2030791/1000000 ≤ sieveVInclusive z*(Real.log z)^2 ∧ 2030791/1000000 ≤ sieveV z*(Real.log z)^2 :=
  lower_after hz (Pass100Replay.mertensProduct_log_lower_of_prime_error
    (by linarith) (abs_le.mp (reciprocal_error hz)).2)

/-- The outward-rounded replacement lower bound covers every real cutoff in the manuscript. -/
theorem lower_both_global {z : ℝ} (hz : 19≤z) :
    2030790/1000000 ≤ sieveV z*(Real.log z)^2 ∧
    2030790/1000000 ≤ sieveVInclusive z*(Real.log z)^2 := by
  by_cases h : z≤200000
  · have hB := (Pass96.vBand19to200000 hz h).both
    exact ⟨hB.1.1,hB.2.1⟩
  · have hB := lower_both_after_200000 (le_of_not_ge h)
    constructor <;> linarith only [hB.1,hB.2]

theorem upper_both_after_exp287 {z : ℝ} (hz : Real.exp 287+1≤z) :
    sieveV z*(Real.log z)^2 ≤ 2518824/1000000 ∧
    sieveVInclusive z*(Real.log z)^2 ≤ 2518824/1000000 := by
  have he := Real.sum_le_exp_of_nonneg (x:=(287:ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hz0 : 200000 ≤ z := by linarith
  exact upper_after hz (Pass100Replay.mertensProduct_log_upper_of_prime_error
    (by linarith) (abs_le.mp (reciprocal_error hz0)).1)

end
end TwinJacobsthal.Pass100
