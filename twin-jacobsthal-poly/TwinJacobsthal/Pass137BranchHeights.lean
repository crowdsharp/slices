import TwinJacobsthal.Pass127BranchGeometry

namespace TwinJacobsthal.Pass137
open Pass126 Pass127
noncomputable section

theorem branch_log_interval {z : ℝ} (hz : 1 < z) {i k p : ℕ}
    (hi : 0 < i) (hk : 0 < k)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    ((i:ℝ)/(k+1))*Real.log z ≤ Real.log (p:ℝ) ∧
      Real.log (p:ℝ) < ((i:ℝ)/k)*Real.log z := by
  have hm := mem_primeBin.mp hp
  have hz₀ : 0 < z := by linarith
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hm.1.pos
  have ha := Real.log_le_log (Real.rpow_pos_of_pos hz₀ _) hm.2.1
  have hb := Real.log_lt_log hp₀ hm.2.2
  change Real.log (z^((i:ℝ)/(↑(k+1):ℝ))) ≤ Real.log (p:ℝ) at ha
  change Real.log (p:ℝ) < Real.log (z^((i:ℝ)/k)) at hb
  rw [Real.log_rpow hz₀] at ha hb
  push_cast at ha
  exact ⟨ha,hb⟩

/-- Retain each branch's own mesh ratio when computing the height at a given depth. -/
theorem recursive_branch_log_lower (z : ℝ) (prime row bin : ℕ → ℕ) (n : ℕ)
    (hz : 1 < z)
    (hrows : ∀ d < n, 0 < row d ∧ 0 < bin d)
    (hpath : ∀ d < n, prime d ∈
      primeBin (meshCut (if d=0 then z else (prime (d-1):ℝ)) (row d) (bin d+1))
        (meshCut (if d=0 then z else (prime (d-1):ℝ)) (row d) (bin d))) :
    (∏ d ∈ Finset.range n, (row d:ℝ)/(bin d+1))*Real.log z ≤
      Real.log (if n=0 then z else (prime (n-1):ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hold := ih (fun d hd => hrows d (by omega)) (fun d hd => hpath d (by omega))
    have hp := hpath n (by omega)
    have hr := hrows n (by omega)
    have hparent : 1 < (if n=0 then z else (prime (n-1):ℝ)) := by
      by_cases hn : n=0
      · simpa [hn] using hz
      · have h := (mem_primeBin.mp (hpath (n-1) (by omega))).1.one_lt
        simpa only [if_neg hn] using (show (1:ℝ) < prime (n-1) by exact_mod_cast h)
    have hstep := (branch_log_interval hparent hr.1 hr.2 hp).1
    have hmul := mul_le_mul_of_nonneg_left hold
      (show 0 ≤ (row n:ℝ)/(bin n+1) by positivity)
    rw [Finset.prod_range_succ,if_neg (Nat.succ_ne_zero n),Nat.succ_sub_one]
    convert hmul.trans hstep using 1 <;> ring

theorem recursive_branch_height (z : ℝ) (prime row bin : ℕ → ℕ) (n : ℕ)
    (hz : 1 < z)
    (hrows : ∀ d < n, 0 < row d ∧ 0 < bin d)
    (hpath : ∀ d < n, prime d ∈
      primeBin (meshCut (if d=0 then z else (prime (d-1):ℝ)) (row d) (bin d+1))
        (meshCut (if d=0 then z else (prime (d-1):ℝ)) (row d) (bin d)))
    {H : ℝ} (hH : H ≤ (∏ d ∈ Finset.range n, (row d:ℝ)/(bin d+1))*Real.log z) :
    Real.exp H ≤ if n=0 then z else (prime (n-1):ℝ) := by
  have hl := hH.trans (recursive_branch_log_lower z prime row bin n hz hrows hpath)
  by_cases hn : n=0
  · rw [if_pos hn] at hl ⊢
    exact (Real.le_log_iff_exp_le (by linarith : 0 < z)).mp hl
  · rw [if_neg hn] at hl ⊢
    have hp := (mem_primeBin.mp (hpath (n-1) (by omega))).1.pos
    exact (Real.le_log_iff_exp_le (by exact_mod_cast hp)).mp hl

end
end TwinJacobsthal.Pass137
