import JacobsthalFormal.PrimeFactorialLowerV28
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Exact contribution of higher prime powers after separating 1/p. -/
def primePowerCorrection (n : ℕ) : ℝ :=
  ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/((p:ℝ)*((p:ℝ)-1))

/-- A telescoping potential for the correction over all integers above m. -/
def primePowerTailPotential (m : ℕ) : ℝ := (Real.log ((m:ℝ)+1)+1)/(m:ℝ)

theorem primePowerTailPotential_nonneg {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ primePowerTailPotential m := by
  unfold primePowerTailPotential
  apply div_nonneg
  · have h : 0 ≤ Real.log ((m:ℝ)+1) := Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) m; linarith)
    linarith
  · positivity

theorem primePowerCorrection_nonneg (n : ℕ) : 0 ≤ primePowerCorrection n := by
  apply Finset.sum_nonneg
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  apply div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
  have h : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h.le)

theorem primePowerCorrection_mono : Monotone primePowerCorrection := by
  intro n m hnm
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  · intro p hp _
    have hprime := (Finset.mem_filter.mp hp).2
    apply div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
    have h : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h.le)

/-- A one-step logarithm inequality pays for every integer's correction,
so discarding composite integers improves the estimate. -/
theorem primePowerCorrection_cell {a : ℝ} (ha : 1 ≤ a) :
    Real.log (a+1)/((a+1)*a) ≤ (Real.log (a+1)+1)/a-(Real.log (a+2)+1)/(a+1) := by
  have ha0 : 0 < a := by linarith
  have hap : 0 < a+1 := by linarith
  have haq : 0 < a+2 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos haq hap)
  rw [Real.log_div haq.ne' hap.ne'] at h
  have he : (a+2)/(a+1)-1=1/(a+1) := by field_simp; ring
  rw [he] at h
  have hi : 1/(a+1) ≤ 1/a := div_le_div_of_nonneg_left (by norm_num) ha0 (by linarith)
  have hl : Real.log (a+2)-Real.log (a+1) ≤ 1/a := h.trans hi
  have hm := mul_le_mul_of_nonneg_right hl (inv_pos.mpr hap).le
  have he2 : (Real.log (a+1)+1)/a-(Real.log (a+2)+1)/(a+1)-
      Real.log (a+1)/((a+1)*a) =
      (1/a-(Real.log (a+2)-Real.log (a+1)))/(a+1) := by field_simp; ring
  have hnon := div_nonneg (sub_nonneg.mpr hl) hap.le
  linarith [he2]

theorem primePowerCorrection_tail {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    primePowerCorrection n ≤ primePowerCorrection m+
      primePowerTailPotential m-primePowerTailPotential n := by
  induction n, hmn using Nat.le_induction with
  | base => linarith
  | succ n hmn ih =>
    have hn : 1 ≤ n := hm.trans hmn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hc := primePowerCorrection_cell hn'
    have he : primePowerCorrection (n+1)=primePowerCorrection n+
      if Nat.Prime (n+1) then Real.log ((n:ℝ)+1)/(((n:ℝ)+1)*(n:ℝ)) else 0 := by
      simp [primePowerCorrection,Finset.sum_filter,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
    rw [he]
    have hp : primePowerTailPotential (n+1)=(Real.log ((n:ℝ)+2)+1)/((n:ℝ)+1) := by
      simp [primePowerTailPotential,Nat.cast_add,Nat.cast_one]; congr 2 <;> ring
    rw [hp]
    dsimp [primePowerTailPotential] at ih ⊢
    split_ifs
    · linarith
    · have hlog : 0 ≤ Real.log ((n:ℝ)+1)/(((n:ℝ)+1)*(n:ℝ)) := by
        apply div_nonneg (Real.log_nonneg (by linarith))
        positivity
      linarith

/-- A tunable uniform bound: keep all primes up to m exactly and bound only
the remaining tail. There is no upper endpoint restriction on n. -/
theorem primePowerCorrection_uniform {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    primePowerCorrection n ≤ primePowerCorrection m+primePowerTailPotential m := by
  rcases le_total m n with hmn | hnm
  · exact (primePowerCorrection_tail hm hmn).trans
      (by linarith [primePowerTailPotential_nonneg (hm.trans hmn)])
  · exact (primePowerCorrection_mono hnm).trans
      (le_add_of_nonneg_right (primePowerTailPotential_nonneg hm))
end
end JacobsthalFormal
