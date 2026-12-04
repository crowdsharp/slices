import JacobsthalFormal.EntireDiskZeroCountV224

/-! A concrete, unconditional local zero count for the actual zeta function.
Zeros of the entire pole-removed function are counted with analytic multiplicity;
the pole at 1 contributes no zero. Closed disks include their boundary zeros. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric Filter
open scoped BigOperators Topology
noncomputable section

private theorem zetaPoleRemoved_nontrivial : ∃ c, zetaPoleRemoved c ≠ 0 := by
  exact ⟨1, by simp [zetaPoleRemoved]⟩

/-- Actual zeta zeros, with the pole explicitly excluded. -/
theorem zetaPoleRemoved_zero_iff (a : ℂ) :
    zetaPoleRemoved a = 0 ↔ a ≠ 1 ∧ riemannZeta a = 0 := by
  by_cases ha : a = 1
  · subst a
    simp [zetaPoleRemoved]
  · simp [zetaPoleRemoved, Function.update_of_ne ha, ha,
      mul_eq_zero, sub_ne_zero.mpr ha]

/-- Zeta zeros in every closed disk form a finite set. -/
theorem zetaPoleRemoved_finite_zeros (c : ℂ) (r : ℝ) :
    {a ∈ closedBall c r | zetaPoleRemoved a = 0}.Finite :=
  entire_finite_zeros_compact zetaPoleRemoved_differentiable
    zetaPoleRemoved_nontrivial (isCompact_closedBall c r)

/-- The canonical multiplicity of a zeta zero, computed from the analytic order of G. -/
def zetaZeroMultiplicity (a : ℂ) : ℕ :=
  entireMultiplicity zetaPoleRemoved zetaPoleRemoved_differentiable a

/-- The exact finite set used by the local count. -/
def zetaDiskZeros (c : ℂ) (r : ℝ) : Finset ℂ :=
  (zetaPoleRemoved_finite_zeros c r).toFinset

/-- The local zero count includes every multiplicity. -/
def zetaDiskZeroCount (c : ℂ) (r : ℝ) : ℕ :=
  ∑ a ∈ zetaDiskZeros c r, zetaZeroMultiplicity a

/-- Membership is equivalent to an actual zero off the pole in the closed disk. -/
theorem mem_zetaDiskZeros (c a : ℂ) (r : ℝ) :
    a ∈ zetaDiskZeros c r ↔ a ∈ closedBall c r ∧ a ≠ 1 ∧ riemannZeta a = 0 := by
  simp only [zetaDiskZeros, Set.Finite.mem_toFinset, mem_setOf_eq,
    zetaPoleRemoved_zero_iff]

/-- Every zero in the count has strictly positive finite multiplicity. -/
theorem zetaZeroMultiplicity_pos_iff (a : ℂ) :
    0 < zetaZeroMultiplicity a ↔ a ≠ 1 ∧ riemannZeta a = 0 := by
  rw [← zetaPoleRemoved_zero_iff]
  exact entireMultiplicity_pos_iff zetaPoleRemoved_differentiable
    zetaPoleRemoved_nontrivial a

/-- Away from the pole, the same multiplicity is a genuine local analytic
zero factor of zeta itself, not just of the pole-removed function. -/
theorem zetaZeroMultiplicity_local_factor {a : ℂ} (ha : a ≠ 1) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q a ∧ q a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, riemannZeta z = (z-a)^zetaZeroMultiplicity a * q z := by
  obtain ⟨g, hg, hga, he⟩ := entireMultiplicity_global_factor
    zetaPoleRemoved_differentiable zetaPoleRemoved_nontrivial a
  refine ⟨fun z => g z/(z-1),
    (hg.analyticAt a).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr ha),
    div_ne_zero hga (sub_ne_zero.mpr ha), ?_⟩
  have hne : ∀ᶠ z in 𝓝 a, z ≠ 1 := isOpen_ne.mem_nhds ha
  filter_upwards [hne] with z hz
  have h : (z-1)*riemannZeta z = (z-a)^zetaZeroMultiplicity a*g z := by
    simpa only [zetaPoleRemoved, Function.update_of_ne hz, zetaZeroMultiplicity] using he z
  rw [← mul_div_assoc]
  apply (eq_div_iff (sub_ne_zero.mpr hz)).mpr
  simpa only [zetaZeroMultiplicity, mul_comm (z-1)] using h

/-- All zeros in a closed disk can be removed, leaving an entire quotient
nonvanishing throughout the disk, including its boundary. -/
theorem zetaDiskZeros_factor (c : ℂ) (r : ℝ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z ∈ closedBall c r, g z ≠ 0) ∧
      ∀ z, zetaPoleRemoved z =
        (∏ a ∈ zetaDiskZeros c r, (z-a)^zetaZeroMultiplicity a)*g z := by
  exact entire_compact_factor zetaPoleRemoved_differentiable
    zetaPoleRemoved_nontrivial (isCompact_closedBall c r)

/-- Concrete power bound on zeros in radius 5/4 around 2+it, for every real height. -/
theorem zetaDiskZeroCount_power (t : ℝ) :
    (6/5:ℝ)^zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (5/4) ≤
      2*(1+3*(|t|+3)*(|t|+4)) := by
  have h := entire_disk_zero_count_power zetaPoleRemoved_differentiable
    (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4)) ((2:ℂ)+Complex.I*t)
    (r := 5/4) (R := 3/2) (L := 1/2) (M := 1+3*(|t|+3)*(|t|+4))
    (by norm_num) (by norm_num) (by norm_num) (zetaPoleRemoved_disk_center_lower t)
    (fun a ha => ((mem_zetaDiskZeros _ a _).mp ha).1)
    (fun z hz => zetaPoleRemoved_disk_upper t (sphere_subset_closedBall hz))
  change ((3/2:ℝ)/(5/4))^zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (5/4) ≤
    (1+3*(|t|+3)*(|t|+4))/(1/2) at h
  norm_num at h
  convert h using 1 <;> ring

/-- The numerical Jensen-type target: N*log(6/5) <= log(2*M(t)). -/
theorem zetaDiskZeroCount_log (t : ℝ) :
    (zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (5/4) : ℝ)*Real.log (6/5) ≤
      Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  have h := Real.log_le_log (pow_pos (by norm_num : (0:ℝ) < 6/5) _)
    (zetaDiskZeroCount_power t)
  simpa only [Real.log_pow] using h

/-- Equivalent explicit real-valued upper bound for the multiplicity count. -/
theorem zetaDiskZeroCount_le (t : ℝ) :
    (zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (5/4) : ℝ) ≤
      Real.log (2*(1+3*(|t|+3)*(|t|+4))) / Real.log (6/5) := by
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 6/5))).mpr
    (zetaDiskZeroCount_log t)

end
end JacobsthalFormal
