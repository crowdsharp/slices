import BrunTitchmarsh.GlobalSharpObstruction

/-! Sharpness obstruction from any given twin-prime pair. This does not
assume that twin-prime pairs exist beyond every starting threshold. -/
namespace BrunTitchmarsh
open Filter Topology

theorem not_prime_between_twins {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) :
    ¬(p + 1).Prime := by
  have hpne : p ≠ 2 := by
    intro h
    subst p
    exact (by decide : ¬Nat.Prime 4) hp2
  have ho := hp.odd_of_ne_two hpne
  have he : Even (p + 1) := ho.add_odd (by decide : Odd 1)
  intro hm
  have htwo := hm.even_iff.mp he
  have hlow := hp.two_le
  omega

theorem primeClusterCount_twins {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) :
    primeClusterCount p (p + 2) = 2 := by
  have hm := not_prime_between_twins hp hp2
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  unfold primeClusterCount Nat.primeCounting Nat.primeCounting'
  rw [hp1]
  rw [show p + 2 + 1 = (p + 1) + 1 + 1 by omega]
  simp only [Nat.count_succ, show p + 1 + 1 = p + 2 by omega, if_pos hp, if_pos hp2, if_neg hm]
  omega

theorem twin_witness_count {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) (n : ℕ) :
    intervalPrimeCount (clusterOrigin p n) (clusterLength p (p + 2) n) = 2 := by
  rw [intervalPrimeCount_cluster p (p + 2) hp.one_le, primeClusterCount_twins hp hp2]
  norm_num

theorem tendsto_twin_effectiveShift {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) :
    Tendsto (fun n => primeEffectiveShift (clusterOrigin p n) (clusterLength p (p + 2) n)) atTop
      (𝓝 twinSharpConstant) := by
  have h := tendsto_cluster_effectiveShift hp.one_le (by omega : p < p + 2)
    (by rw [primeClusterCount_twins hp hp2]; norm_num)
  norm_num [primeClusterCount_twins hp hp2, twinSharpConstant] at h ⊢
  exact h

theorem exists_twin_shift_counterexample {p : ℕ} {x₀ C : ℝ}
    (hp : p.Prime) (hp2 : (p + 2).Prime) (hx₀ : x₀ < p) (hC : twinSharpConstant < C) :
    ∃ x y : ℝ, 0 < x ∧ x₀ ≤ x ∧ 1 < y ∧
      0 < Real.log y + C ∧ 2 * y / (Real.log y + C) < intervalPrimeCount x y := by
  have hs := (tendsto_twin_effectiveShift hp hp2).eventually (eventually_lt_nhds hC)
  have hx := (tendsto_clusterOrigin p).eventually (eventually_gt_nhds hx₀)
  obtain ⟨n, hn, hn₀⟩ := (hs.and hx).exists
  have hpos := clusterOrigin_pos hp.two_le n
  have hy := clusterLength_gt_one (by omega : p < p + 2) n
  have hP : 1 ≤ intervalPrimeCount (clusterOrigin p n) (clusterLength p (p + 2) n) := by
    rw [twin_witness_count hp hp2]; norm_num
  have hD : 0 < Real.log (clusterLength p (p + 2) n) + C := by
    have hlog := Real.log_nonneg hy.le
    have hcpos := twinSharpConstant_pos
    linarith
  exact ⟨clusterOrigin p n, clusterLength p (p + 2) n, hpos, hn₀.le, hy, hD,
    primeBound_lt_count_of_effectiveShift_lt hP hD hn⟩

theorem shifted_uniform_shift_le_twin_candidate {p : ℕ} {x₀ C : ℝ}
    (hp : p.Prime) (hp2 : (p + 2).Prime) (hx₀ : x₀ < p)
    (hbound : ∀ x y : ℝ, 0 < x → x₀ ≤ x → 1 < y →
      intervalPrimeCount x y < 2 * y / (Real.log y + C)) : C ≤ twinSharpConstant := by
  by_contra hc
  obtain ⟨x, y, hx, hx₀', hy, _, hbad⟩ :=
    exists_twin_shift_counterexample hp hp2 hx₀ (lt_of_not_ge hc)
  exact (hbound x y hx hx₀' hy).asymm hbad

theorem exists_shifted13_counterexample {C : ℝ} (hC : twinSharpConstant < C) :
    ∃ x y : ℝ, 13 ≤ x ∧ 1 < y ∧
      0 < Real.log y + C ∧ 2 * y / (Real.log y + C) < intervalPrimeCount x y := by
  obtain ⟨x, y, _, hx, hy, hD, hbad⟩ := exists_twin_shift_counterexample
    (p := 17) (x₀ := 13) (by decide) (by decide) (by norm_num) hC
  exact ⟨x, y, hx, hy, hD, hbad⟩

theorem shifted13_uniform_shift_le_candidate {C : ℝ}
    (hbound : ∀ x y : ℝ, 13 ≤ x → 1 < y →
      intervalPrimeCount x y < 2 * y / (Real.log y + C)) : C ≤ twinSharpConstant := by
  by_contra hc
  obtain ⟨x, y, hx, hy, _, hbad⟩ := exists_shifted13_counterexample (lt_of_not_ge hc)
  exact (hbound x y hx hy).asymm hbad

end BrunTitchmarsh
