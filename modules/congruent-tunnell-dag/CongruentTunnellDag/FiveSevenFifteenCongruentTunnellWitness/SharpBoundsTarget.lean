import CongruentTunnellDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CongruentTunnellDag.FiveSevenFifteenCongruentTunnellWitness

private theorem no_solution (n k x y z : ℤ) (hn : n = 5 ∨ n = 7 ∨ n = 15)
    (hk : k = 8 ∨ k = 32) (h : 2*x^2+y^2+k*z^2 = n) : False := by
  have hk8 : 8 ≤ k := by omega
  have hn15 : n ≤ 15 := by omega
  have hterm := mul_le_mul_of_nonneg_right hk8 (sq_nonneg z)
  have hx : |x| ≤ 2 := by
    by_contra! hh
    have hx3 : 3 ≤ |x| := by omega
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 3) hx3 2
    rw [sq_abs] at hp
    nlinarith [sq_nonneg y,sq_nonneg z]
  have hy : |y| ≤ 3 := by
    by_contra! hh
    have hy4 : 4 ≤ |y| := by omega
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 4) hy4 2
    rw [sq_abs] at hp
    nlinarith [sq_nonneg x,sq_nonneg z]
  have hz : |z| ≤ 1 := by
    by_contra! hh
    have hz2 : 2 ≤ |z| := by omega
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) hz2 2
    rw [sq_abs] at hp
    nlinarith [sq_nonneg x,sq_nonneg y]
  obtain ⟨hxL,hxU⟩ := abs_le.mp hx
  obtain ⟨hyL,hyU⟩ := abs_le.mp hy
  obtain ⟨hzL,hzU⟩ := abs_le.mp hz
  rcases hk with rfl|rfl <;> interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num at h <;> omega

private theorem equal_counts (n : ℕ) (hn : (n : ℤ) = 5 ∨ (n : ℤ) = 7 ∨ (n : ℤ) = 15) :
    Specs.tunnellPredOdd n := by
  classical
  let D := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let T := D ×ˢ (D ×ˢ D)
  have hempty (k : ℤ) (hk : k = 8 ∨ k = 32) :
      T.filter (fun xyz => 2 * xyz.1^2+xyz.2.1^2+k*xyz.2.2^2=(n : ℤ)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro xyz hmem
    exact no_solution _ _ _ _ _ hn hk (Finset.mem_filter.mp hmem).2
  change (T.filter (fun xyz => 2*xyz.1^2+xyz.2.1^2+8*xyz.2.2^2=(n : ℤ))).card =
    2*(T.filter (fun xyz => 2*xyz.1^2+xyz.2.1^2+32*xyz.2.2^2=(n : ℤ))).card
  rw [hempty 8 (Or.inl rfl),hempty 32 (Or.inr rfl)]
  simp
theorem n5_7_15_congruent_tunnell_ok : CongruentTunnellDag.Specs.FiveSevenFifteenCongruentTunnellWitnessSpec := by
  exact ⟨⟨⟨3/2,20/3,41/6,by norm_num,by norm_num,by norm_num,by norm_num⟩, equal_counts 5 (Or.inl rfl)⟩,
    ⟨⟨24/5,35/12,337/60,by norm_num,by norm_num,by norm_num,by norm_num⟩, equal_counts 7 (Or.inr (Or.inl rfl))⟩,
    ⟨⟨4,15/2,17/2,by norm_num,by norm_num,by norm_num,by norm_num⟩, equal_counts 15 (Or.inr (Or.inr rfl))⟩⟩

end CongruentTunnellDag.FiveSevenFifteenCongruentTunnellWitness
