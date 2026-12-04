import Subcubic.ExtendedSieveMonotonicity

/-! Directional finite-grid enclosures for the extended sieve functions.
The certificate interfaces allow rational bounds for every logarithm and
every inner quadrature; all directions of rounding are explicit. -/
namespace Subcubic
open Set
open scoped BigOperators

noncomputable def sieveNumeratorLeft (u : ℝ) (n : ℕ) : ℝ :=
  1+∑ j ∈ Finset.range n, ((u-3)/n)*sieveIntegrand (gridPoint 2 ((u-3)/n) j)
noncomputable def sieveNumeratorRight (u : ℝ) (n : ℕ) : ℝ :=
  1+∑ j ∈ Finset.range n, ((u-3)/n)*sieveIntegrand (gridPoint 2 ((u-3)/n) (j+1))
noncomputable def extendedSievef (s : ℝ) : ℝ :=
  (Real.log 3+∫ v in (3:ℝ)..(s-1), extendedSieveF v)/s
noncomputable def sievefRight (s : ℝ) (n : ℕ) : ℝ :=
  (Real.log 3+∑ j ∈ Finset.range n,
    ((s-4)/n)*extendedSieveF (gridPoint 3 ((s-4)/n) (j+1)))/s
noncomputable def sievefLeft (s : ℝ) (n : ℕ) : ℝ :=
  (Real.log 3+∑ j ∈ Finset.range n,
    ((s-4)/n)*extendedSieveF (gridPoint 3 ((s-4)/n) j))/s

theorem uniform_grid_endpoint {a b : ℝ} {n : ℕ} (hn : 0 < n) :
    gridPoint a ((b-a)/n) n = b := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  dsimp [gridPoint]
  field_simp
  <;> ring

theorem sieveNumerator_grid_bounds {u : ℝ} {n : ℕ}
    (hu : 3 < u) (hu5 : u ≤ 5) (hn : 0 < n) :
    sieveNumeratorLeft u n < sieveNumerator u ∧
    sieveNumerator u < sieveNumeratorRight u n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hδ : 0 < (u-3)/(n:ℝ) := div_pos (by linarith) hn0
  have he : gridPoint 2 ((u-3)/n) n=u-1 := by
    convert uniform_grid_endpoint (a := 2) (b := u-1) hn using 1 <;> ring
  have hs : Icc 2 (gridPoint 2 ((u-3)/n) n) ⊆ Icc 2 4 := by
    rw [he]; exact Icc_subset_Icc le_rfl (by linarith)
  have hh := increasing_grid_enclosure hn hδ
    (fun t ht => (sieveIntegrand_continuousAt (by linarith [ht.1])).continuousWithinAt)
    (sieveIntegrand_strictMono.mono hs)
  rw [he] at hh
  dsimp [sieveNumeratorLeft, sieveNumeratorRight, sieveNumerator]
  exact ⟨add_lt_add_left hh.1 1, add_lt_add_left hh.2 1⟩

theorem sieveNumerator_grid_three (n : ℕ) :
    sieveNumeratorLeft 3 n = 1 ∧ sieveNumeratorRight 3 n = 1 := by
  simp [sieveNumeratorLeft, sieveNumeratorRight]

theorem extendedSievef_grid_bounds {s : ℝ} {n : ℕ}
    (hs : 4 < s) (hs6 : s ≤ 6) (hn : 0 < n) :
    sievefRight s n < extendedSievef s ∧ extendedSievef s < sievefLeft s n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hδ : 0 < (s-4)/(n:ℝ) := div_pos (by linarith) hn0
  have he : gridPoint 3 ((s-4)/n) n=s-1 := by
    convert uniform_grid_endpoint (a := 3) (b := s-1) hn using 1 <;> ring
  have hsub : Icc 3 (gridPoint 3 ((s-4)/n) n) ⊆ Icc 3 5 := by
    rw [he]; exact Icc_subset_Icc le_rfl (by linarith)
  have hh := decreasing_grid_enclosure hn hδ
    (fun v hv => (extendedSieveF_hasDerivAt hv.1).continuousAt.continuousWithinAt)
    (extendedSieveF_strictAnti.mono hsub)
  rw [he] at hh
  dsimp [sievefRight, sievefLeft, extendedSievef]
  exact ⟨div_lt_div_of_pos_right (add_lt_add_left hh.1 _) (by linarith),
    div_lt_div_of_pos_right (add_lt_add_left hh.2 _) (by linarith)⟩

theorem extendedSievef_four : extendedSievef 4 = Real.log 3/4 := by
  norm_num [extendedSievef]

theorem sievef_grid_four (n : ℕ) :
    sievefRight 4 n = Real.log 3/4 ∧ sievefLeft 4 n = Real.log 3/4 := by
  simp [sievefRight, sievefLeft]

theorem gridPoint_nonneg_step {a δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) :
    a ≤ gridPoint a δ j := by
  dsimp [gridPoint]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ)

theorem certified_sieveNumerator_lower {u : ℝ} {n : ℕ} {q : ℕ → ℝ}
    (hu : 3 < u) (hu5 : u ≤ 5) (hn : 0 < n)
    (hq : ∀ j < n, q j ≤ Real.log (gridPoint 2 ((u-3)/n) j-1)) :
    1+(∑ j ∈ Finset.range n, ((u-3)/n)*(q j/gridPoint 2 ((u-3)/n) j)) <
      sieveNumerator u := by
  have hδ : 0 ≤ (u-3)/(n:ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  apply lt_of_le_of_lt _ (sieveNumerator_grid_bounds hu hu5 hn).1
  dsimp [sieveNumeratorLeft, sieveIntegrand]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hq j (Finset.mem_range.mp hj))
    (by linarith [gridPoint_nonneg_step (a := 2) hδ j])) hδ

theorem certified_sieveNumerator_upper {u : ℝ} {n : ℕ} {q : ℕ → ℝ}
    (hu : 3 < u) (hu5 : u ≤ 5) (hn : 0 < n)
    (hq : ∀ j < n, Real.log (gridPoint 2 ((u-3)/n) (j+1)-1) ≤ q j) :
    sieveNumerator u <
      1+(∑ j ∈ Finset.range n, ((u-3)/n)*(q j/gridPoint 2 ((u-3)/n) (j+1))) := by
  have hδ : 0 ≤ (u-3)/(n:ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  apply lt_of_lt_of_le (sieveNumerator_grid_bounds hu hu5 hn).2
  dsimp [sieveNumeratorRight, sieveIntegrand]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hq j (Finset.mem_range.mp hj))
    (by linarith [gridPoint_nonneg_step (a := 2) hδ (j+1)])) hδ

theorem certified_sievef_nested_lower {s L : ℝ} {n : ℕ} {q : ℕ → ℝ}
    (hs : 4 < s) (hs6 : s ≤ 6) (hn : 0 < n) (hL : L ≤ Real.log 3)
    (hq : ∀ j < n, q j ≤ sieveNumerator (gridPoint 3 ((s-4)/n) (j+1))) :
    (L+(∑ j ∈ Finset.range n,
      ((s-4)/n)*(q j/gridPoint 3 ((s-4)/n) (j+1))))/s < extendedSievef s := by
  have hδ : 0 ≤ (s-4)/(n:ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  apply lt_of_le_of_lt _ (extendedSievef_grid_bounds hs hs6 hn).1
  dsimp [sievefRight, extendedSieveF]
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply add_le_add hL
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hq j (Finset.mem_range.mp hj))
    (by linarith [gridPoint_nonneg_step (a := 3) hδ (j+1)])) hδ

end Subcubic
