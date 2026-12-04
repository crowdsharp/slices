import Subcubic.WindowLinearPrimeBounds

/-! Exact prime-interval partitions and weighted bounds on every cell. -/
namespace Subcubic
open Oppermann Set
open scoped BigOperators

theorem gridPoint_div_step_end (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    gridPoint a ((b-a)/n) n = b := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  dsimp [gridPoint]
  field_simp [hn0]
  <;> ring

theorem gridPoint_mono {a δ : ℝ} (hδ : 0 ≤ δ) {j n : ℕ} (hjn : j ≤ n) :
    gridPoint a δ j ≤ gridPoint a δ n := by
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) hδ) a

theorem gridPoint_start_le (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) :
    a ≤ gridPoint a δ j :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hδ)

theorem gridPoint_succ_lt (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    gridPoint a δ j < gridPoint a δ (j+1) := by
  dsimp [gridPoint]
  push_cast
  linarith

theorem primeWindow_self (a : ℝ) : primeWindow a a = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro p hp
  have h := mem_primeWindow.mp hp
  exact (not_lt_of_ge h.2.1) h.2.2

theorem sum_primeWindow_grid {X a δ : ℝ} (hX : 1 < X) (hδ : 0 ≤ δ)
    (n : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ primeWindow (X^a) (X^(gridPoint a δ n)), f p) =
      ∑ j ∈ Finset.range n, ∑ p ∈ primeWindow
        (X^(gridPoint a δ j)) (X^(gridPoint a δ (j+1))), f p := by
  induction n with
  | zero => simp [gridPoint,primeWindow_self]
  | succ n ih =>
    rw [primeWindow_split
      (Real.rpow_le_rpow_of_exponent_le hX.le (gridPoint_start_le a hδ n))
      (Real.rpow_le_rpow_of_exponent_le hX.le (gridPoint_mono hδ (Nat.le_succ n))),
      Finset.sum_union (primeWindow_split_disjoint _ _ _),Finset.sum_range_succ,ih]

theorem reciprocal_prime_cell_bound
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {X k a b C : ℝ} {H : ℕ → ℝ}
    (hX : 1 < X) (hk : 0 < k) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1/k) (hz : 1000 < X^a) (hC : 0 ≤ C)
    (hH : ∀ p ∈ primeWindow (X^a) (X^b), H p ≤ C) :
    (∑ p ∈ primeWindow (X^a) (X^b), logWeight (X^(1/k)) p*H p/p) ≤
      C*reciprocalBlockBound X k a b := by
  have ht := Real.rpow_le_rpow_of_exponent_le hX.le hb
  have hs : (∑ p ∈ primeWindow (X^a) (X^b), logWeight (X^(1/k)) p*H p/p) ≤
      C*(∑ p ∈ primeWindow (X^a) (X^b), logWeight (X^(1/k)) p/p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := mem_primeWindow.mp hp
    have hp0 : (0:ℝ)<p := by exact_mod_cast hpp.1.pos
    have hw := logWeight_nonneg (Real.one_lt_rpow hX (one_div_pos.mpr hk))
      (mem_primeWindow.mpr ⟨hpp.1,hpp.2.1,hpp.2.2.trans_le ht⟩)
    convert mul_le_mul_of_nonneg_right (hH p hp) (div_nonneg hw hp0.le) using 1 <;> ring
  exact hs.trans (mul_le_mul_of_nonneg_left
    (reciprocal_prime_block_bound hgreaves hprime hX hk ha hab hb hz) hC)

theorem reciprocal_prime_grid_bound
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {X k a δ : ℝ} {n : ℕ} {H : ℕ → ℝ} {C : ℕ → ℝ}
    (hX : 1 < X) (hk : 0 < k) (ha : 0 < a) (hδ : 0 < δ)
    (hend : gridPoint a δ n ≤ 1/k) (hz : 1000 < X^a)
    (hC : ∀ j < n, 0 ≤ C j)
    (hH : ∀ j < n, ∀ p ∈ primeWindow
      (X^(gridPoint a δ j)) (X^(gridPoint a δ (j+1))), H p ≤ C j) :
    (∑ p ∈ primeWindow (X^a) (X^(gridPoint a δ n)), logWeight (X^(1/k)) p*H p/p) ≤
      ∑ j ∈ Finset.range n, C j*reciprocalBlockBound X k
        (gridPoint a δ j) (gridPoint a δ (j+1)) := by
  rw [sum_primeWindow_grid hX hδ.le]
  apply Finset.sum_le_sum
  intro j hj
  have hjn := Finset.mem_range.mp hj
  have hstart := gridPoint_start_le a hδ.le j
  exact reciprocal_prime_cell_bound hgreaves hprime hX hk (ha.trans_le hstart)
    (gridPoint_succ_lt a hδ j) ((gridPoint_mono hδ.le hjn).trans hend)
    (hz.trans_le (Real.rpow_le_rpow_of_exponent_le hX.le hstart)) (hC j hjn) (hH j hjn)

theorem reciprocalBlockBound_antitone {X Y k a b : ℝ}
    (hX : 1 < X) (hXY : X ≤ Y) (hk : 0 < k) (ha : 0 < a) (hak : a ≤ 1/k) :
    reciprocalBlockBound Y k a b ≤ reciprocalBlockBound X k a b := by
  have hc : 0 ≤ 1-k*a := by
    have h := (le_div_iff₀ hk).mp hak
    nlinarith only [h]
  have hlog := Real.log_le_log (by linarith : 0<X) hXY
  have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤5)
    (pow_pos (mul_pos ha (Real.log_pos hX)) 3)
    (pow_le_pow_left₀ (mul_pos ha (Real.log_pos hX)).le
      (mul_le_mul_of_nonneg_left hlog ha.le) 3)
  exact add_le_add_left (mul_le_mul_of_nonneg_right he hc) _

theorem reciprocal_grid_bound_antitone {X Y k a δ : ℝ} {n : ℕ} {C : ℕ → ℝ}
    (hX : 1 < X) (hXY : X ≤ Y) (hk : 0 < k) (ha : 0 < a) (hδ : 0 ≤ δ)
    (hend : gridPoint a δ n ≤ 1/k) (hC : ∀ j < n, 0 ≤ C j) :
    (∑ j ∈ Finset.range n, C j*reciprocalBlockBound Y k
      (gridPoint a δ j) (gridPoint a δ (j+1))) ≤
    ∑ j ∈ Finset.range n, C j*reciprocalBlockBound X k
      (gridPoint a δ j) (gridPoint a δ (j+1)) := by
  apply Finset.sum_le_sum
  intro j hj
  have hjn := Finset.mem_range.mp hj
  exact mul_le_mul_of_nonneg_left
    (reciprocalBlockBound_antitone hX hXY hk (ha.trans_le (gridPoint_start_le a hδ j))
      ((gridPoint_mono hδ hjn.le).trans hend)) (hC j hjn)

end Subcubic
