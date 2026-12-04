import Goldbach.J0GridCells

/-! Recursive rectangular quadrature for the actual J0 kernel, with exact
or outward cell masses and pointwise leaf bounds. -/
set_option Elab.async false
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace J0Grid
open ArithmeticSupports

def sample (G : Grid) (right : Bool) (i : ℕ) : ℝ := G.point (if right then i+1 else i)

def quadrature (G : Grid) (mass : ℕ → ℝ) (right : Bool) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, W => f W
  | n+1, f, W => ∑ i ∈ Finset.range G.cells, mass i*quadrature G mass right n f (W/sample G right i)

theorem sample_pos (G : Grid) (right : Bool) (i : ℕ) : 0 < sample G right i := point_pos G _

theorem quadrature_nonneg (G : Grid) {mass : ℕ → ℝ} (right : Bool) (n : ℕ) {f : ℝ → ℝ}
    (hm : ∀ i < G.cells, 0 ≤ mass i) (hf : ∀ V, 0 ≤ V → 0 ≤ f V) {W : ℝ} (hW : 0 ≤ W) :
    0 ≤ quadrature G mass right n f W := by
  induction n generalizing W with
  | zero => exact hf W hW
  | succ n ih =>
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hm i (Finset.mem_range.mp hi))
      (ih (div_nonneg hW (sample_pos G right i).le)))

theorem quadrature_mono (G : Grid) {lo hi : ℕ → ℝ} (right : Bool) (n : ℕ) {f g : ℝ → ℝ}
    (hlo : ∀ i < G.cells, 0 ≤ lo i) (hm : ∀ i < G.cells, lo i ≤ hi i)
    (hf : ∀ V, 0 ≤ V → 0 ≤ f V) (hfg : ∀ V, 0 ≤ V → f V ≤ g V) {W : ℝ} (hW : 0 ≤ W) :
    quadrature G lo right n f W ≤ quadrature G hi right n g W := by
  induction n generalizing W with
  | zero => exact hfg W hW
  | succ n ih =>
    apply Finset.sum_le_sum
    intro i hi
    have hin := Finset.mem_range.mp hi
    have hp := div_nonneg hW (sample_pos G right i).le
    exact mul_le_mul (hm i hin) (ih hp) (quadrature_nonneg G right n hlo hf hp)
      ((hlo i hin).trans (hm i hin))

theorem exact_quadrature_bounds (G : Grid) (n : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    quadrature G (cellMass G) true n J0Inclusive W ≤
      cofactorIntegral (G.point 0) (G.point G.cells) n J0Inclusive W ∧
      cofactorIntegral (G.point 0) (G.point G.cells) n J0Inclusive W ≤
        quadrature G (cellMass G) false n J0Inclusive W := by
  have hzu := G.monotone (Nat.zero_le G.cells)
  induction n generalizing W with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    have hcell := grid_cofactor_bounds G (cofactorIntegral_J0_monotone G.one_lt_start hzu n) hW
    constructor
    · apply le_trans _ hcell.1
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (ih (div_nonneg hW (point_pos G (i+1)).le)).1 (cellMass_nonneg G i)
    · apply le_trans hcell.2
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (ih (div_nonneg hW (point_pos G i).le)).2 (cellMass_nonneg G i)

/-- Outward mass and leaf bounds give a finite enclosure in every dimension. -/
theorem rounded_quadrature_bounds (G : Grid) (n : ℕ) {lo hi : ℕ → ℝ} {f g : ℝ → ℝ}
    (hlo : ∀ i < G.cells, 0 ≤ lo i) (hmlo : ∀ i < G.cells, lo i ≤ cellMass G i)
    (hmhi : ∀ i < G.cells, cellMass G i ≤ hi i)
    (hf0 : ∀ V, 0 ≤ V → 0 ≤ f V) (hf : ∀ V, 0 ≤ V → f V ≤ J0Inclusive V)
    (hg : ∀ V, 0 ≤ V → J0Inclusive V ≤ g V) {W : ℝ} (hW : 0 ≤ W) :
    quadrature G lo true n f W ≤ cofactorIntegral (G.point 0) (G.point G.cells) n J0Inclusive W ∧
      cofactorIntegral (G.point 0) (G.point G.cells) n J0Inclusive W ≤ quadrature G hi false n g W := by
  have he := exact_quadrature_bounds G n hW
  exact ⟨(quadrature_mono G true n hlo hmlo hf0 hf hW).trans he.1,
    he.2.trans (quadrature_mono G false n (fun i _ => cellMass_nonneg G i) hmhi
      (fun V _ => J0Inclusive_nonneg V) hg hW)⟩

theorem hybridLower_nonneg (V : ℝ) : 0 ≤ j0HybridLower V := by
  unfold j0HybridLower
  split_ifs
  · exact J0Inclusive_nonneg V
  · exact (j0Lower_pos V).le

theorem hybrid_bounds_all (V : ℝ) : j0HybridLower V ≤ J0Inclusive V ∧ J0Inclusive V ≤ j0HybridUpper V := by
  by_cases h : V < 1
  · have he := j0Hybrid_exact (by linarith : V < 200)
    exact ⟨he.1.le,he.2.ge⟩
  · exact j0Hybrid_bounds (le_of_not_gt h)

theorem hybrid_quadrature_bounds (G : Grid) (n : ℕ) {lo hi : ℕ → ℝ}
    (hlo : ∀ i < G.cells, 0 ≤ lo i) (hmlo : ∀ i < G.cells, lo i ≤ cellMass G i)
    (hmhi : ∀ i < G.cells, cellMass G i ≤ hi i) {W : ℝ} (hW : 0 ≤ W) :
    quadrature G lo true n j0HybridLower W ≤ cofactorIntegral (G.point 0) (G.point G.cells) n J0Inclusive W ∧
      cofactorIntegral (G.point 0) (G.point G.cells) n J0Inclusive W ≤ quadrature G hi false n j0HybridUpper W :=
  rounded_quadrature_bounds G n hlo hmlo hmhi (fun V _ => hybridLower_nonneg V)
    (fun V _ => (hybrid_bounds_all V).1) (fun V _ => (hybrid_bounds_all V).2) hW

end J0Grid
end Goldbach
