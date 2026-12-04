import Goldbach.GridIndexRounding

/-! Clipping an upper extraction index is sound only when the allocated
capacity is independently large enough. The source's five-bin guard is retained. -/
set_option Elab.async false
namespace Goldbach
namespace LogGridDP
open FixedPoint

def lowerCut (g : Grid) (B : ℕ) (I : Interval) : ℕ := min B (lowerIndex g I)
def upperCut (g : Grid) (B : ℕ) (I : Interval) : ℕ := min B (upperIndex g I)
def budget (g : Grid) (Imax : Interval) : ℕ := upperIndex g Imax + 5

theorem lowerCut_in_range (g : Grid) (B : ℕ) (I : Interval) : lowerCut g B I < B+1 := by
  exact Nat.lt_succ_of_le (Nat.min_le_left _ _)

theorem upperCut_in_range (g : Grid) (B : ℕ) (I : Interval) : upperCut g B I < B+1 := by
  exact Nat.lt_succ_of_le (Nat.min_le_left _ _)

theorem lowerCut_sound (g : Grid) (B : ℕ) {I : Interval} {x : ℝ}
    (hx : Contains g.scale I x) (hx0 : 0 ≤ x) : delta g*(lowerCut g B I : ℝ) ≤ x := by
  apply le_trans _ (lowerIndex_sound g hx hx0)
  apply mul_le_mul_of_nonneg_left _ (delta_pos g).le
  exact_mod_cast (Nat.min_le_right B (lowerIndex g I))

theorem upper_clipping_iff (g : Grid) (B k : ℕ) (x : ℝ) :
    x ≤ delta g*(min B k : ℝ) ↔ x ≤ delta g*(B : ℝ) ∧ x ≤ delta g*(k : ℝ) := by
  by_cases h : B ≤ k
  · have hm : delta g*(B : ℝ) ≤ delta g*(k : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h) (delta_pos g).le
    rw [min_eq_left (by exact_mod_cast h : (B : ℝ) ≤ (k : ℝ))]
    exact ⟨fun hx => ⟨hx,hx.trans hm⟩,fun hx => hx.1⟩
  · have h' : k ≤ B := by omega
    have hm : delta g*(k : ℝ) ≤ delta g*(B : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h') (delta_pos g).le
    rw [min_eq_right (by exact_mod_cast h' : (k : ℝ) ≤ (B : ℝ))]
    exact ⟨fun hx => ⟨hx.trans hm,hx⟩,fun hx => hx.2⟩

theorem upperCut_sound (g : Grid) (B : ℕ) {I : Interval} {x : ℝ}
    (hx : Contains g.scale I x) (hcap : x ≤ delta g*(B : ℝ)) :
    x ≤ delta g*(upperCut g B I : ℝ) := by
  unfold upperCut
  have h := (upper_clipping_iff g B (upperIndex g I) x).mpr ⟨hcap,upperIndex_sound g hx⟩
  simpa only [Nat.cast_min] using h

theorem budget_sound (g : Grid) {Imax : Interval} {x y : ℝ}
    (hmax : Contains g.scale Imax y) (hxy : x ≤ y) : x ≤ delta g*(budget g Imax : ℝ) := by
  apply hxy.trans ((upperIndex_sound g hmax).trans _)
  apply mul_le_mul_of_nonneg_left _ (delta_pos g).le
  exact_mod_cast (show upperIndex g Imax ≤ budget g Imax by unfold budget; omega)

theorem upperCut_from_global (g : Grid) {I Imax : Interval} {x y : ℝ}
    (hx : Contains g.scale I x) (hmax : Contains g.scale Imax y) (hxy : x ≤ y) :
    x ≤ delta g*(upperCut g (budget g Imax) I : ℝ) :=
  upperCut_sound g _ hx (budget_sound g hmax hxy)

theorem capped_indices_ordered (g : Grid) (B : ℕ) {I : Interval} {x : ℝ}
    (hx : Contains g.scale I x) (hx0 : 0 ≤ x) : lowerCut g B I ≤ upperCut g B I :=
  min_le_min le_rfl (indices_ordered g hx hx0)

end LogGridDP
end Goldbach
