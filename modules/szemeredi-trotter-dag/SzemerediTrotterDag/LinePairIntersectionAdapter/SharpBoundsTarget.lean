import SzemerediTrotterDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
namespace SzemerediTrotterDag.LinePairIntersectionAdapter
open SzemerediTrotterDag.Specs
theorem line_pair_intersection_ok : LinePairIntersectionAdapterSpec := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ hab hde hn ⟨x, y⟩ ⟨x', y'⟩ hp₁ hp₂ hq₁ hq₂
  dsimp at hab hde hn hp₁ hp₂ hq₁ hq₂
  have hdeter : a * e - b * d ≠ 0 := by
    intro hdet
    apply hn
    have hcross := sub_eq_zero.mp hdet
    by_cases ha : a = 0
    · subst a
      have hb : b ≠ 0 := hab.resolve_left (by simp)
      have hd : d = 0 := (mul_eq_zero.mp (by simpa using hcross.symm)).resolve_left hb
      subst d
      have he : e ≠ 0 := hde.resolve_left (by simp)
      refine ⟨e / b, div_ne_zero he hb, Prod.ext (by simp) (Prod.ext ?_ ?_)⟩
      · dsimp
        field_simp
      · dsimp
        field_simp
        linear_combination b * hp₂ - e * hp₁
    · have hd : d ≠ 0 := by
        intro hd
        have he : e = 0 := (mul_eq_zero.mp (by simpa [hd] using hcross)).resolve_left ha
        exact hde.elim (fun h => h hd) (fun h => h he)
      refine ⟨d / a, div_ne_zero hd ha, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · dsimp
        field_simp
      · dsimp
        field_simp
        linear_combination hcross
      · dsimp
        field_simp
        linear_combination a * hp₂ - d * hp₁ - y * hcross
  have hx : (a * e - b * d) * (x - x') = 0 := by
    linear_combination e * hp₁ - e * hq₁ - b * hp₂ + b * hq₂
  have hy : (a * e - b * d) * (y - y') = 0 := by
    linear_combination a * hp₂ - a * hq₂ - d * hp₁ + d * hq₁
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdeter))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdeter))
#print axioms line_pair_intersection_ok
end SzemerediTrotterDag.LinePairIntersectionAdapter
