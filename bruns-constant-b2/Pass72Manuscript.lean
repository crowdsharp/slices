import Pass72Combine
import Pass72LogFinite
import Pass72Terminal
import Pass72Partial

namespace TwinBrunSieve.Certificate72
open scoped BigOperators

theorem prime_moment_enclosures :
    (293627748/10^8:ℝ) ≤ manuscriptS1 ∧ manuscriptS1 ≤ 293629375/10^8 ∧
    -(797005481/10^8:ℝ) ≤ manuscriptS2 ∧ manuscriptS2 ≤ -(796914323/10^8) := by
  have hl := log_head_bounds
  have h1 := (abs_le.mp terminal_error.1).2
  have h2 := (abs_le.mp terminal_error.2).1
  have sMin := manuscriptS1Partial_le 179999
  have cMax := manuscriptS2_le_partial 179999
  rw [slope_partial] at sMin h1
  rw [curve_partial] at cMax h2
  have sl := hl.sLo
  have sh := hl.sHi
  have cl := hl.cLo
  have ch := hl.cHi
  dsimp only at sl sh cl ch
  have h := abs_le.mp Real.log_two_near_10
  have l2 : (69314718045/10^11:ℝ) ≤ Real.log 2 := by linarith only [h.1]
  have u2 : Real.log 2 ≤ 69314718070/10^11 := by linarith only [h.2]
  obtain ⟨l3,u3⟩ := log_three_bounds
  exact combine_moment_bounds sl sh cl ch log_slope_increment log_curvature_increment sMin cMax h1 h2 l2 u2 l3 u3

end TwinBrunSieve.Certificate72
