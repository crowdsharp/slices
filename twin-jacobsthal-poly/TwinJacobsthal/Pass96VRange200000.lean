import TwinJacobsthal.Pass96VRun7_006

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vCell180000to190087 {z : ℝ} (hl : 180000 ≤ z) (hu : z ≤ 190087) : VBand z := by
  apply cell (a:=180000) (b:=190087) (k:=18) (j:=18) (lo:=1210071212) (hi:=1215523715) (by decide) (by decide) (by decide) (by decide) vBracket180000 vBracket190088 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell190087to200000 {z : ℝ} (hl : 190087 ≤ z) (hu : z ≤ 200000) : VBand z := by
  apply cell (a:=190087) (b:=200000) (k:=18) (j:=18) (lo:=1215523713) (hi:=1220607265) (by decide) (by decide) (by decide) (by decide) vBracket190087 vBracket200001 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vBand19to200000 {z : ℝ} (hl : 19 ≤ z) (hu : z ≤ 200000) : VBand z := by
  by_cases h : z ≤ 180000
  · exact vBand19to180000 hl h
  have hz180000 : 180000 ≤ z := le_of_not_ge h
  by_cases hc190087 : z ≤ 190087
  · exact vCell180000to190087 hz180000 hc190087
  have hz190087 : 190087 ≤ z := le_of_not_ge hc190087
  exact vCell190087to200000 hz190087 hu

end TwinJacobsthal.Pass96
