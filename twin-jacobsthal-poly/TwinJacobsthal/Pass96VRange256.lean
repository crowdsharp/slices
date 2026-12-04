import TwinJacobsthal.Pass96VRun1_002

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vCell64to72 {z : ℝ} (hl : 64 ≤ z) (hu : z ≤ 72) : VBand z := by
  apply cell (a:=64) (b:=72) (k:=6) (j:=7) (lo:=415888308) (hi:=427666618) (by decide) (by decide) (by decide) (by decide) vBracket64 vBracket73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell72to81 {z : ℝ} (hl : 72 ≤ z) (hu : z ≤ 81) : VBand z := by
  apply cell (a:=72) (b:=81) (k:=7) (j:=7) (lo:=427666606) (hi:=439444916) (by decide) (by decide) (by decide) (by decide) vBracket72 vBracket82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell81to92 {z : ℝ} (hl : 81 ≤ z) (hu : z ≤ 92) : VBand z := by
  apply cell (a:=81) (b:=92) (k:=7) (j:=7) (lo:=439444915) (hi:=452178858) (by decide) (by decide) (by decide) (by decide) vBracket81 vBracket93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell92to102 {z : ℝ} (hl : 92 ≤ z) (hu : z ≤ 102) : VBand z := by
  apply cell (a:=92) (b:=102) (k:=7) (j:=7) (lo:=452178857) (hi:=462497282) (by decide) (by decide) (by decide) (by decide) vBracket92 vBracket103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell102to113 {z : ℝ} (hl : 102 ≤ z) (hu : z ≤ 113) : VBand z := by
  apply cell (a:=102) (b:=113) (k:=7) (j:=7) (lo:=462497281) (hi:=472738783) (by decide) (by decide) (by decide) (by decide) vBracket102 vBracket114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell113to129 {z : ℝ} (hl : 113 ≤ z) (hu : z ≤ 129) : VBand z := by
  apply cell (a:=113) (b:=129) (k:=7) (j:=8) (lo:=472738781) (hi:=485981325) (by decide) (by decide) (by decide) (by decide) vBracket113 vBracket130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell129to141 {z : ℝ} (hl : 129 ≤ z) (hu : z ≤ 141) : VBand z := by
  apply cell (a:=129) (b:=141) (k:=8) (j:=8) (lo:=485981163) (hi:=494875999) (by decide) (by decide) (by decide) (by decide) vBracket129 vBracket142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell141to157 {z : ℝ} (hl : 141 ≤ z) (hu : z ≤ 157) : VBand z := by
  apply cell (a:=141) (b:=157) (k:=8) (j:=8) (lo:=494875980) (hi:=505624582) (by decide) (by decide) (by decide) (by decide) vBracket141 vBracket158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell157to168 {z : ℝ} (hl : 157 ≤ z) (hu : z ≤ 168) : VBand z := by
  apply cell (a:=157) (b:=168) (k:=8) (j:=8) (lo:=505624579) (hi:=512396399) (by decide) (by decide) (by decide) (by decide) vBracket157 vBracket169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell168to185 {z : ℝ} (hl : 168 ≤ z) (hu : z ≤ 185) : VBand z := by
  apply cell (a:=168) (b:=185) (k:=8) (j:=8) (lo:=512396397) (hi:=522035583) (by decide) (by decide) (by decide) (by decide) vBracket168 vBracket186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell185to203 {z : ℝ} (hl : 185 ≤ z) (hu : z ≤ 203) : VBand z := by
  apply cell (a:=185) (b:=203) (k:=8) (j:=8) (lo:=522035582) (hi:=531320599) (by decide) (by decide) (by decide) (by decide) vBracket185 vBracket204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell203to227 {z : ℝ} (hl : 203 ≤ z) (hu : z ≤ 227) : VBand z := by
  apply cell (a:=203) (b:=227) (k:=8) (j:=8) (lo:=531320597) (hi:=542495002) (by decide) (by decide) (by decide) (by decide) vBracket203 vBracket228 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell227to238 {z : ℝ} (hl : 227 ≤ z) (hu : z ≤ 238) : VBand z := by
  apply cell (a:=227) (b:=238) (k:=8) (j:=8) (lo:=542495001) (hi:=547227068) (by decide) (by decide) (by decide) (by decide) vBracket227 vBracket239 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell238to256 {z : ℝ} (hl : 238 ≤ z) (hu : z ≤ 256) : VBand z := by
  apply cell (a:=238) (b:=256) (k:=8) (j:=8) (lo:=547227067) (hi:=554517745) (by decide) (by decide) (by decide) (by decide) vBracket238 vBracket257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vBand19to256 {z : ℝ} (hl : 19 ≤ z) (hu : z ≤ 256) : VBand z := by
  by_cases h : z ≤ 64
  · exact vBand19to64 hl h
  have hz64 : 64 ≤ z := le_of_not_ge h
  by_cases hc72 : z ≤ 72
  · exact vCell64to72 hz64 hc72
  have hz72 : 72 ≤ z := le_of_not_ge hc72
  by_cases hc81 : z ≤ 81
  · exact vCell72to81 hz72 hc81
  have hz81 : 81 ≤ z := le_of_not_ge hc81
  by_cases hc92 : z ≤ 92
  · exact vCell81to92 hz81 hc92
  have hz92 : 92 ≤ z := le_of_not_ge hc92
  by_cases hc102 : z ≤ 102
  · exact vCell92to102 hz92 hc102
  have hz102 : 102 ≤ z := le_of_not_ge hc102
  by_cases hc113 : z ≤ 113
  · exact vCell102to113 hz102 hc113
  have hz113 : 113 ≤ z := le_of_not_ge hc113
  by_cases hc129 : z ≤ 129
  · exact vCell113to129 hz113 hc129
  have hz129 : 129 ≤ z := le_of_not_ge hc129
  by_cases hc141 : z ≤ 141
  · exact vCell129to141 hz129 hc141
  have hz141 : 141 ≤ z := le_of_not_ge hc141
  by_cases hc157 : z ≤ 157
  · exact vCell141to157 hz141 hc157
  have hz157 : 157 ≤ z := le_of_not_ge hc157
  by_cases hc168 : z ≤ 168
  · exact vCell157to168 hz157 hc168
  have hz168 : 168 ≤ z := le_of_not_ge hc168
  by_cases hc185 : z ≤ 185
  · exact vCell168to185 hz168 hc185
  have hz185 : 185 ≤ z := le_of_not_ge hc185
  by_cases hc203 : z ≤ 203
  · exact vCell185to203 hz185 hc203
  have hz203 : 203 ≤ z := le_of_not_ge hc203
  by_cases hc227 : z ≤ 227
  · exact vCell203to227 hz203 hc227
  have hz227 : 227 ≤ z := le_of_not_ge hc227
  by_cases hc238 : z ≤ 238
  · exact vCell227to238 hz227 hc238
  have hz238 : 238 ≤ z := le_of_not_ge hc238
  exact vCell238to256 hz238 hu

end TwinJacobsthal.Pass96
