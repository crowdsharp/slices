import TwinJacobsthal.Pass96VRun0_001

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vCell19to22 {z : ℝ} (hl : 19 ≤ z) (hu : z ≤ 22) : VBand z := by
  apply cell (a:=19) (b:=22) (k:=5) (j:=5) (lo:=294443896) (hi:=309104246) (by decide) (by decide) (by decide) (by decide) vBracket19 vBracket23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell22to26 {z : ℝ} (hl : 22 ≤ z) (hu : z ≤ 26) : VBand z := by
  apply cell (a:=22) (b:=26) (k:=5) (j:=5) (lo:=309104245) (hi:=325809654) (by decide) (by decide) (by decide) (by decide) vBracket22 vBracket27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell26to30 {z : ℝ} (hl : 26 ≤ z) (hu : z ≤ 30) : VBand z := by
  apply cell (a:=26) (b:=30) (k:=5) (j:=5) (lo:=325809653) (hi:=340119739) (by decide) (by decide) (by decide) (by decide) vBracket26 vBracket31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell30to35 {z : ℝ} (hl : 30 ≤ z) (hu : z ≤ 35) : VBand z := by
  apply cell (a:=30) (b:=35) (k:=5) (j:=6) (lo:=340119738) (hi:=355534818) (by decide) (by decide) (by decide) (by decide) vBracket30 vBracket36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell35to39 {z : ℝ} (hl : 35 ≤ z) (hu : z ≤ 39) : VBand z := by
  apply cell (a:=35) (b:=39) (k:=6) (j:=6) (lo:=355534795) (hi:=366356166) (by decide) (by decide) (by decide) (by decide) vBracket35 vBracket40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell39to43 {z : ℝ} (hl : 39 ≤ z) (hu : z ≤ 43) : VBand z := by
  apply cell (a:=39) (b:=43) (k:=6) (j:=6) (lo:=366356164) (hi:=376120012) (by decide) (by decide) (by decide) (by decide) vBracket39 vBracket44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell43to48 {z : ℝ} (hl : 43 ≤ z) (hu : z ≤ 48) : VBand z := by
  apply cell (a:=43) (b:=48) (k:=6) (j:=6) (lo:=376120011) (hi:=387120102) (by decide) (by decide) (by decide) (by decide) vBracket43 vBracket49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell48to57 {z : ℝ} (hl : 48 ≤ z) (hu : z ≤ 57) : VBand z := by
  apply cell (a:=48) (b:=57) (k:=6) (j:=6) (lo:=387120100) (hi:=404305127) (by decide) (by decide) (by decide) (by decide) vBracket48 vBracket58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell57to62 {z : ℝ} (hl : 57 ≤ z) (hu : z ≤ 62) : VBand z := by
  apply cell (a:=57) (b:=62) (k:=6) (j:=6) (lo:=404305126) (hi:=412713439) (by decide) (by decide) (by decide) (by decide) vBracket57 vBracket63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell62to64 {z : ℝ} (hl : 62 ≤ z) (hu : z ≤ 64) : VBand z := by
  apply cell (a:=62) (b:=64) (k:=6) (j:=6) (lo:=412713438) (hi:=415888309) (by decide) (by decide) (by decide) (by decide) vBracket62 vBracket65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vBand19to64 {z : ℝ} (hl : 19 ≤ z) (hu : z ≤ 64) : VBand z := by
  by_cases hc22 : z ≤ 22
  · exact vCell19to22 hl hc22
  have hz22 : 22 ≤ z := le_of_not_ge hc22
  by_cases hc26 : z ≤ 26
  · exact vCell22to26 hz22 hc26
  have hz26 : 26 ≤ z := le_of_not_ge hc26
  by_cases hc30 : z ≤ 30
  · exact vCell26to30 hz26 hc30
  have hz30 : 30 ≤ z := le_of_not_ge hc30
  by_cases hc35 : z ≤ 35
  · exact vCell30to35 hz30 hc35
  have hz35 : 35 ≤ z := le_of_not_ge hc35
  by_cases hc39 : z ≤ 39
  · exact vCell35to39 hz35 hc39
  have hz39 : 39 ≤ z := le_of_not_ge hc39
  by_cases hc43 : z ≤ 43
  · exact vCell39to43 hz39 hc43
  have hz43 : 43 ≤ z := le_of_not_ge hc43
  by_cases hc48 : z ≤ 48
  · exact vCell43to48 hz43 hc48
  have hz48 : 48 ≤ z := le_of_not_ge hc48
  by_cases hc57 : z ≤ 57
  · exact vCell48to57 hz48 hc57
  have hz57 : 57 ≤ z := le_of_not_ge hc57
  by_cases hc62 : z ≤ 62
  · exact vCell57to62 hz57 hc62
  have hz62 : 62 ≤ z := le_of_not_ge hc62
  exact vCell62to64 hz62 hu

end TwinJacobsthal.Pass96
