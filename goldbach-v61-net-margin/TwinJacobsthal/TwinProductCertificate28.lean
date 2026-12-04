import TwinJacobsthal.TwinProductCertificate27

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_10900 :
    TwinProductBracket 1000000000000 10900 (660167713650,660167714971) := by
  have hc : twinRoundedRun 10800 100 (660167769621,660167770932)=(660167713650,660167714971) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 10800 100 (660167769621,660167770932) (twinProductBracket_10800)
  simpa only [hc] using h

theorem twinProductBracket_11000 :
    TwinProductBracket 1000000000000 11000 (660167658604,660167659935) := by
  have hc : twinRoundedRun 10900 100 (660167713650,660167714971)=(660167658604,660167659935) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 10900 100 (660167713650,660167714971) (twinProductBracket_10900)
  simpa only [hc] using h

theorem twinProductBracket_11100 :
    TwinProductBracket 1000000000000 11100 (660167604616,660167605957) := by
  have hc : twinRoundedRun 11000 100 (660167658604,660167659935)=(660167604616,660167605957) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 11000 100 (660167658604,660167659935) (twinProductBracket_11000)
  simpa only [hc] using h

theorem twinProductBracket_11200 :
    TwinProductBracket 1000000000000 11200 (660167546203,660167547555) := by
  have hc : twinRoundedRun 11100 100 (660167604616,660167605957)=(660167546203,660167547555) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 11100 100 (660167604616,660167605957) (twinProductBracket_11100)
  simpa only [hc] using h

end TwinJacobsthal
