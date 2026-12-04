import TwinJacobsthal.TwinProductCertificate04

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_01700 :
    TwinProductBracket 1000000000000 1700 (660207482997,660207483259) := by
  have hc : twinRoundedRun 1600 100 (660211150452,660211150699)=(660207482997,660207483259) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 1600 100 (660211150452,660211150699) (twinProductBracket_01600)
  simpa only [hc] using h

theorem twinProductBracket_01800 :
    TwinProductBracket 1000000000000 1800 (660204896754,660204897028) := by
  have hc : twinRoundedRun 1700 100 (660207482997,660207483259)=(660204896754,660204897028) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 1700 100 (660207482997,660207483259) (twinProductBracket_01700)
  simpa only [hc] using h

theorem twinProductBracket_01900 :
    TwinProductBracket 1000000000000 1900 (660202584080,660202584366) := by
  have hc : twinRoundedRun 1800 100 (660204896754,660204897028)=(660202584080,660202584366) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 1800 100 (660204896754,660204897028) (twinProductBracket_01800)
  simpa only [hc] using h

theorem twinProductBracket_02000 :
    TwinProductBracket 1000000000000 2000 (660200333780,660200334079) := by
  have hc : twinRoundedRun 1900 100 (660202584080,660202584366)=(660200333780,660200334079) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 1900 100 (660202584080,660202584366) (twinProductBracket_01900)
  simpa only [hc] using h

end TwinJacobsthal
