import TwinJacobsthal.TwinProductCertificate77

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_30900 :
    TwinProductBracket 1000000000000 30900 (660163709865,660163713193) := by
  have hc : twinRoundedRun 30800 100 (660163718891,660163722206)=(660163709865,660163713193) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 30800 100 (660163718891,660163722206) (twinProductBracket_30800)
  simpa only [hc] using h

theorem twinProductBracket_31000 :
    TwinProductBracket 1000000000000 31000 (660163704347,660163707683) := by
  have hc : twinRoundedRun 30900 100 (660163709865,660163713193)=(660163704347,660163707683) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 30900 100 (660163709865,660163713193) (twinProductBracket_30900)
  simpa only [hc] using h

theorem twinProductBracket_31100 :
    TwinProductBracket 1000000000000 31100 (660163697496,660163700842) := by
  have hc : twinRoundedRun 31000 100 (660163704347,660163707683)=(660163697496,660163700842) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 31000 100 (660163704347,660163707683) (twinProductBracket_31000)
  simpa only [hc] using h

theorem twinProductBracket_31200 :
    TwinProductBracket 1000000000000 31200 (660163689330,660163692688) := by
  have hc : twinRoundedRun 31100 100 (660163697496,660163700842)=(660163689330,660163692688) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 31100 100 (660163697496,660163700842) (twinProductBracket_31100)
  simpa only [hc] using h

end TwinJacobsthal
