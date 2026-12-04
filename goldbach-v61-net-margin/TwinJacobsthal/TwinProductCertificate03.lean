import TwinJacobsthal.TwinProductCertificate02

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_00900 :
    TwinProductBracket 1000000000000 900 (660255989157,660255989307) := by
  have hc : twinRoundedRun 800 100 (660269836036,660269836171)=(660255989157,660255989307) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 800 100 (660269836036,660269836171) (twinProductBracket_00800)
  simpa only [hc] using h

theorem twinProductBracket_01000 :
    TwinProductBracket 1000000000000 1000 (660245743887,660245744051) := by
  have hc : twinRoundedRun 900 100 (660255989157,660255989307)=(660245743887,660245744051) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 900 100 (660255989157,660255989307) (twinProductBracket_00900)
  simpa only [hc] using h

theorem twinProductBracket_01100 :
    TwinProductBracket 1000000000000 1100 (660236151934,660236152114) := by
  have hc : twinRoundedRun 1000 100 (660245743887,660245744051)=(660236151934,660236152114) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 1000 100 (660245743887,660245744051) (twinProductBracket_01000)
  simpa only [hc] using h

theorem twinProductBracket_01200 :
    TwinProductBracket 1000000000000 1200 (660230120756,660230120948) := by
  have hc : twinRoundedRun 1100 100 (660236151934,660236152114)=(660230120756,660230120948) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 1100 100 (660236151934,660236152114) (twinProductBracket_01100)
  simpa only [hc] using h

end TwinJacobsthal
