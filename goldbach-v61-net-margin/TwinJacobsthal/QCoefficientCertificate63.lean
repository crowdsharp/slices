import TwinJacobsthal.QCoefficientCertificate62

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_24900 :
    QLeadingProductBracket 1000000000000 24900 (1357629686332,1357629689081) := by
  have hc : qLeadingRoundedRun 24800 100 (1357629633566,1357629636307)=(1357629686332,1357629689081) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 24800 100 (1357629633566,1357629636307) (qLeadingProductBracket_24800)
  simpa only [hc] using h

theorem qLeadingProductBracket_25000 :
    QLeadingProductBracket 1000000000000 25000 (1357629758302,1357629761062) := by
  have hc : qLeadingRoundedRun 24900 100 (1357629686332,1357629689081)=(1357629758302,1357629761062) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 24900 100 (1357629686332,1357629689081) (qLeadingProductBracket_24900)
  simpa only [hc] using h

theorem qLeadingProductBracket_25100 :
    QLeadingProductBracket 1000000000000 25100 (1357629810210,1357629812978) := by
  have hc : qLeadingRoundedRun 25000 100 (1357629758302,1357629761062)=(1357629810210,1357629812978) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 25000 100 (1357629758302,1357629761062) (qLeadingProductBracket_25000)
  simpa only [hc] using h

theorem qLeadingProductBracket_25200 :
    QLeadingProductBracket 1000000000000 25200 (1357629881037,1357629883816) := by
  have hc : qLeadingRoundedRun 25100 100 (1357629810210,1357629812978)=(1357629881037,1357629883816) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 25100 100 (1357629810210,1357629812978) (qLeadingProductBracket_25100)
  simpa only [hc] using h

end TwinJacobsthal
