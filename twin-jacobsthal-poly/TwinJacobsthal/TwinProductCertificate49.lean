import TwinJacobsthal.TwinProductCertificate48

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_19300 :
    TwinProductBracket 1000000000000 19300 (660164988473,660164990656) := by
  have hc : twinRoundedRun 19200 100 (660165008095,660165010267)=(660164988473,660164990656) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 19200 100 (660165008095,660165010267) (twinProductBracket_19200)
  simpa only [hc] using h

theorem twinProductBracket_19400 :
    TwinProductBracket 1000000000000 19400 (660164972602,660164974794) := by
  have hc : twinRoundedRun 19300 100 (660164988473,660164990656)=(660164972602,660164974794) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 19300 100 (660164988473,660164990656) (twinProductBracket_19300)
  simpa only [hc] using h

theorem twinProductBracket_19500 :
    TwinProductBracket 1000000000000 19500 (660164944661,660164946869) := by
  have hc : twinRoundedRun 19400 100 (660164972602,660164974794)=(660164944661,660164946869) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 19400 100 (660164972602,660164974794) (twinProductBracket_19400)
  simpa only [hc] using h

theorem twinProductBracket_19600 :
    TwinProductBracket 1000000000000 19600 (660164925656,660164927875) := by
  have hc : twinRoundedRun 19500 100 (660164944661,660164946869)=(660164925656,660164927875) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 19500 100 (660164944661,660164946869) (twinProductBracket_19500)
  simpa only [hc] using h

end TwinJacobsthal
