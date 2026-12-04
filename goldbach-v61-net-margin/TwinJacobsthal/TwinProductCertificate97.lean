import TwinJacobsthal.TwinProductCertificate96

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_38500 :
    TwinProductBracket 1000000000000 38500 (660163305478,660163309532) := by
  have hc : twinRoundedRun 38400 100 (660163308161,660163312209)=(660163305478,660163309532) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 38400 100 (660163308161,660163312209) (twinProductBracket_38400)
  simpa only [hc] using h

theorem twinProductBracket_38600 :
    TwinProductBracket 1000000000000 38600 (660163302366,660163306427) := by
  have hc : twinRoundedRun 38500 100 (660163305478,660163309532)=(660163302366,660163306427) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 38500 100 (660163305478,660163309532) (twinProductBracket_38500)
  simpa only [hc] using h

theorem twinProductBracket_38700 :
    TwinProductBracket 1000000000000 38700 (660163297058,660163301131) := by
  have hc : twinRoundedRun 38600 100 (660163302366,660163306427)=(660163297058,660163301131) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 38600 100 (660163302366,660163306427) (twinProductBracket_38600)
  simpa only [hc] using h

theorem twinProductBracket_38800 :
    TwinProductBracket 1000000000000 38800 (660163292215,660163296299) := by
  have hc : twinRoundedRun 38700 100 (660163297058,660163301131)=(660163292215,660163296299) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 38700 100 (660163297058,660163301131) (twinProductBracket_38700)
  simpa only [hc] using h

end TwinJacobsthal
