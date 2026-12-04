import TwinJacobsthal.TwinProductCertificate66

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_26500 :
    TwinProductBracket 1000000000000 26500 (660164050567,660164053473) := by
  have hc : twinRoundedRun 26400 100 (660164060010,660164062906)=(660164050567,660164053473) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 26400 100 (660164060010,660164062906) (twinProductBracket_26400)
  simpa only [hc] using h

theorem twinProductBracket_26600 :
    TwinProductBracket 1000000000000 26600 (660164043072,660164045986) := by
  have hc : twinRoundedRun 26500 100 (660164050567,660164053473)=(660164043072,660164045986) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 26500 100 (660164050567,660164053473) (twinProductBracket_26500)
  simpa only [hc] using h

theorem twinProductBracket_26700 :
    TwinProductBracket 1000000000000 26700 (660164033781,660164036705) := by
  have hc : twinRoundedRun 26600 100 (660164043072,660164045986)=(660164033781,660164036705) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 26600 100 (660164043072,660164045986) (twinProductBracket_26600)
  simpa only [hc] using h

theorem twinProductBracket_26800 :
    TwinProductBracket 1000000000000 26800 (660164023614,660164026549) := by
  have hc : twinRoundedRun 26700 100 (660164033781,660164036705)=(660164023614,660164026549) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 26700 100 (660164033781,660164036705) (twinProductBracket_26700)
  simpa only [hc] using h

end TwinJacobsthal
