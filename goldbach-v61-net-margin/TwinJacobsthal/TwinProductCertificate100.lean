import TwinJacobsthal.TwinProductCertificate99

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_39700 :
    TwinProductBracket 1000000000000 39700 (660163256144,660163260312) := by
  have hc : twinRoundedRun 39600 100 (660163259508,660163263668)=(660163256144,660163260312) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 39600 100 (660163259508,660163263668) (twinProductBracket_39600)
  simpa only [hc] using h

theorem twinProductBracket_39800 :
    TwinProductBracket 1000000000000 39800 (660163251543,660163255722) := by
  have hc : twinRoundedRun 39700 100 (660163256144,660163260312)=(660163251543,660163255722) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 39700 100 (660163256144,660163260312) (twinProductBracket_39700)
  simpa only [hc] using h

theorem twinProductBracket_39900 :
    TwinProductBracket 1000000000000 39900 (660163246549,660163250740) := by
  have hc : twinRoundedRun 39800 100 (660163251543,660163255722)=(660163246549,660163250740) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 39800 100 (660163251543,660163255722) (twinProductBracket_39800)
  simpa only [hc] using h

theorem twinProductBracket_40000 :
    TwinProductBracket 1000000000000 40000 (660163243237,660163247436) := by
  have hc : twinRoundedRun 39900 100 (660163246549,660163250740)=(660163243237,660163247436) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 39900 100 (660163246549,660163250740) (twinProductBracket_39900)
  simpa only [hc] using h

end TwinJacobsthal
