import TwinJacobsthal.TwinProductCertificate41

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_16500 :
    TwinProductBracket 1000000000000 16500 (660165560157,660165562065) := by
  have hc : twinRoundedRun 16400 100 (660165589441,660165591337)=(660165560157,660165562065) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 16400 100 (660165589441,660165591337) (twinProductBracket_16400)
  simpa only [hc] using h

theorem twinProductBracket_16600 :
    TwinProductBracket 1000000000000 16600 (660165543280,660165545195) := by
  have hc : twinRoundedRun 16500 100 (660165560157,660165562065)=(660165543280,660165545195) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 16500 100 (660165560157,660165562065) (twinProductBracket_16500)
  simpa only [hc] using h

theorem twinProductBracket_16700 :
    TwinProductBracket 1000000000000 16700 (660165512317,660165514245) := by
  have hc : twinRoundedRun 16600 100 (660165543280,660165545195)=(660165512317,660165514245) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 16600 100 (660165543280,660165545195) (twinProductBracket_16600)
  simpa only [hc] using h

theorem twinProductBracket_16800 :
    TwinProductBracket 1000000000000 16800 (660165495835,660165497770) := by
  have hc : twinRoundedRun 16700 100 (660165512317,660165514245)=(660165495835,660165497770) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 16700 100 (660165512317,660165514245) (twinProductBracket_16700)
  simpa only [hc] using h

end TwinJacobsthal
