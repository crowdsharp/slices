import TwinJacobsthal.TwinProductCertificate13

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_05300 :
    TwinProductBracket 1000000000000 5300 (660174914032,660174914730) := by
  have hc : twinRoundedRun 5200 100 (660175153412,660175154100)=(660174914032,660174914730) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 5200 100 (660175153412,660175154100) (twinProductBracket_05200)
  simpa only [hc] using h

theorem twinProductBracket_05400 :
    TwinProductBracket 1000000000000 5400 (660174683489,660174684197) := by
  have hc : twinRoundedRun 5300 100 (660174914032,660174914730)=(660174683489,660174684197) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 5300 100 (660174914032,660174914730) (twinProductBracket_05300)
  simpa only [hc] using h

theorem twinProductBracket_05500 :
    TwinProductBracket 1000000000000 5500 (660174393738,660174394459) := by
  have hc : twinRoundedRun 5400 100 (660174683489,660174684197)=(660174393738,660174394459) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 5400 100 (660174683489,660174684197) (twinProductBracket_05400)
  simpa only [hc] using h

theorem twinProductBracket_05600 :
    TwinProductBracket 1000000000000 5600 (660174114154,660174114888) := by
  have hc : twinRoundedRun 5500 100 (660174393738,660174394459)=(660174114154,660174114888) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 5500 100 (660174393738,660174394459) (twinProductBracket_05500)
  simpa only [hc] using h

end TwinJacobsthal
