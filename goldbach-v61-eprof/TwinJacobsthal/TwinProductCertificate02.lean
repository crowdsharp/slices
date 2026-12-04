import TwinJacobsthal.TwinProductCertificate01

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_00500 :
    TwinProductBracket 1000000000000 500 (660342594308,660342594399) := by
  have hc : twinRoundedRun 400 100 (660398965442,660398965516)=(660342594308,660342594399) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 400 100 (660398965442,660398965516) (twinProductBracket_00400)
  simpa only [hc] using h

theorem twinProductBracket_00600 :
    TwinProductBracket 1000000000000 600 (660312120518,660312120623) := by
  have hc : twinRoundedRun 500 100 (660342594308,660342594399)=(660312120518,660312120623) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 500 100 (660342594308,660342594399) (twinProductBracket_00500)
  simpa only [hc] using h

theorem twinProductBracket_00700 :
    TwinProductBracket 1000000000000 700 (660286488564,660286488685) := by
  have hc : twinRoundedRun 600 100 (660312120518,660312120623)=(660286488564,660286488685) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 600 100 (660312120518,660312120623) (twinProductBracket_00600)
  simpa only [hc] using h

theorem twinProductBracket_00800 :
    TwinProductBracket 1000000000000 800 (660269836036,660269836171) := by
  have hc : twinRoundedRun 700 100 (660286488564,660286488685)=(660269836036,660269836171) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 700 100 (660286488564,660286488685) (twinProductBracket_00700)
  simpa only [hc] using h

end TwinJacobsthal
