import TwinJacobsthal.TwinProductCertificate25

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_10100 :
    TwinProductBracket 1000000000000 10100 (660168224086,660168225322) := by
  have hc : twinRoundedRun 10000 100 (660168295874,660168297099)=(660168224086,660168225322) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 10000 100 (660168295874,660168297099) (twinProductBracket_10000)
  simpa only [hc] using h

theorem twinProductBracket_10200 :
    TwinProductBracket 1000000000000 10200 (660168147192,660168148440) := by
  have hc : twinRoundedRun 10100 100 (660168224086,660168225322)=(660168147192,660168148440) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 10100 100 (660168224086,660168225322) (twinProductBracket_10100)
  simpa only [hc] using h

theorem twinProductBracket_10300 :
    TwinProductBracket 1000000000000 10300 (660168084381,660168085639) := by
  have hc : twinRoundedRun 10200 100 (660168147192,660168148440)=(660168084381,660168085639) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 10200 100 (660168147192,660168148440) (twinProductBracket_10200)
  simpa only [hc] using h

theorem twinProductBracket_10400 :
    TwinProductBracket 1000000000000 10400 (660168010284,660168011554) := by
  have hc : twinRoundedRun 10300 100 (660168084381,660168085639)=(660168010284,660168011554) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 10300 100 (660168084381,660168085639) (twinProductBracket_10300)
  simpa only [hc] using h

end TwinJacobsthal
