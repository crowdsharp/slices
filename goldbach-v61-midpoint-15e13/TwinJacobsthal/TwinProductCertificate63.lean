import TwinJacobsthal.TwinProductCertificate62

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_24900 :
    TwinProductBracket 1000000000000 24900 (660164209663,660164212410) := by
  have hc : twinRoundedRun 24800 100 (660164218220,660164220959)=(660164209663,660164212410) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 24800 100 (660164218220,660164220959) (twinProductBracket_24800)
  simpa only [hc] using h

theorem twinProductBracket_25000 :
    TwinProductBracket 1000000000000 25000 (660164197989,660164200747) := by
  have hc : twinRoundedRun 24900 100 (660164209663,660164212410)=(660164197989,660164200747) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 24900 100 (660164209663,660164212410) (twinProductBracket_24900)
  simpa only [hc] using h

theorem twinProductBracket_25100 :
    TwinProductBracket 1000000000000 25100 (660164189569,660164192335) := by
  have hc : twinRoundedRun 25000 100 (660164197989,660164200747)=(660164189569,660164192335) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 25000 100 (660164197989,660164200747) (twinProductBracket_25000)
  simpa only [hc] using h

theorem twinProductBracket_25200 :
    TwinProductBracket 1000000000000 25200 (660164178080,660164180857) := by
  have hc : twinRoundedRun 25100 100 (660164189569,660164192335)=(660164178080,660164180857) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 25100 100 (660164189569,660164192335) (twinProductBracket_25100)
  simpa only [hc] using h

end TwinJacobsthal
