import TwinJacobsthal.TwinProductCertificate49

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_19700 :
    TwinProductBracket 1000000000000 19700 (660164913698,660164915924) := by
  have hc : twinRoundedRun 19600 100 (660164925656,660164927875)=(660164913698,660164915924) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 19600 100 (660164925656,660164927875) (twinProductBracket_19600)
  simpa only [hc] using h

theorem twinProductBracket_19800 :
    TwinProductBracket 1000000000000 19800 (660164896763,660164898999) := by
  have hc : twinRoundedRun 19700 100 (660164913698,660164915924)=(660164896763,660164898999) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 19700 100 (660164913698,660164915924) (twinProductBracket_19700)
  simpa only [hc] using h

theorem twinProductBracket_19900 :
    TwinProductBracket 1000000000000 19900 (660164879999,660164882245) := by
  have hc : twinRoundedRun 19800 100 (660164896763,660164898999)=(660164879999,660164882245) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 19800 100 (660164896763,660164898999) (twinProductBracket_19800)
  simpa only [hc] using h

theorem twinProductBracket_20000 :
    TwinProductBracket 1000000000000 20000 (660164860100,660164862358) := by
  have hc : twinRoundedRun 19900 100 (660164879999,660164882245)=(660164860100,660164862358) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 19900 100 (660164879999,660164882245) (twinProductBracket_19900)
  simpa only [hc] using h

end TwinJacobsthal
