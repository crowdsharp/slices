import TwinJacobsthal.TwinProductCertificate60

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_24100 :
    TwinProductBracket 1000000000000 24100 (660164286814,660164289491) := by
  have hc : twinRoundedRun 24000 100 (660164301661,660164304325)=(660164286814,660164289491) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 24000 100 (660164301661,660164304325) (twinProductBracket_24000)
  simpa only [hc] using h

theorem twinProductBracket_24200 :
    TwinProductBracket 1000000000000 24200 (660164273214,660164275903) := by
  have hc : twinRoundedRun 24100 100 (660164286814,660164289491)=(660164273214,660164275903) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 24100 100 (660164286814,660164289491) (twinProductBracket_24100)
  simpa only [hc] using h

theorem twinProductBracket_24300 :
    TwinProductBracket 1000000000000 24300 (660164265345,660164268041) := by
  have hc : twinRoundedRun 24200 100 (660164273214,660164275903)=(660164265345,660164268041) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 24200 100 (660164273214,660164275903) (twinProductBracket_24200)
  simpa only [hc] using h

theorem twinProductBracket_24400 :
    TwinProductBracket 1000000000000 24400 (660164256439,660164259143) := by
  have hc : twinRoundedRun 24300 100 (660164265345,660164268041)=(660164256439,660164259143) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 24300 100 (660164265345,660164268041) (twinProductBracket_24300)
  simpa only [hc] using h

end TwinJacobsthal
