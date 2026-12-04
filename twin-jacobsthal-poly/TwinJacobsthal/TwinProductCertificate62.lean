import TwinJacobsthal.TwinProductCertificate61

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_24500 :
    TwinProductBracket 1000000000000 24500 (660164245386,660164248100) := by
  have hc : twinRoundedRun 24400 100 (660164256439,660164259143)=(660164245386,660164248100) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 24400 100 (660164256439,660164259143) (twinProductBracket_24400)
  simpa only [hc] using h

theorem twinProductBracket_24600 :
    TwinProductBracket 1000000000000 24600 (660164236614,660164239336) := by
  have hc : twinRoundedRun 24500 100 (660164245386,660164248100)=(660164236614,660164239336) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 24500 100 (660164245386,660164248100) (twinProductBracket_24500)
  simpa only [hc] using h

theorem twinProductBracket_24700 :
    TwinProductBracket 1000000000000 24700 (660164226839,660164229570) := by
  have hc : twinRoundedRun 24600 100 (660164236614,660164239336)=(660164226839,660164229570) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 24600 100 (660164236614,660164239336) (twinProductBracket_24600)
  simpa only [hc] using h

theorem twinProductBracket_24800 :
    TwinProductBracket 1000000000000 24800 (660164218220,660164220959) := by
  have hc : twinRoundedRun 24700 100 (660164226839,660164229570)=(660164218220,660164220959) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 24700 100 (660164226839,660164229570) (twinProductBracket_24700)
  simpa only [hc] using h

end TwinJacobsthal
