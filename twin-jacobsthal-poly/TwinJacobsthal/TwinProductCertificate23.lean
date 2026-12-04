import TwinJacobsthal.TwinProductCertificate22

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_08900 :
    TwinProductBracket 1000000000000 8900 (660169193871,660169194975) := by
  have hc : twinRoundedRun 8800 100 (660169303621,660169304712)=(660169193871,660169194975) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 8800 100 (660169303621,660169304712) (twinProductBracket_08800)
  simpa only [hc] using h

theorem twinProductBracket_09000 :
    TwinProductBracket 1000000000000 9000 (660169119728,660169120841) := by
  have hc : twinRoundedRun 8900 100 (660169193871,660169194975)=(660169119728,660169120841) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 8900 100 (660169193871,660169194975) (twinProductBracket_08900)
  simpa only [hc] using h

theorem twinProductBracket_09100 :
    TwinProductBracket 1000000000000 9100 (660169030787,660169031911) := by
  have hc : twinRoundedRun 9000 100 (660169119728,660169120841)=(660169030787,660169031911) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 9000 100 (660169119728,660169120841) (twinProductBracket_09000)
  simpa only [hc] using h

theorem twinProductBracket_09200 :
    TwinProductBracket 1000000000000 9200 (660168936166,660168937302) := by
  have hc : twinRoundedRun 9100 100 (660169030787,660169031911)=(660168936166,660168937302) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 9100 100 (660169030787,660169031911) (twinProductBracket_09100)
  simpa only [hc] using h

end TwinJacobsthal
