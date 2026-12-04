import TwinJacobsthal.TwinProductCertificate63

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_25300 :
    TwinProductBracket 1000000000000 25300 (660164170822,660164173606) := by
  have hc : twinRoundedRun 25200 100 (660164178080,660164180857)=(660164170822,660164173606) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 25200 100 (660164178080,660164180857) (twinProductBracket_25200)
  simpa only [hc] using h

theorem twinProductBracket_25400 :
    TwinProductBracket 1000000000000 25400 (660164158476,660164161272) := by
  have hc : twinRoundedRun 25300 100 (660164170822,660164173606)=(660164158476,660164161272) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 25300 100 (660164170822,660164173606) (twinProductBracket_25300)
  simpa only [hc] using h

theorem twinProductBracket_25500 :
    TwinProductBracket 1000000000000 25500 (660164148273,660164151079) := by
  have hc : twinRoundedRun 25400 100 (660164158476,660164161272)=(660164148273,660164151079) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 25400 100 (660164158476,660164161272) (twinProductBracket_25400)
  simpa only [hc] using h

theorem twinProductBracket_25600 :
    TwinProductBracket 1000000000000 25600 (660164140184,660164142998) := by
  have hc : twinRoundedRun 25500 100 (660164148273,660164151079)=(660164140184,660164142998) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 25500 100 (660164148273,660164151079) (twinProductBracket_25500)
  simpa only [hc] using h

end TwinJacobsthal
