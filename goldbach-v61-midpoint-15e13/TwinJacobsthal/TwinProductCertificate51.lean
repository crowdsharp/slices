import TwinJacobsthal.TwinProductCertificate50

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_20100 :
    TwinProductBracket 1000000000000 20100 (660164845308,660164847575) := by
  have hc : twinRoundedRun 20000 100 (660164860100,660164862358)=(660164845308,660164847575) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 20000 100 (660164860100,660164862358) (twinProductBracket_20000)
  simpa only [hc] using h

theorem twinProductBracket_20200 :
    TwinProductBracket 1000000000000 20200 (660164824140,660164826420) := by
  have hc : twinRoundedRun 20100 100 (660164845308,660164847575)=(660164824140,660164826420) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 20100 100 (660164845308,660164847575) (twinProductBracket_20100)
  simpa only [hc] using h

theorem twinProductBracket_20300 :
    TwinProductBracket 1000000000000 20300 (660164809643,660164811932) := by
  have hc : twinRoundedRun 20200 100 (660164824140,660164826420)=(660164809643,660164811932) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 20200 100 (660164824140,660164826420) (twinProductBracket_20200)
  simpa only [hc] using h

theorem twinProductBracket_20400 :
    TwinProductBracket 1000000000000 20400 (660164790521,660164792822) := by
  have hc : twinRoundedRun 20300 100 (660164809643,660164811932)=(660164790521,660164792822) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 20300 100 (660164809643,660164811932) (twinProductBracket_20300)
  simpa only [hc] using h

end TwinJacobsthal
