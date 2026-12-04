import TwinJacobsthal.TwinProductCertificate51

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_20500 :
    TwinProductBracket 1000000000000 20500 (660164777883,660164780192) := by
  have hc : twinRoundedRun 20400 100 (660164790521,660164792822)=(660164777883,660164780192) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 20400 100 (660164790521,660164792822) (twinProductBracket_20400)
  simpa only [hc] using h

theorem twinProductBracket_20600 :
    TwinProductBracket 1000000000000 20600 (660164762241,660164764560) := by
  have hc : twinRoundedRun 20500 100 (660164777883,660164780192)=(660164762241,660164764560) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 20500 100 (660164777883,660164780192) (twinProductBracket_20500)
  simpa only [hc] using h

theorem twinProductBracket_20700 :
    TwinProductBracket 1000000000000 20700 (660164751401,660164753727) := by
  have hc : twinRoundedRun 20600 100 (660164762241,660164764560)=(660164751401,660164753727) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 20600 100 (660164762241,660164764560) (twinProductBracket_20600)
  simpa only [hc] using h

theorem twinProductBracket_20800 :
    TwinProductBracket 1000000000000 20800 (660164732987,660164735325) := by
  have hc : twinRoundedRun 20700 100 (660164751401,660164753727)=(660164732987,660164735325) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 20700 100 (660164751401,660164753727) (twinProductBracket_20700)
  simpa only [hc] using h

end TwinJacobsthal
