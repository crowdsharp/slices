import TwinJacobsthal.TwinProductCertificate59

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_23700 :
    TwinProductBracket 1000000000000 23700 (660164337651,660164340284) := by
  have hc : twinRoundedRun 23600 100 (660164351825,660164354446)=(660164337651,660164340284) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 23600 100 (660164351825,660164354446) (twinProductBracket_23600)
  simpa only [hc] using h

theorem twinProductBracket_23800 :
    TwinProductBracket 1000000000000 23800 (660164327116,660164329758) := by
  have hc : twinRoundedRun 23700 100 (660164337651,660164340284)=(660164327116,660164329758) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 23700 100 (660164337651,660164340284) (twinProductBracket_23700)
  simpa only [hc] using h

theorem twinProductBracket_23900 :
    TwinProductBracket 1000000000000 23900 (660164312025,660164314680) := by
  have hc : twinRoundedRun 23800 100 (660164327116,660164329758)=(660164312025,660164314680) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 23800 100 (660164327116,660164329758) (twinProductBracket_23800)
  simpa only [hc] using h

theorem twinProductBracket_24000 :
    TwinProductBracket 1000000000000 24000 (660164301661,660164304325) := by
  have hc : twinRoundedRun 23900 100 (660164312025,660164314680)=(660164301661,660164304325) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 23900 100 (660164312025,660164314680) (twinProductBracket_23900)
  simpa only [hc] using h

end TwinJacobsthal
