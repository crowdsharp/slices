import TwinJacobsthal.TwinProductCertificate35

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_14100 :
    TwinProductBracket 1000000000000 14100 (660166268779,660166270437) := by
  have hc : twinRoundedRun 14000 100 (660166302227,660166303875)=(660166268779,660166270437) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 14000 100 (660166302227,660166303875) (twinProductBracket_14000)
  simpa only [hc] using h

theorem twinProductBracket_14200 :
    TwinProductBracket 1000000000000 14200 (660166242421,660166244087) := by
  have hc : twinRoundedRun 14100 100 (660166268779,660166270437)=(660166242421,660166244087) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 14100 100 (660166268779,660166270437) (twinProductBracket_14100)
  simpa only [hc] using h

theorem twinProductBracket_14300 :
    TwinProductBracket 1000000000000 14300 (660166219655,660166221328) := by
  have hc : twinRoundedRun 14200 100 (660166242421,660166244087)=(660166219655,660166221328) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 14200 100 (660166242421,660166244087) (twinProductBracket_14200)
  simpa only [hc] using h

theorem twinProductBracket_14400 :
    TwinProductBracket 1000000000000 14400 (660166190775,660166192457) := by
  have hc : twinRoundedRun 14300 100 (660166219655,660166221328)=(660166190775,660166192457) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 14300 100 (660166219655,660166221328) (twinProductBracket_14300)
  simpa only [hc] using h

end TwinJacobsthal
