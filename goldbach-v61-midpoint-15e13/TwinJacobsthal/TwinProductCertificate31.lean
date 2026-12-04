import TwinJacobsthal.TwinProductCertificate30

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_12100 :
    TwinProductBracket 1000000000000 12100 (660167103524,660167104967) := by
  have hc : twinRoundedRun 12000 100 (660167144471,660167145905)=(660167103524,660167104967) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 12000 100 (660167144471,660167145905) (twinProductBracket_12000)
  simpa only [hc] using h

theorem twinProductBracket_12200 :
    TwinProductBracket 1000000000000 12200 (660167054220,660167055674) := by
  have hc : twinRoundedRun 12100 100 (660167103524,660167104967)=(660167054220,660167055674) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 12100 100 (660167103524,660167104967) (twinProductBracket_12100)
  simpa only [hc] using h

theorem twinProductBracket_12300 :
    TwinProductBracket 1000000000000 12300 (660167001417,660167002883) := by
  have hc : twinRoundedRun 12200 100 (660167054220,660167055674)=(660167001417,660167002883) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 12200 100 (660167054220,660167055674) (twinProductBracket_12200)
  simpa only [hc] using h

theorem twinProductBracket_12400 :
    TwinProductBracket 1000000000000 12400 (660166962460,660166963935) := by
  have hc : twinRoundedRun 12300 100 (660167001417,660167002883)=(660166962460,660166963935) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 12300 100 (660167001417,660167002883) (twinProductBracket_12300)
  simpa only [hc] using h

end TwinJacobsthal
