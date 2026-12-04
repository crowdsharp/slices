import TwinJacobsthal.TwinProductCertificate89

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_35700 :
    TwinProductBracket 1000000000000 35700 (660163432142,660163435933) := by
  have hc : twinRoundedRun 35600 100 (660163434222,660163438009)=(660163432142,660163435933) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 35600 100 (660163434222,660163438009) (twinProductBracket_35600)
  simpa only [hc] using h

theorem twinProductBracket_35800 :
    TwinProductBracket 1000000000000 35800 (660163428523,660163432321) := by
  have hc : twinRoundedRun 35700 100 (660163432142,660163435933)=(660163428523,660163432321) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 35700 100 (660163432142,660163435933) (twinProductBracket_35700)
  simpa only [hc] using h

theorem twinProductBracket_35900 :
    TwinProductBracket 1000000000000 35900 (660163422350,660163426160) := by
  have hc : twinRoundedRun 35800 100 (660163428523,660163432321)=(660163422350,660163426160) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 35800 100 (660163428523,660163432321) (twinProductBracket_35800)
  simpa only [hc] using h

theorem twinProductBracket_36000 :
    TwinProductBracket 1000000000000 36000 (660163417240,660163421060) := by
  have hc : twinRoundedRun 35900 100 (660163422350,660163426160)=(660163417240,660163421060) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 35900 100 (660163422350,660163426160) (twinProductBracket_35900)
  simpa only [hc] using h

end TwinJacobsthal
