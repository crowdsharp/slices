import TwinJacobsthal.TwinProductCertificate19

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_07700 :
    TwinProductBracket 1000000000000 7700 (660170449974,660170450947) := by
  have hc : twinRoundedRun 7600 100 (660170585208,660170586169)=(660170449974,660170450947) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 7600 100 (660170585208,660170586169) (twinProductBracket_07600)
  simpa only [hc] using h

theorem twinProductBracket_07800 :
    TwinProductBracket 1000000000000 7800 (660170339915,660170340898) := by
  have hc : twinRoundedRun 7700 100 (660170449974,660170450947)=(660170339915,660170340898) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 7700 100 (660170449974,660170450947) (twinProductBracket_07700)
  simpa only [hc] using h

theorem twinProductBracket_07900 :
    TwinProductBracket 1000000000000 7900 (660170232863,660170233856) := by
  have hc : twinRoundedRun 7800 100 (660170339915,660170340898)=(660170232863,660170233856) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 7800 100 (660170339915,660170340898) (twinProductBracket_07800)
  simpa only [hc] using h

theorem twinProductBracket_08000 :
    TwinProductBracket 1000000000000 8000 (660170128061,660170129064) := by
  have hc : twinRoundedRun 7900 100 (660170232863,660170233856)=(660170128061,660170129064) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 7900 100 (660170232863,660170233856) (twinProductBracket_07900)
  simpa only [hc] using h

end TwinJacobsthal
