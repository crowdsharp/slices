import TwinJacobsthal.TwinProductCertificate24

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_09700 :
    TwinProductBracket 1000000000000 9700 (660168514178,660168515371) := by
  have hc : twinRoundedRun 9600 100 (660168606425,660168607605)=(660168514178,660168515371) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 9600 100 (660168606425,660168607605) (twinProductBracket_09600)
  simpa only [hc] using h

theorem twinProductBracket_09800 :
    TwinProductBracket 1000000000000 9800 (660168437835,660168439039) := by
  have hc : twinRoundedRun 9700 100 (660168514178,660168515371)=(660168437835,660168439039) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 9700 100 (660168514178,660168515371) (twinProductBracket_09700)
  simpa only [hc] using h

theorem twinProductBracket_09900 :
    TwinProductBracket 1000000000000 9900 (660168356077,660168357293) := by
  have hc : twinRoundedRun 9800 100 (660168437835,660168439039)=(660168356077,660168357293) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 9800 100 (660168437835,660168439039) (twinProductBracket_09800)
  simpa only [hc] using h

theorem twinProductBracket_10000 :
    TwinProductBracket 1000000000000 10000 (660168295874,660168297099) := by
  have hc : twinRoundedRun 9900 100 (660168356077,660168357293)=(660168295874,660168297099) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 9900 100 (660168356077,660168357293) (twinProductBracket_09900)
  simpa only [hc] using h

end TwinJacobsthal
