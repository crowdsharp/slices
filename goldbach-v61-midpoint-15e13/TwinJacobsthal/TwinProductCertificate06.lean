import TwinJacobsthal.TwinProductCertificate05

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_02100 :
    TwinProductBracket 1000000000000 2100 (660198138402,660198138715) := by
  have hc : twinRoundedRun 2000 100 (660200333780,660200334079)=(660198138402,660198138715) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 2000 100 (660200333780,660200334079) (twinProductBracket_02000)
  simpa only [hc] using h

theorem twinProductBracket_02200 :
    TwinProductBracket 1000000000000 2200 (660196694803,660196695126) := by
  have hc : twinRoundedRun 2100 100 (660198138402,660198138715)=(660196694803,660196695126) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 2100 100 (660198138402,660198138715) (twinProductBracket_02100)
  simpa only [hc] using h

theorem twinProductBracket_02300 :
    TwinProductBracket 1000000000000 2300 (660194739421,660194739759) := by
  have hc : twinRoundedRun 2200 100 (660196694803,660196695126)=(660194739421,660194739759) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 2200 100 (660196694803,660196695126) (twinProductBracket_02200)
  simpa only [hc] using h

theorem twinProductBracket_02400 :
    TwinProductBracket 1000000000000 2400 (660192957216,660192957569) := by
  have hc : twinRoundedRun 2300 100 (660194739421,660194739759)=(660192957216,660192957569) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 2300 100 (660194739421,660194739759) (twinProductBracket_02300)
  simpa only [hc] using h

end TwinJacobsthal
