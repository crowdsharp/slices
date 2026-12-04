import TwinJacobsthal.TwinProductCertificate06

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_02500 :
    TwinProductBracket 1000000000000 2500 (660191851844,660191852207) := by
  have hc : twinRoundedRun 2400 100 (660192957216,660192957569)=(660191851844,660191852207) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 2400 100 (660192957216,660192957569) (twinProductBracket_02400)
  simpa only [hc] using h

theorem twinProductBracket_02600 :
    TwinProductBracket 1000000000000 2600 (660190734329,660190734703) := by
  have hc : twinRoundedRun 2500 100 (660191851844,660191852207)=(660190734329,660190734703) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 2500 100 (660191851844,660191852207) (twinProductBracket_02500)
  simpa only [hc] using h

theorem twinProductBracket_02700 :
    TwinProductBracket 1000000000000 2700 (660189333561,660189333950) := by
  have hc : twinRoundedRun 2600 100 (660190734329,660190734703)=(660189333561,660189333950) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 2600 100 (660190734329,660190734703) (twinProductBracket_02600)
  simpa only [hc] using h

theorem twinProductBracket_02800 :
    TwinProductBracket 1000000000000 2800 (660188108393,660188108796) := by
  have hc : twinRoundedRun 2700 100 (660189333561,660189333950)=(660188108393,660188108796) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 2700 100 (660189333561,660189333950) (twinProductBracket_02700)
  simpa only [hc] using h

end TwinJacobsthal
