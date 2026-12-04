import TwinJacobsthal.TwinProductCertificate36

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_14500 :
    TwinProductBracket 1000000000000 14500 (660166152759,660166154453) := by
  have hc : twinRoundedRun 14400 100 (660166190775,660166192457)=(660166152759,660166154453) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 14400 100 (660166190775,660166192457) (twinProductBracket_14400)
  simpa only [hc] using h

theorem twinProductBracket_14600 :
    TwinProductBracket 1000000000000 14600 (660166115325,660166117031) := by
  have hc : twinRoundedRun 14500 100 (660166152759,660166154453)=(660166115325,660166117031) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 14500 100 (660166152759,660166154453) (twinProductBracket_14500)
  simpa only [hc] using h

theorem twinProductBracket_14700 :
    TwinProductBracket 1000000000000 14700 (660166084560,660166086276) := by
  have hc : twinRoundedRun 14600 100 (660166115325,660166117031)=(660166084560,660166086276) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 14600 100 (660166115325,660166117031) (twinProductBracket_14600)
  simpa only [hc] using h

theorem twinProductBracket_14800 :
    TwinProductBracket 1000000000000 14800 (660166042072,660166043802) := by
  have hc : twinRoundedRun 14700 100 (660166084560,660166086276)=(660166042072,660166043802) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 14700 100 (660166084560,660166086276) (twinProductBracket_14700)
  simpa only [hc] using h

end TwinJacobsthal
