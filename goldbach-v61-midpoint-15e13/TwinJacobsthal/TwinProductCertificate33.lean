import TwinJacobsthal.TwinProductCertificate32

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_12900 :
    TwinProductBracket 1000000000000 12900 (660166730566,660166732097) := by
  have hc : twinRoundedRun 12800 100 (660166766555,660166768077)=(660166730566,660166732097) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 12800 100 (660166766555,660166768077) (twinProductBracket_12800)
  simpa only [hc] using h

theorem twinProductBracket_13000 :
    TwinProductBracket 1000000000000 13000 (660166683272,660166684815) := by
  have hc : twinRoundedRun 12900 100 (660166730566,660166732097)=(660166683272,660166684815) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 12900 100 (660166730566,660166732097) (twinProductBracket_12900)
  simpa only [hc] using h

theorem twinProductBracket_13100 :
    TwinProductBracket 1000000000000 13100 (660166640550,660166642104) := by
  have hc : twinRoundedRun 13000 100 (660166683272,660166684815)=(660166640550,660166642104) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 13000 100 (660166683272,660166684815) (twinProductBracket_13000)
  simpa only [hc] using h

theorem twinProductBracket_13200 :
    TwinProductBracket 1000000000000 13200 (660166594722,660166596288) := by
  have hc : twinRoundedRun 13100 100 (660166640550,660166642104)=(660166594722,660166596288) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 13100 100 (660166640550,660166642104) (twinProductBracket_13100)
  simpa only [hc] using h

end TwinJacobsthal
