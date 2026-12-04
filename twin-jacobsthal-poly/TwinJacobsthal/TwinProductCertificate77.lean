import TwinJacobsthal.TwinProductCertificate76

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_30500 :
    TwinProductBracket 1000000000000 30500 (660163737180,660163740469) := by
  have hc : twinRoundedRun 30400 100 (660163743591,660163746871)=(660163737180,660163740469) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 30400 100 (660163743591,660163746871) (twinProductBracket_30400)
  simpa only [hc] using h

theorem twinProductBracket_30600 :
    TwinProductBracket 1000000000000 30600 (660163730808,660163734106) := by
  have hc : twinRoundedRun 30500 100 (660163737180,660163740469)=(660163730808,660163734106) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 30500 100 (660163737180,660163740469) (twinProductBracket_30500)
  simpa only [hc] using h

theorem twinProductBracket_30700 :
    TwinProductBracket 1000000000000 30700 (660163724484,660163727791) := by
  have hc : twinRoundedRun 30600 100 (660163730808,660163734106)=(660163724484,660163727791) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 30600 100 (660163730808,660163734106) (twinProductBracket_30600)
  simpa only [hc] using h

theorem twinProductBracket_30800 :
    TwinProductBracket 1000000000000 30800 (660163718891,660163722206) := by
  have hc : twinRoundedRun 30700 100 (660163724484,660163727791)=(660163718891,660163722206) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 30700 100 (660163724484,660163727791) (twinProductBracket_30700)
  simpa only [hc] using h

end TwinJacobsthal
