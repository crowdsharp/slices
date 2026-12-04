import TwinJacobsthal.TwinProductCertificate90

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_36100 :
    TwinProductBracket 1000000000000 36100 (660163412153,660163415983) := by
  have hc : twinRoundedRun 36000 100 (660163417240,660163421060)=(660163412153,660163415983) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 36000 100 (660163417240,660163421060) (twinProductBracket_36000)
  simpa only [hc] using h

theorem twinProductBracket_36200 :
    TwinProductBracket 1000000000000 36200 (660163408106,660163411944) := by
  have hc : twinRoundedRun 36100 100 (660163412153,660163415983)=(660163408106,660163411944) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 36100 100 (660163412153,660163415983) (twinProductBracket_36100)
  simpa only [hc] using h

theorem twinProductBracket_36300 :
    TwinProductBracket 1000000000000 36300 (660163403078,660163406926) := by
  have hc : twinRoundedRun 36200 100 (660163408106,660163411944)=(660163403078,660163406926) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 36200 100 (660163408106,660163411944) (twinProductBracket_36200)
  simpa only [hc] using h

theorem twinProductBracket_36400 :
    TwinProductBracket 1000000000000 36400 (660163398577,660163402434) := by
  have hc : twinRoundedRun 36300 100 (660163403078,660163406926)=(660163398577,660163402434) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 36300 100 (660163403078,660163406926) (twinProductBracket_36300)
  simpa only [hc] using h

end TwinJacobsthal
