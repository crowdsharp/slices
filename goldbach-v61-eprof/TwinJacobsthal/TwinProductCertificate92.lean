import TwinJacobsthal.TwinProductCertificate91

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_36500 :
    TwinProductBracket 1000000000000 36500 (660163394105,660163397971) := by
  have hc : twinRoundedRun 36400 100 (660163398577,660163402434)=(660163394105,660163397971) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 36400 100 (660163398577,660163402434) (twinProductBracket_36400)
  simpa only [hc] using h

theorem twinProductBracket_36600 :
    TwinProductBracket 1000000000000 36600 (660163388667,660163392544) := by
  have hc : twinRoundedRun 36500 100 (660163394105,660163397971)=(660163388667,660163392544) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 36500 100 (660163394105,660163397971) (twinProductBracket_36500)
  simpa only [hc] using h

theorem twinProductBracket_36700 :
    TwinProductBracket 1000000000000 36700 (660163383750,660163387637) := by
  have hc : twinRoundedRun 36600 100 (660163388667,660163392544)=(660163383750,660163387637) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 36600 100 (660163388667,660163392544) (twinProductBracket_36600)
  simpa only [hc] using h

theorem twinProductBracket_36800 :
    TwinProductBracket 1000000000000 36800 (660163377881,660163381780) := by
  have hc : twinRoundedRun 36700 100 (660163383750,660163387637)=(660163377881,660163381780) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 36700 100 (660163383750,660163387637) (twinProductBracket_36700)
  simpa only [hc] using h

end TwinJacobsthal
