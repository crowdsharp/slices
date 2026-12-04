import TwinJacobsthal.TwinProductCertificate21

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_08500 :
    TwinProductBracket 1000000000000 8500 (660169621615,660169622670) := by
  have hc : twinRoundedRun 8400 100 (660169695779,660169696826)=(660169621615,660169622670) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 8400 100 (660169695779,660169696826) (twinProductBracket_08400)
  simpa only [hc] using h

theorem twinProductBracket_08600 :
    TwinProductBracket 1000000000000 8600 (660169513197,660169514264) := by
  have hc : twinRoundedRun 8500 100 (660169621615,660169622670)=(660169513197,660169514264) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 8500 100 (660169621615,660169622670) (twinProductBracket_08500)
  simpa only [hc] using h

theorem twinProductBracket_08700 :
    TwinProductBracket 1000000000000 8700 (660169398655,660169399735) := by
  have hc : twinRoundedRun 8600 100 (660169513197,660169514264)=(660169398655,660169399735) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 8600 100 (660169513197,660169514264) (twinProductBracket_08600)
  simpa only [hc] using h

theorem twinProductBracket_08800 :
    TwinProductBracket 1000000000000 8800 (660169303621,660169304712) := by
  have hc : twinRoundedRun 8700 100 (660169398655,660169399735)=(660169303621,660169304712) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 8700 100 (660169398655,660169399735) (twinProductBracket_08700)
  simpa only [hc] using h

end TwinJacobsthal
