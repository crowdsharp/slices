import TwinJacobsthal.TwinProductCertificate20

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_08100 :
    TwinProductBracket 1000000000000 8100 (660170016106,660170017120) := by
  have hc : twinRoundedRun 8000 100 (660170128061,660170129064)=(660170016106,660170017120) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 8000 100 (660170128061,660170129064) (twinProductBracket_08000)
  simpa only [hc] using h

theorem twinProductBracket_08200 :
    TwinProductBracket 1000000000000 8200 (660169916603,660169917627) := by
  have hc : twinRoundedRun 8100 100 (660170016106,660170017120)=(660169916603,660169917627) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 8100 100 (660170016106,660170017120) (twinProductBracket_08100)
  simpa only [hc] using h

theorem twinProductBracket_08300 :
    TwinProductBracket 1000000000000 8300 (660169780920,660169781958) := by
  have hc : twinRoundedRun 8200 100 (660169916603,660169917627)=(660169780920,660169781958) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 8200 100 (660169916603,660169917627) (twinProductBracket_08200)
  simpa only [hc] using h

theorem twinProductBracket_08400 :
    TwinProductBracket 1000000000000 8400 (660169695779,660169696826) := by
  have hc : twinRoundedRun 8300 100 (660169780920,660169781958)=(660169695779,660169696826) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 8300 100 (660169780920,660169781958) (twinProductBracket_08300)
  simpa only [hc] using h

end TwinJacobsthal
