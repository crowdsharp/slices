import TwinJacobsthal.TwinProductCertificate44

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_17700 :
    TwinProductBracket 1000000000000 17700 (660165289285,660165291313) := by
  have hc : twinRoundedRun 17600 100 (660165306241,660165308261)=(660165289285,660165291313) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 17600 100 (660165306241,660165308261) (twinProductBracket_17600)
  simpa only [hc] using h

theorem twinProductBracket_17800 :
    TwinProductBracket 1000000000000 17800 (660165268327,660165270365) := by
  have hc : twinRoundedRun 17700 100 (660165289285,660165291313)=(660165268327,660165270365) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 17700 100 (660165289285,660165291313) (twinProductBracket_17700)
  simpa only [hc] using h

theorem twinProductBracket_17900 :
    TwinProductBracket 1000000000000 17900 (660165251745,660165253791) := by
  have hc : twinRoundedRun 17800 100 (660165268327,660165270365)=(660165251745,660165253791) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 17800 100 (660165268327,660165270365) (twinProductBracket_17800)
  simpa only [hc] using h

theorem twinProductBracket_18000 :
    TwinProductBracket 1000000000000 18000 (660165223040,660165225100) := by
  have hc : twinRoundedRun 17900 100 (660165251745,660165253791)=(660165223040,660165225100) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 17900 100 (660165251745,660165253791) (twinProductBracket_17900)
  simpa only [hc] using h

end TwinJacobsthal
