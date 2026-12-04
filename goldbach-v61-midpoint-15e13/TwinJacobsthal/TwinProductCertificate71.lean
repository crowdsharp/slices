import TwinJacobsthal.TwinProductCertificate70

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_28100 :
    TwinProductBracket 1000000000000 28100 (660163912314,660163915376) := by
  have hc : twinRoundedRun 28000 100 (660163921546,660163924597)=(660163912314,660163915376) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 28000 100 (660163921546,660163924597) (twinProductBracket_28000)
  simpa only [hc] using h

theorem twinProductBracket_28200 :
    TwinProductBracket 1000000000000 28200 (660163906476,660163909545) := by
  have hc : twinRoundedRun 28100 100 (660163912314,660163915376)=(660163906476,660163909545) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 28100 100 (660163912314,660163915376) (twinProductBracket_28100)
  simpa only [hc] using h

theorem twinProductBracket_28300 :
    TwinProductBracket 1000000000000 28300 (660163899028,660163902106) := by
  have hc : twinRoundedRun 28200 100 (660163906476,660163909545)=(660163899028,660163902106) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 28200 100 (660163906476,660163909545) (twinProductBracket_28200)
  simpa only [hc] using h

theorem twinProductBracket_28400 :
    TwinProductBracket 1000000000000 28400 (660163893273,660163896358) := by
  have hc : twinRoundedRun 28300 100 (660163899028,660163902106)=(660163893273,660163896358) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 28300 100 (660163899028,660163902106) (twinProductBracket_28300)
  simpa only [hc] using h

end TwinJacobsthal
