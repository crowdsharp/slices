import TwinJacobsthal.TwinProductCertificate46

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_18500 :
    TwinProductBracket 1000000000000 18500 (660165115974,660165118088) := by
  have hc : twinRoundedRun 18400 100 (660165137327,660165139430)=(660165115974,660165118088) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 18400 100 (660165137327,660165139430) (twinProductBracket_18400)
  simpa only [hc] using h

theorem twinProductBracket_18600 :
    TwinProductBracket 1000000000000 18600 (660165096774,660165098898) := by
  have hc : twinRoundedRun 18500 100 (660165115974,660165118088)=(660165096774,660165098898) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 18500 100 (660165115974,660165118088) (twinProductBracket_18500)
  simpa only [hc] using h

theorem twinProductBracket_18700 :
    TwinProductBracket 1000000000000 18700 (660165085395,660165087525) := by
  have hc : twinRoundedRun 18600 100 (660165096774,660165098898)=(660165085395,660165087525) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 18600 100 (660165096774,660165098898) (twinProductBracket_18600)
  simpa only [hc] using h

theorem twinProductBracket_18800 :
    TwinProductBracket 1000000000000 18800 (660165064734,660165066875) := by
  have hc : twinRoundedRun 18700 100 (660165085395,660165087525)=(660165064734,660165066875) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 18700 100 (660165085395,660165087525) (twinProductBracket_18700)
  simpa only [hc] using h

end TwinJacobsthal
