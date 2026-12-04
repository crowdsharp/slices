import TwinJacobsthal.TwinProductCertificate38

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_15300 :
    TwinProductBracket 1000000000000 15300 (660165887755,660165889538) := by
  have hc : twinRoundedRun 15200 100 (660165921781,660165923552)=(660165887755,660165889538) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 15200 100 (660165921781,660165923552) (twinProductBracket_15200)
  simpa only [hc] using h

theorem twinProductBracket_15400 :
    TwinProductBracket 1000000000000 15400 (660165854120,660165855915) := by
  have hc : twinRoundedRun 15300 100 (660165887755,660165889538)=(660165854120,660165855915) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 15300 100 (660165887755,660165889538) (twinProductBracket_15300)
  simpa only [hc] using h

theorem twinProductBracket_15500 :
    TwinProductBracket 1000000000000 15500 (660165823694,660165825500) := by
  have hc : twinRoundedRun 15400 100 (660165854120,660165855915)=(660165823694,660165825500) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 15400 100 (660165854120,660165855915) (twinProductBracket_15400)
  simpa only [hc] using h

theorem twinProductBracket_15600 :
    TwinProductBracket 1000000000000 15600 (660165801854,660165803668) := by
  have hc : twinRoundedRun 15500 100 (660165823694,660165825500)=(660165801854,660165803668) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 15500 100 (660165823694,660165825500) (twinProductBracket_15500)
  simpa only [hc] using h

end TwinJacobsthal
