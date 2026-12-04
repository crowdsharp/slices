import TwinJacobsthal.TwinProductCertificate16

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_06500 :
    TwinProductBracket 1000000000000 6500 (660172225859,660172226697) := by
  have hc : twinRoundedRun 6400 100 (660172352551,660172353381)=(660172225859,660172226697) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 6400 100 (660172352551,660172353381) (twinProductBracket_06400)
  simpa only [hc] using h

theorem twinProductBracket_06600 :
    TwinProductBracket 1000000000000 6600 (660172057052,660172057901) := by
  have hc : twinRoundedRun 6500 100 (660172225859,660172226697)=(660172057052,660172057901) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 6500 100 (660172225859,660172226697) (twinProductBracket_06500)
  simpa only [hc] using h

theorem twinProductBracket_06700 :
    TwinProductBracket 1000000000000 6700 (660171908015,660171908874) := by
  have hc : twinRoundedRun 6600 100 (660172057052,660172057901)=(660171908015,660171908874) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 6600 100 (660172057052,660172057901) (twinProductBracket_06600)
  simpa only [hc] using h

theorem twinProductBracket_06800 :
    TwinProductBracket 1000000000000 6800 (660171733945,660171734816) := by
  have hc : twinRoundedRun 6700 100 (660171908015,660171908874)=(660171733945,660171734816) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 6700 100 (660171908015,660171908874) (twinProductBracket_06700)
  simpa only [hc] using h

end TwinJacobsthal
