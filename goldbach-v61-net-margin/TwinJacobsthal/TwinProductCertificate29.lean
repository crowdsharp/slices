import TwinJacobsthal.TwinProductCertificate28

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_11300 :
    TwinProductBracket 1000000000000 11300 (660167494122,660167495484) := by
  have hc : twinRoundedRun 11200 100 (660167546203,660167547555)=(660167494122,660167495484) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 11200 100 (660167546203,660167547555) (twinProductBracket_11200)
  simpa only [hc] using h

theorem twinProductBracket_11400 :
    TwinProductBracket 1000000000000 11400 (660167442886,660167444258) := by
  have hc : twinRoundedRun 11300 100 (660167494122,660167495484)=(660167442886,660167444258) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 11300 100 (660167494122,660167495484) (twinProductBracket_11300)
  simpa only [hc] using h

theorem twinProductBracket_11500 :
    TwinProductBracket 1000000000000 11500 (660167387575,660167388958) := by
  have hc : twinRoundedRun 11400 100 (660167442886,660167444258)=(660167387575,660167388958) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 11400 100 (660167442886,660167444258) (twinProductBracket_11400)
  simpa only [hc] using h

theorem twinProductBracket_11600 :
    TwinProductBracket 1000000000000 11600 (660167343071,660167344463) := by
  have hc : twinRoundedRun 11500 100 (660167387575,660167388958)=(660167343071,660167344463) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 11500 100 (660167387575,660167388958) (twinProductBracket_11500)
  simpa only [hc] using h

end TwinJacobsthal
