import TwinJacobsthal.TwinProductCertificate29

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_11700 :
    TwinProductBracket 1000000000000 11700 (660167304207,660167305607) := by
  have hc : twinRoundedRun 11600 100 (660167343071,660167344463)=(660167304207,660167305607) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 11600 100 (660167343071,660167344463) (twinProductBracket_11600)
  simpa only [hc] using h

theorem twinProductBracket_11800 :
    TwinProductBracket 1000000000000 11800 (660167261152,660167262561) := by
  have hc : twinRoundedRun 11700 100 (660167304207,660167305607)=(660167261152,660167262561) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 11700 100 (660167304207,660167305607) (twinProductBracket_11700)
  simpa only [hc] using h

theorem twinProductBracket_11900 :
    TwinProductBracket 1000000000000 11900 (660167204629,660167206050) := by
  have hc : twinRoundedRun 11800 100 (660167261152,660167262561)=(660167204629,660167206050) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 11800 100 (660167261152,660167262561) (twinProductBracket_11800)
  simpa only [hc] using h

theorem twinProductBracket_12000 :
    TwinProductBracket 1000000000000 12000 (660167144471,660167145905) := by
  have hc : twinRoundedRun 11900 100 (660167204629,660167206050)=(660167144471,660167145905) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 11900 100 (660167204629,660167206050) (twinProductBracket_11900)
  simpa only [hc] using h

end TwinJacobsthal
