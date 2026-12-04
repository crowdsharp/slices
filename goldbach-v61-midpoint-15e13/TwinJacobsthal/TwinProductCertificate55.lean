import TwinJacobsthal.TwinProductCertificate54

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_21700 :
    TwinProductBracket 1000000000000 21700 (660164598487,660164600917) := by
  have hc : twinRoundedRun 21600 100 (660164611180,660164613601)=(660164598487,660164600917) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 21600 100 (660164611180,660164613601) (twinProductBracket_21600)
  simpa only [hc] using h

theorem twinProductBracket_21800 :
    TwinProductBracket 1000000000000 21800 (660164583130,660164585571) := by
  have hc : twinRoundedRun 21700 100 (660164598487,660164600917)=(660164583130,660164585571) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 21700 100 (660164598487,660164600917) (twinProductBracket_21700)
  simpa only [hc] using h

theorem twinProductBracket_21900 :
    TwinProductBracket 1000000000000 21900 (660164567911,660164570363) := by
  have hc : twinRoundedRun 21800 100 (660164583130,660164585571)=(660164567911,660164570363) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 21800 100 (660164583130,660164585571) (twinProductBracket_21800)
  simpa only [hc] using h

theorem twinProductBracket_22000 :
    TwinProductBracket 1000000000000 22000 (660164556951,660164559411) := by
  have hc : twinRoundedRun 21900 100 (660164567911,660164570363)=(660164556951,660164559411) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 21900 100 (660164567911,660164570363) (twinProductBracket_21900)
  simpa only [hc] using h

end TwinJacobsthal
