import TwinJacobsthal.TwinProductCertificate69

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_27700 :
    TwinProductBracket 1000000000000 27700 (660163950525,660163953542) := by
  have hc : twinRoundedRun 27600 100 (660163958299,660163961307)=(660163950525,660163953542) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 27600 100 (660163958299,660163961307) (twinProductBracket_27600)
  simpa only [hc] using h

theorem twinProductBracket_27800 :
    TwinProductBracket 1000000000000 27800 (660163938522,660163941553) := by
  have hc : twinRoundedRun 27700 100 (660163950525,660163953542)=(660163938522,660163941553) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 27700 100 (660163950525,660163953542) (twinProductBracket_27700)
  simpa only [hc] using h

theorem twinProductBracket_27900 :
    TwinProductBracket 1000000000000 27900 (660163930850,660163933890) := by
  have hc : twinRoundedRun 27800 100 (660163938522,660163941553)=(660163930850,660163933890) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 27800 100 (660163938522,660163941553) (twinProductBracket_27800)
  simpa only [hc] using h

theorem twinProductBracket_28000 :
    TwinProductBracket 1000000000000 28000 (660163921546,660163924597) := by
  have hc : twinRoundedRun 27900 100 (660163930850,660163933890)=(660163921546,660163924597) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 27900 100 (660163930850,660163933890) (twinProductBracket_27900)
  simpa only [hc] using h

end TwinJacobsthal
