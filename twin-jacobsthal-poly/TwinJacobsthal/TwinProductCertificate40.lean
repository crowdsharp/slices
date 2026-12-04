import TwinJacobsthal.TwinProductCertificate39

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_15700 :
    TwinProductBracket 1000000000000 15700 (660165766785,660165768612) := by
  have hc : twinRoundedRun 15600 100 (660165801854,660165803668)=(660165766785,660165768612) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 15600 100 (660165801854,660165803668) (twinProductBracket_15600)
  simpa only [hc] using h

theorem twinProductBracket_15800 :
    TwinProductBracket 1000000000000 15800 (660165734871,660165736710) := by
  have hc : twinRoundedRun 15700 100 (660165766785,660165768612)=(660165734871,660165736710) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 15700 100 (660165766785,660165768612) (twinProductBracket_15700)
  simpa only [hc] using h

theorem twinProductBracket_15900 :
    TwinProductBracket 1000000000000 15900 (660165711211,660165713059) := by
  have hc : twinRoundedRun 15800 100 (660165734871,660165736710)=(660165711211,660165713059) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 15800 100 (660165734871,660165736710) (twinProductBracket_15800)
  simpa only [hc] using h

theorem twinProductBracket_16000 :
    TwinProductBracket 1000000000000 16000 (660165685218,660165687076) := by
  have hc : twinRoundedRun 15900 100 (660165711211,660165713059)=(660165685218,660165687076) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 15900 100 (660165711211,660165713059) (twinProductBracket_15900)
  simpa only [hc] using h

end TwinJacobsthal
