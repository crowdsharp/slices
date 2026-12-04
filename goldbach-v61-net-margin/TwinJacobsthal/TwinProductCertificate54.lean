import TwinJacobsthal.TwinProductCertificate53

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_21300 :
    TwinProductBracket 1000000000000 21300 (660164659940,660164662327) := by
  have hc : twinRoundedRun 21200 100 (660164670181,660164672561)=(660164659940,660164662327) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 21200 100 (660164670181,660164672561) (twinProductBracket_21200)
  simpa only [hc] using h

theorem twinProductBracket_21400 :
    TwinProductBracket 1000000000000 21400 (660164644008,660164646406) := by
  have hc : twinRoundedRun 21300 100 (660164659940,660164662327)=(660164644008,660164646406) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 21300 100 (660164659940,660164662327) (twinProductBracket_21300)
  simpa only [hc] using h

theorem twinProductBracket_21500 :
    TwinProductBracket 1000000000000 21500 (660164629663,660164632071) := by
  have hc : twinRoundedRun 21400 100 (660164644008,660164646406)=(660164629663,660164632071) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 21400 100 (660164644008,660164646406) (twinProductBracket_21400)
  simpa only [hc] using h

theorem twinProductBracket_21600 :
    TwinProductBracket 1000000000000 21600 (660164611180,660164613601) := by
  have hc : twinRoundedRun 21500 100 (660164629663,660164632071)=(660164611180,660164613601) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 21500 100 (660164629663,660164632071) (twinProductBracket_21500)
  simpa only [hc] using h

end TwinJacobsthal
