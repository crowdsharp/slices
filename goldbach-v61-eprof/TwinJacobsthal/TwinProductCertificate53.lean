import TwinJacobsthal.TwinProductCertificate52

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_20900 :
    TwinProductBracket 1000000000000 20900 (660164719330,660164721677) := by
  have hc : twinRoundedRun 20800 100 (660164732987,660164735325)=(660164719330,660164721677) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 20800 100 (660164732987,660164735325) (twinProductBracket_20800)
  simpa only [hc] using h

theorem twinProductBracket_21000 :
    TwinProductBracket 1000000000000 21000 (660164705784,660164708140) := by
  have hc : twinRoundedRun 20900 100 (660164719330,660164721677)=(660164705784,660164708140) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 20900 100 (660164719330,660164721677) (twinProductBracket_20900)
  simpa only [hc] using h

theorem twinProductBracket_21100 :
    TwinProductBracket 1000000000000 21100 (660164689367,660164691734) := by
  have hc : twinRoundedRun 21000 100 (660164705784,660164708140)=(660164689367,660164691734) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 21000 100 (660164705784,660164708140) (twinProductBracket_21000)
  simpa only [hc] using h

theorem twinProductBracket_21200 :
    TwinProductBracket 1000000000000 21200 (660164670181,660164672561) := by
  have hc : twinRoundedRun 21100 100 (660164689367,660164691734)=(660164670181,660164672561) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 21100 100 (660164689367,660164691734) (twinProductBracket_21100)
  simpa only [hc] using h

end TwinJacobsthal
