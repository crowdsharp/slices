import TwinJacobsthal.TwinProductCertificate09

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_03700 :
    TwinProductBracket 1000000000000 3700 (660181208738,660181209250) := by
  have hc : twinRoundedRun 3600 100 (660181853725,660181854224)=(660181208738,660181209250) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 3600 100 (660181853725,660181854224) (twinProductBracket_03600)
  simpa only [hc] using h

theorem twinProductBracket_03800 :
    TwinProductBracket 1000000000000 3800 (660180644811,660180645335) := by
  have hc : twinRoundedRun 3700 100 (660181208738,660181209250)=(660180644811,660180645335) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 3700 100 (660181208738,660181209250) (twinProductBracket_03700)
  simpa only [hc] using h

theorem twinProductBracket_03900 :
    TwinProductBracket 1000000000000 3900 (660180154346,660180154881) := by
  have hc : twinRoundedRun 3800 100 (660180644811,660180645335)=(660180154346,660180154881) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 3800 100 (660180644811,660180645335) (twinProductBracket_03800)
  simpa only [hc] using h

theorem twinProductBracket_04000 :
    TwinProductBracket 1000000000000 4000 (660179685015,660179685561) := by
  have hc : twinRoundedRun 3900 100 (660180154346,660180154881)=(660179685015,660179685561) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 3900 100 (660180154346,660180154881) (twinProductBracket_03900)
  simpa only [hc] using h

end TwinJacobsthal
