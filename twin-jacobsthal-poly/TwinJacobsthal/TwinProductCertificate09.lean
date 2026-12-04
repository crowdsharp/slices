import TwinJacobsthal.TwinProductCertificate08

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_03300 :
    TwinProductBracket 1000000000000 3300 (660184083106,660184083565) := by
  have hc : twinRoundedRun 3200 100 (660184774348,660184774796)=(660184083106,660184083565) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 3200 100 (660184774348,660184774796) (twinProductBracket_03200)
  simpa only [hc] using h

theorem twinProductBracket_03400 :
    TwinProductBracket 1000000000000 3400 (660183196703,660183197177) := by
  have hc : twinRoundedRun 3300 100 (660184083106,660184083565)=(660183196703,660183197177) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 3300 100 (660184083106,660184083565) (twinProductBracket_03300)
  simpa only [hc] using h

theorem twinProductBracket_03500 :
    TwinProductBracket 1000000000000 3500 (660182587997,660182588482) := by
  have hc : twinRoundedRun 3400 100 (660183196703,660183197177)=(660182587997,660182588482) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 3400 100 (660183196703,660183197177) (twinProductBracket_03400)
  simpa only [hc] using h

theorem twinProductBracket_03600 :
    TwinProductBracket 1000000000000 3600 (660181853725,660181854224) := by
  have hc : twinRoundedRun 3500 100 (660182587997,660182588482)=(660181853725,660181854224) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 3500 100 (660182587997,660182588482) (twinProductBracket_03500)
  simpa only [hc] using h

end TwinJacobsthal
