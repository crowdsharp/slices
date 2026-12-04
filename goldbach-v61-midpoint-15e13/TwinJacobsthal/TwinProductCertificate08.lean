import TwinJacobsthal.TwinProductCertificate07

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_02900 :
    TwinProductBracket 1000000000000 2900 (660187130206,660187130621) := by
  have hc : twinRoundedRun 2800 100 (660188108393,660188108796)=(660187130206,660187130621) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 2800 100 (660188108393,660188108796) (twinProductBracket_02800)
  simpa only [hc] using h

theorem twinProductBracket_03000 :
    TwinProductBracket 1000000000000 3000 (660186292703,660186293129) := by
  have hc : twinRoundedRun 2900 100 (660187130206,660187130621)=(660186292703,660186293129) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 2900 100 (660187130206,660187130621) (twinProductBracket_02900)
  simpa only [hc] using h

theorem twinProductBracket_03100 :
    TwinProductBracket 1000000000000 3100 (660185438428,660185438866) := by
  have hc : twinRoundedRun 3000 100 (660186292703,660186293129)=(660185438428,660185438866) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 3000 100 (660186292703,660186293129) (twinProductBracket_03000)
  simpa only [hc] using h

theorem twinProductBracket_03200 :
    TwinProductBracket 1000000000000 3200 (660184774348,660184774796) := by
  have hc : twinRoundedRun 3100 100 (660185438428,660185438866)=(660184774348,660184774796) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 3100 100 (660185438428,660185438866) (twinProductBracket_03100)
  simpa only [hc] using h

end TwinJacobsthal
