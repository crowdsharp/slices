import TwinJacobsthal.TwinProductCertificate40

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_16100 :
    TwinProductBracket 1000000000000 16100 (660165654490,660165656360) := by
  have hc : twinRoundedRun 16000 100 (660165685218,660165687076)=(660165654490,660165656360) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 16000 100 (660165685218,660165687076) (twinProductBracket_16000)
  simpa only [hc] using h

theorem twinProductBracket_16200 :
    TwinProductBracket 1000000000000 16200 (660165631710,660165633589) := by
  have hc : twinRoundedRun 16100 100 (660165654490,660165656360)=(660165631710,660165633589) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 16100 100 (660165654490,660165656360) (twinProductBracket_16100)
  simpa only [hc] using h

theorem twinProductBracket_16300 :
    TwinProductBracket 1000000000000 16300 (660165611685,660165613572) := by
  have hc : twinRoundedRun 16200 100 (660165631710,660165633589)=(660165611685,660165613572) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 16200 100 (660165631710,660165633589) (twinProductBracket_16200)
  simpa only [hc] using h

theorem twinProductBracket_16400 :
    TwinProductBracket 1000000000000 16400 (660165589441,660165591337) := by
  have hc : twinRoundedRun 16300 100 (660165611685,660165613572)=(660165589441,660165591337) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 16300 100 (660165611685,660165613572) (twinProductBracket_16300)
  simpa only [hc] using h

end TwinJacobsthal
