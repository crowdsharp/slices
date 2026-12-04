import TwinJacobsthal.TwinProductCertificate47

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_18900 :
    TwinProductBracket 1000000000000 18900 (660165055444,660165057590) := by
  have hc : twinRoundedRun 18800 100 (660165064734,660165066875)=(660165055444,660165057590) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 18800 100 (660165064734,660165066875) (twinProductBracket_18800)
  simpa only [hc] using h

theorem twinProductBracket_19000 :
    TwinProductBracket 1000000000000 19000 (660165040716,660165042870) := by
  have hc : twinRoundedRun 18900 100 (660165055444,660165057590)=(660165040716,660165042870) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 18900 100 (660165055444,660165057590) (twinProductBracket_18900)
  simpa only [hc] using h

theorem twinProductBracket_19100 :
    TwinProductBracket 1000000000000 19100 (660165020695,660165022860) := by
  have hc : twinRoundedRun 19000 100 (660165040716,660165042870)=(660165020695,660165022860) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 19000 100 (660165040716,660165042870) (twinProductBracket_19000)
  simpa only [hc] using h

theorem twinProductBracket_19200 :
    TwinProductBracket 1000000000000 19200 (660165008095,660165010267) := by
  have hc : twinRoundedRun 19100 100 (660165020695,660165022860)=(660165008095,660165010267) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 19100 100 (660165020695,660165022860) (twinProductBracket_19100)
  simpa only [hc] using h

end TwinJacobsthal
