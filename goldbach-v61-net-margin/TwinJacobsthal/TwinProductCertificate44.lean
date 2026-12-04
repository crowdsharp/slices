import TwinJacobsthal.TwinProductCertificate43

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_17300 :
    TwinProductBracket 1000000000000 17300 (660165382137,660165384122) := by
  have hc : twinRoundedRun 17200 100 (660165402116,660165404092)=(660165382137,660165384122) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 17200 100 (660165402116,660165404092) (twinProductBracket_17200)
  simpa only [hc] using h

theorem twinProductBracket_17400 :
    TwinProductBracket 1000000000000 17400 (660165355829,660165357826) := by
  have hc : twinRoundedRun 17300 100 (660165382137,660165384122)=(660165355829,660165357826) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 17300 100 (660165382137,660165384122) (twinProductBracket_17300)
  simpa only [hc] using h

theorem twinProductBracket_17500 :
    TwinProductBracket 1000000000000 17500 (660165327655,660165329665) := by
  have hc : twinRoundedRun 17400 100 (660165355829,660165357826)=(660165327655,660165329665) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 17400 100 (660165355829,660165357826) (twinProductBracket_17400)
  simpa only [hc] using h

theorem twinProductBracket_17600 :
    TwinProductBracket 1000000000000 17600 (660165306241,660165308261) := by
  have hc : twinRoundedRun 17500 100 (660165327655,660165329665)=(660165306241,660165308261) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 17500 100 (660165327655,660165329665) (twinProductBracket_17500)
  simpa only [hc] using h

end TwinJacobsthal
