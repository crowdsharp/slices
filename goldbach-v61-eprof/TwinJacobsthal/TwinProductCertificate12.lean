import TwinJacobsthal.TwinProductCertificate11

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_04500 :
    TwinProductBracket 1000000000000 4500 (660177468104,660177468710) := by
  have hc : twinRoundedRun 4400 100 (660177834748,660177835343)=(660177468104,660177468710) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 4400 100 (660177834748,660177835343) (twinProductBracket_04400)
  simpa only [hc] using h

theorem twinProductBracket_04600 :
    TwinProductBracket 1000000000000 4600 (660177084848,660177085466) := by
  have hc : twinRoundedRun 4500 100 (660177468104,660177468710)=(660177084848,660177085466) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 4500 100 (660177468104,660177468710) (twinProductBracket_04500)
  simpa only [hc] using h

theorem twinProductBracket_04700 :
    TwinProductBracket 1000000000000 4700 (660176718351,660176718981) := by
  have hc : twinRoundedRun 4600 100 (660177084848,660177085466)=(660176718351,660176718981) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 4600 100 (660177084848,660177085466) (twinProductBracket_04600)
  simpa only [hc] using h

theorem twinProductBracket_04800 :
    TwinProductBracket 1000000000000 4800 (660176367892,660176368534) := by
  have hc : twinRoundedRun 4700 100 (660176718351,660176718981)=(660176367892,660176368534) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 4700 100 (660176718351,660176718981) (twinProductBracket_04700)
  simpa only [hc] using h

end TwinJacobsthal
