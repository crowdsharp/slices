import TwinJacobsthal.TwinProductCertificate31

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_12500 :
    TwinProductBracket 1000000000000 12500 (660166907076,660166908564) := by
  have hc : twinRoundedRun 12400 100 (660166962460,660166963935)=(660166907076,660166908564) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 12400 100 (660166962460,660166963935) (twinProductBracket_12400)
  simpa only [hc] using h

theorem twinProductBracket_12600 :
    TwinProductBracket 1000000000000 12600 (660166856732,660166858232) := by
  have hc : twinRoundedRun 12500 100 (660166907076,660166908564)=(660166856732,660166858232) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 12500 100 (660166907076,660166908564) (twinProductBracket_12500)
  simpa only [hc] using h

theorem twinProductBracket_12700 :
    TwinProductBracket 1000000000000 12700 (660166807171,660166808683) := by
  have hc : twinRoundedRun 12600 100 (660166856732,660166858232)=(660166807171,660166808683) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 12600 100 (660166856732,660166858232) (twinProductBracket_12600)
  simpa only [hc] using h

theorem twinProductBracket_12800 :
    TwinProductBracket 1000000000000 12800 (660166766555,660166768077) := by
  have hc : twinRoundedRun 12700 100 (660166807171,660166808683)=(660166766555,660166768077) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 12700 100 (660166807171,660166808683) (twinProductBracket_12700)
  simpa only [hc] using h

end TwinJacobsthal
