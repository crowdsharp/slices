import TwinJacobsthal.TwinProductCertificate82

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_32900 :
    TwinProductBracket 1000000000000 32900 (660163584484,660163588005) := by
  have hc : twinRoundedRun 32800 100 (660163589387,660163592900)=(660163584484,660163588005) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 32800 100 (660163589387,660163592900) (twinProductBracket_32800)
  simpa only [hc] using h

theorem twinProductBracket_33000 :
    TwinProductBracket 1000000000000 33000 (660163576575,660163580109) := by
  have hc : twinRoundedRun 32900 100 (660163584484,660163588005)=(660163576575,660163580109) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 32900 100 (660163584484,660163588005) (twinProductBracket_32900)
  simpa only [hc] using h

theorem twinProductBracket_33100 :
    TwinProductBracket 1000000000000 33100 (660163570527,660163574071) := by
  have hc : twinRoundedRun 33000 100 (660163576575,660163580109)=(660163570527,660163574071) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 33000 100 (660163576575,660163580109) (twinProductBracket_33000)
  simpa only [hc] using h

theorem twinProductBracket_33200 :
    TwinProductBracket 1000000000000 33200 (660163564516,660163568070) := by
  have hc : twinRoundedRun 33100 100 (660163570527,660163574071)=(660163564516,660163568070) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 33100 100 (660163570527,660163574071) (twinProductBracket_33100)
  simpa only [hc] using h

end TwinJacobsthal
