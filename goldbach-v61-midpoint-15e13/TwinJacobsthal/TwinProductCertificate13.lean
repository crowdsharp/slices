import TwinJacobsthal.TwinProductCertificate12

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_04900 :
    TwinProductBracket 1000000000000 4900 (660176142777,660176143427) := by
  have hc : twinRoundedRun 4800 100 (660176367892,660176368534)=(660176142777,660176143427) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 4800 100 (660176367892,660176368534) (twinProductBracket_04800)
  simpa only [hc] using h

theorem twinProductBracket_05000 :
    TwinProductBracket 1000000000000 5000 (660175738644,660175739309) := by
  have hc : twinRoundedRun 4900 100 (660176142777,660176143427)=(660175738644,660175739309) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 4900 100 (660176142777,660176143427) (twinProductBracket_04900)
  simpa only [hc] using h

theorem twinProductBracket_05100 :
    TwinProductBracket 1000000000000 5100 (660175427426,660175428103) := by
  have hc : twinRoundedRun 5000 100 (660175738644,660175739309)=(660175427426,660175428103) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 5000 100 (660175738644,660175739309) (twinProductBracket_05000)
  simpa only [hc] using h

theorem twinProductBracket_05200 :
    TwinProductBracket 1000000000000 5200 (660175153412,660175154100) := by
  have hc : twinRoundedRun 5100 100 (660175427426,660175428103)=(660175153412,660175154100) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 5100 100 (660175427426,660175428103) (twinProductBracket_05100)
  simpa only [hc] using h

end TwinJacobsthal
