import TwinJacobsthal.TwinProductCertificate84

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_33700 :
    TwinProductBracket 1000000000000 33700 (660163535007,660163538611) := by
  have hc : twinRoundedRun 33600 100 (660163540850,660163544444)=(660163535007,660163538611) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 33600 100 (660163540850,660163544444) (twinProductBracket_33600)
  simpa only [hc] using h

theorem twinProductBracket_33800 :
    TwinProductBracket 1000000000000 33800 (660163528048,660163531664) := by
  have hc : twinRoundedRun 33700 100 (660163535007,660163538611)=(660163528048,660163531664) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 33700 100 (660163535007,660163538611) (twinProductBracket_33700)
  simpa only [hc] using h

theorem twinProductBracket_33900 :
    TwinProductBracket 1000000000000 33900 (660163522283,660163525909) := by
  have hc : twinRoundedRun 33800 100 (660163528048,660163531664)=(660163522283,660163525909) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 33800 100 (660163528048,660163531664) (twinProductBracket_33800)
  simpa only [hc] using h

theorem twinProductBracket_34000 :
    TwinProductBracket 1000000000000 34000 (660163517694,660163521328) := by
  have hc : twinRoundedRun 33900 100 (660163522283,660163525909)=(660163517694,660163521328) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 33900 100 (660163522283,660163525909) (twinProductBracket_33900)
  simpa only [hc] using h

end TwinJacobsthal
