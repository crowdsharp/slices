import TwinJacobsthal.TwinProductCertificate78

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_31300 :
    TwinProductBracket 1000000000000 31300 (660163681887,660163685256) := by
  have hc : twinRoundedRun 31200 100 (660163689330,660163692688)=(660163681887,660163685256) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 31200 100 (660163689330,660163692688) (twinProductBracket_31200)
  simpa only [hc] using h

theorem twinProductBracket_31400 :
    TwinProductBracket 1000000000000 31400 (660163673823,660163677204) := by
  have hc : twinRoundedRun 31300 100 (660163681887,660163685256)=(660163673823,660163677204) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 31300 100 (660163681887,660163685256) (twinProductBracket_31300)
  simpa only [hc] using h

theorem twinProductBracket_31500 :
    TwinProductBracket 1000000000000 31500 (660163671156,660163674541) := by
  have hc : twinRoundedRun 31400 100 (660163673823,660163677204)=(660163671156,660163674541) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 31400 100 (660163673823,660163677204) (twinProductBracket_31400)
  simpa only [hc] using h

theorem twinProductBracket_31600 :
    TwinProductBracket 1000000000000 31600 (660163664516,660163667911) := by
  have hc : twinRoundedRun 31500 100 (660163671156,660163674541)=(660163664516,660163667911) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 31500 100 (660163671156,660163674541) (twinProductBracket_31500)
  simpa only [hc] using h

end TwinJacobsthal
