import TwinJacobsthal.QCoefficientCertificate92

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_36900 :
    QLeadingProductBracket 1000000000000 36900 (1357634840569,1357634844479) := by
  have hc : qLeadingRoundedRun 36800 100 (1357634813585,1357634817486)=(1357634840569,1357634844479) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 36800 100 (1357634813585,1357634817486) (qLeadingProductBracket_36800)
  simpa only [hc] using h

theorem qLeadingProductBracket_37000 :
    QLeadingProductBracket 1000000000000 37000 (1357634873395,1357634877316) := by
  have hc : qLeadingRoundedRun 36900 100 (1357634840569,1357634844479)=(1357634873395,1357634877316) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 36900 100 (1357634840569,1357634844479) (qLeadingProductBracket_36900)
  simpa only [hc] using h

theorem qLeadingProductBracket_37100 :
    QLeadingProductBracket 1000000000000 37100 (1357634903071,1357634907002) := by
  have hc : qLeadingRoundedRun 37000 100 (1357634873395,1357634877316)=(1357634903071,1357634907002) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 37000 100 (1357634873395,1357634877316) (qLeadingProductBracket_37000)
  simpa only [hc] using h

theorem qLeadingProductBracket_37200 :
    QLeadingProductBracket 1000000000000 37200 (1357634926663,1357634930602) := by
  have hc : qLeadingRoundedRun 37100 100 (1357634903071,1357634907002)=(1357634926663,1357634930602) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 37100 100 (1357634903071,1357634907002) (qLeadingProductBracket_37100)
  simpa only [hc] using h

end TwinJacobsthal
