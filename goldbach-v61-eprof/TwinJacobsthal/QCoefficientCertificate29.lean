import TwinJacobsthal.QCoefficientCertificate28

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_11300 :
    QLeadingProductBracket 1000000000000 11300 (1357609429672,1357609431036) := by
  have hc : qLeadingRoundedRun 11200 100 (1357609108432,1357609109786)=(1357609429672,1357609431036) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 11200 100 (1357609108432,1357609109786) (qLeadingProductBracket_11200)
  simpa only [hc] using h

theorem qLeadingProductBracket_11400 :
    QLeadingProductBracket 1000000000000 11400 (1357609745707,1357609747081) := by
  have hc : qLeadingRoundedRun 11300 100 (1357609429672,1357609431036)=(1357609745707,1357609747081) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 11300 100 (1357609429672,1357609431036) (qLeadingProductBracket_11300)
  simpa only [hc] using h

theorem qLeadingProductBracket_11500 :
    QLeadingProductBracket 1000000000000 11500 (1357610086863,1357610088248) := by
  have hc : qLeadingRoundedRun 11400 100 (1357609745707,1357609747081)=(1357610086863,1357610088248) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 11400 100 (1357609745707,1357609747081) (qLeadingProductBracket_11400)
  simpa only [hc] using h

theorem qLeadingProductBracket_11600 :
    QLeadingProductBracket 1000000000000 11600 (1357610361365,1357610362759) := by
  have hc : qLeadingRoundedRun 11500 100 (1357610086863,1357610088248)=(1357610361365,1357610362759) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 11500 100 (1357610086863,1357610088248) (qLeadingProductBracket_11500)
  simpa only [hc] using h

end TwinJacobsthal
