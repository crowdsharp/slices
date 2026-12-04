import TwinJacobsthal.QCoefficientCertificate88

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_35300 :
    QLeadingProductBracket 1000000000000 35300 (1357634365986,1357634369744) := by
  have hc : qLeadingRoundedRun 35200 100 (1357634336493,1357634340242)=(1357634365986,1357634369744) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 35200 100 (1357634336493,1357634340242) (qLeadingProductBracket_35200)
  simpa only [hc] using h

theorem qLeadingProductBracket_35400 :
    QLeadingProductBracket 1000000000000 35400 (1357634395323,1357634399090) := by
  have hc : qLeadingRoundedRun 35300 100 (1357634365986,1357634369744)=(1357634395323,1357634399090) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 35300 100 (1357634365986,1357634369744) (qLeadingProductBracket_35300)
  simpa only [hc] using h

theorem qLeadingProductBracket_35500 :
    QLeadingProductBracket 1000000000000 35500 (1357634424507,1357634428283) := by
  have hc : qLeadingRoundedRun 35400 100 (1357634395323,1357634399090)=(1357634424507,1357634428283) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 35400 100 (1357634395323,1357634399090) (qLeadingProductBracket_35400)
  simpa only [hc] using h

theorem qLeadingProductBracket_35600 :
    QLeadingProductBracket 1000000000000 35600 (1357634466402,1357634470191) := by
  have hc : qLeadingRoundedRun 35500 100 (1357634424507,1357634428283)=(1357634466402,1357634470191) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 35500 100 (1357634424507,1357634428283) (qLeadingProductBracket_35500)
  simpa only [hc] using h

end TwinJacobsthal
