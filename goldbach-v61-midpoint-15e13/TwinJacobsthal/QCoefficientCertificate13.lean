import TwinJacobsthal.QCoefficientCertificate12

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_04900 :
    QLeadingProductBracket 1000000000000 4900 (1357556087245,1357556087897) := by
  have hc : qLeadingRoundedRun 4800 100 (1357554698911,1357554699555)=(1357556087245,1357556087897) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 4800 100 (1357554698911,1357554699555) (qLeadingProductBracket_04800)
  simpa only [hc] using h

theorem qLeadingProductBracket_05000 :
    QLeadingProductBracket 1000000000000 5000 (1357558579635,1357558580302) := by
  have hc : qLeadingRoundedRun 4900 100 (1357556087245,1357556087897)=(1357558579635,1357558580302) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 4900 100 (1357556087245,1357556087897) (qLeadingProductBracket_04900)
  simpa only [hc] using h

theorem qLeadingProductBracket_05100 :
    QLeadingProductBracket 1000000000000 5100 (1357560499018,1357560499697) := by
  have hc : qLeadingRoundedRun 5000 100 (1357558579635,1357558580302)=(1357560499018,1357560499697) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 5000 100 (1357558579635,1357558580302) (qLeadingProductBracket_05000)
  simpa only [hc] using h

theorem qLeadingProductBracket_05200 :
    QLeadingProductBracket 1000000000000 5200 (1357562188968,1357562189658) := by
  have hc : qLeadingRoundedRun 5100 100 (1357560499018,1357560499697)=(1357562188968,1357562189658) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 5100 100 (1357560499018,1357560499697) (qLeadingProductBracket_05100)
  simpa only [hc] using h

end TwinJacobsthal
