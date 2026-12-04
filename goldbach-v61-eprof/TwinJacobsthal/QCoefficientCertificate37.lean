import TwinJacobsthal.QCoefficientCertificate36

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_14500 :
    QLeadingProductBracket 1000000000000 14500 (1357617703044,1357617704740) := by
  have hc : qLeadingRoundedRun 14400 100 (1357617468573,1357617470257)=(1357617703044,1357617704740) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 14400 100 (1357617468573,1357617470257) (qLeadingProductBracket_14400)
  simpa only [hc] using h

theorem qLeadingProductBracket_14600 :
    QLeadingProductBracket 1000000000000 14600 (1357617933913,1357617935621) := by
  have hc : qLeadingRoundedRun 14500 100 (1357617703044,1357617704740)=(1357617933913,1357617935621) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 14500 100 (1357617703044,1357617704740) (qLeadingProductBracket_14500)
  simpa only [hc] using h

theorem qLeadingProductBracket_14700 :
    QLeadingProductBracket 1000000000000 14700 (1357618123661,1357618125379) := by
  have hc : qLeadingRoundedRun 14600 100 (1357617933913,1357617935621)=(1357618123661,1357618125379) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 14600 100 (1357617933913,1357617935621) (qLeadingProductBracket_14600)
  simpa only [hc] using h

theorem qLeadingProductBracket_14800 :
    QLeadingProductBracket 1000000000000 14800 (1357618385708,1357618387440) := by
  have hc : qLeadingRoundedRun 14700 100 (1357618123661,1357618125379)=(1357618385708,1357618387440) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 14700 100 (1357618123661,1357618125379) (qLeadingProductBracket_14700)
  simpa only [hc] using h

end TwinJacobsthal
