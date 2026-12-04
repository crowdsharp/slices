import TwinJacobsthal.QCoefficientCertificate21

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_08500 :
    QLeadingProductBracket 1000000000000 8500 (1357596307320,1357596308377) := by
  have hc : qLeadingRoundedRun 8400 100 (1357595849883,1357595850932)=(1357596307320,1357596308377) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 8400 100 (1357595849883,1357595850932) (qLeadingProductBracket_08400)
  simpa only [hc] using h

theorem qLeadingProductBracket_08600 :
    QLeadingProductBracket 1000000000000 8600 (1357596976032,1357596977101) := by
  have hc : qLeadingRoundedRun 8500 100 (1357596307320,1357596308377)=(1357596976032,1357596977101) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 8500 100 (1357596307320,1357596308377) (qLeadingProductBracket_08500)
  simpa only [hc] using h

theorem qLeadingProductBracket_08700 :
    QLeadingProductBracket 1000000000000 8700 (1357597682509,1357597683591) := by
  have hc : qLeadingRoundedRun 8600 100 (1357596976032,1357596977101)=(1357597682509,1357597683591) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 8600 100 (1357596976032,1357596977101) (qLeadingProductBracket_08600)
  simpa only [hc] using h

theorem qLeadingProductBracket_08800 :
    QLeadingProductBracket 1000000000000 8800 (1357598268676,1357598269769) := by
  have hc : qLeadingRoundedRun 8700 100 (1357597682509,1357597683591)=(1357598268676,1357598269769) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 8700 100 (1357597682509,1357597683591) (qLeadingProductBracket_08700)
  simpa only [hc] using h

end TwinJacobsthal
