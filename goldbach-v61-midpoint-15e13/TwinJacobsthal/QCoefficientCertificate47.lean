import TwinJacobsthal.QCoefficientCertificate46

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_18500 :
    QLeadingProductBracket 1000000000000 18500 (1357624097409,1357624099525) := by
  have hc : qLeadingRoundedRun 18400 100 (1357623965727,1357623967832)=(1357624097409,1357624099525) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 18400 100 (1357623965727,1357623967832) (qLeadingProductBracket_18400)
  simpa only [hc] using h

theorem qLeadingProductBracket_18600 :
    QLeadingProductBracket 1000000000000 18600 (1357624215821,1357624217947) := by
  have hc : qLeadingRoundedRun 18500 100 (1357624097409,1357624099525)=(1357624215821,1357624217947) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 18500 100 (1357624097409,1357624099525) (qLeadingProductBracket_18500)
  simpa only [hc] using h

theorem qLeadingProductBracket_18700 :
    QLeadingProductBracket 1000000000000 18700 (1357624286008,1357624288140) := by
  have hc : qLeadingRoundedRun 18600 100 (1357624215821,1357624217947)=(1357624286008,1357624288140) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 18600 100 (1357624215821,1357624217947) (qLeadingProductBracket_18600)
  simpa only [hc] using h

theorem qLeadingProductBracket_18800 :
    QLeadingProductBracket 1000000000000 18800 (1357624413427,1357624415570) := by
  have hc : qLeadingRoundedRun 18700 100 (1357624286008,1357624288140)=(1357624413427,1357624415570) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 18700 100 (1357624286008,1357624288140) (qLeadingProductBracket_18700)
  simpa only [hc] using h

end TwinJacobsthal
