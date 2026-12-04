import TwinJacobsthal.QCoefficientCertificate70

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_28100 :
    QLeadingProductBracket 1000000000000 28100 (1357631519547,1357631522611) := by
  have hc : qLeadingRoundedRun 28000 100 (1357631462633,1357631465686)=(1357631519547,1357631522611) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 28000 100 (1357631462633,1357631465686) (qLeadingProductBracket_28000)
  simpa only [hc] using h

theorem qLeadingProductBracket_28200 :
    QLeadingProductBracket 1000000000000 28200 (1357631555533,1357631558604) := by
  have hc : qLeadingRoundedRun 28100 100 (1357631519547,1357631522611)=(1357631555533,1357631558604) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 28100 100 (1357631519547,1357631522611) (qLeadingProductBracket_28100)
  simpa only [hc] using h

theorem qLeadingProductBracket_28300 :
    QLeadingProductBracket 1000000000000 28300 (1357631601448,1357631604528) := by
  have hc : qLeadingRoundedRun 28200 100 (1357631555533,1357631558604)=(1357631601448,1357631604528) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 28200 100 (1357631555533,1357631558604) (qLeadingProductBracket_28200)
  simpa only [hc] using h

theorem qLeadingProductBracket_28400 :
    QLeadingProductBracket 1000000000000 28400 (1357631636932,1357631640019) := by
  have hc : qLeadingRoundedRun 28300 100 (1357631601448,1357631604528)=(1357631636932,1357631640019) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 28300 100 (1357631601448,1357631604528) (qLeadingProductBracket_28300)
  simpa only [hc] using h

end TwinJacobsthal
