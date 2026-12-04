import TwinJacobsthal.QCoefficientCertificate44

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_17700 :
    QLeadingProductBracket 1000000000000 17700 (1357623028560,1357623030590) := by
  have hc : qLeadingRoundedRun 17600 100 (1357622923979,1357622926001)=(1357623028560,1357623030590) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 17600 100 (1357622923979,1357622926001) (qLeadingProductBracket_17600)
  simpa only [hc] using h

theorem qLeadingProductBracket_17800 :
    QLeadingProductBracket 1000000000000 17800 (1357623157825,1357623159865) := by
  have hc : qLeadingRoundedRun 17700 100 (1357623028560,1357623030590)=(1357623157825,1357623159865) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 17700 100 (1357623028560,1357623030590) (qLeadingProductBracket_17700)
  simpa only [hc] using h

theorem qLeadingProductBracket_17900 :
    QLeadingProductBracket 1000000000000 17900 (1357623260092,1357623262140) := by
  have hc : qLeadingRoundedRun 17800 100 (1357623157825,1357623159865)=(1357623260092,1357623262140) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 17800 100 (1357623157825,1357623159865) (qLeadingProductBracket_17800)
  simpa only [hc] using h

theorem qLeadingProductBracket_18000 :
    QLeadingProductBracket 1000000000000 18000 (1357623437126,1357623439188) := by
  have hc : qLeadingRoundedRun 17900 100 (1357623260092,1357623262140)=(1357623437126,1357623439188) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 17900 100 (1357623260092,1357623262140) (qLeadingProductBracket_17900)
  simpa only [hc] using h

end TwinJacobsthal
