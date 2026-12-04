import TwinJacobsthal.QCoefficientCertificate16

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_06500 :
    QLeadingProductBracket 1000000000000 6500 (1357580244738,1357580245578) := by
  have hc : qLeadingRoundedRun 6400 100 (1357579463336,1357579464168)=(1357580244738,1357580245578) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 6400 100 (1357579463336,1357579464168) (qLeadingProductBracket_06400)
  simpa only [hc] using h

theorem qLeadingProductBracket_06600 :
    QLeadingProductBracket 1000000000000 6600 (1357581285894,1357581286745) := by
  have hc : qLeadingRoundedRun 6500 100 (1357580244738,1357580245578)=(1357581285894,1357581286745) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 6500 100 (1357580244738,1357580245578) (qLeadingProductBracket_06500)
  simpa only [hc] using h

theorem qLeadingProductBracket_06700 :
    QLeadingProductBracket 1000000000000 6700 (1357582205112,1357582205973) := by
  have hc : qLeadingRoundedRun 6600 100 (1357581285894,1357581286745)=(1357582205112,1357582205973) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 6600 100 (1357581285894,1357581286745) (qLeadingProductBracket_06600)
  simpa only [hc] using h

theorem qLeadingProductBracket_06800 :
    QLeadingProductBracket 1000000000000 6800 (1357583278744,1357583279617) := by
  have hc : qLeadingRoundedRun 6700 100 (1357582205112,1357582205973)=(1357583278744,1357583279617) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 6700 100 (1357582205112,1357582205973) (qLeadingProductBracket_06700)
  simpa only [hc] using h

end TwinJacobsthal
