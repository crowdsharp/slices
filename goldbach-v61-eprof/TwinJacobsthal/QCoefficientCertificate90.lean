import TwinJacobsthal.QCoefficientCertificate89

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_35700 :
    QLeadingProductBracket 1000000000000 35700 (1357634479224,1357634483017) := by
  have hc : qLeadingRoundedRun 35600 100 (1357634466402,1357634470191)=(1357634479224,1357634483017) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 35600 100 (1357634466402,1357634470191) (qLeadingProductBracket_35600)
  simpa only [hc] using h

theorem qLeadingProductBracket_35800 :
    QLeadingProductBracket 1000000000000 35800 (1357634501523,1357634505323) := by
  have hc : qLeadingRoundedRun 35700 100 (1357634479224,1357634483017)=(1357634501523,1357634505323) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 35700 100 (1357634479224,1357634483017) (qLeadingProductBracket_35700)
  simpa only [hc] using h

theorem qLeadingProductBracket_35900 :
    QLeadingProductBracket 1000000000000 35900 (1357634539549,1357634543361) := by
  have hc : qLeadingRoundedRun 35800 100 (1357634501523,1357634505323)=(1357634539549,1357634543361) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 35800 100 (1357634501523,1357634505323) (qLeadingProductBracket_35800)
  simpa only [hc] using h

theorem qLeadingProductBracket_36000 :
    QLeadingProductBracket 1000000000000 36000 (1357634571041,1357634574863) := by
  have hc : qLeadingRoundedRun 35900 100 (1357634539549,1357634543361)=(1357634571041,1357634574863) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 35900 100 (1357634539549,1357634543361) (qLeadingProductBracket_35900)
  simpa only [hc] using h

end TwinJacobsthal
