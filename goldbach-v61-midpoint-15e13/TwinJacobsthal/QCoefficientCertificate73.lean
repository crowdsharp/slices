import TwinJacobsthal.QCoefficientCertificate72

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_28900 :
    QLeadingProductBracket 1000000000000 28900 (1357631915044,1357631918187) := by
  have hc : qLeadingRoundedRun 28800 100 (1357631870988,1357631874122)=(1357631915044,1357631918187) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 28800 100 (1357631870988,1357631874122) (qLeadingProductBracket_28800)
  simpa only [hc] using h

theorem qLeadingProductBracket_29000 :
    QLeadingProductBracket 1000000000000 29000 (1357631953960,1357631957111) := by
  have hc : qLeadingRoundedRun 28900 100 (1357631915044,1357631918187)=(1357631953960,1357631957111) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 28900 100 (1357631915044,1357631918187) (qLeadingProductBracket_28900)
  simpa only [hc] using h

theorem qLeadingProductBracket_29100 :
    QLeadingProductBracket 1000000000000 29100 (1357631997436,1357632000596) := by
  have hc : qLeadingRoundedRun 29000 100 (1357631953960,1357631957111)=(1357631997436,1357632000596) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 29000 100 (1357631953960,1357631957111) (qLeadingProductBracket_29000)
  simpa only [hc] using h

theorem qLeadingProductBracket_29200 :
    QLeadingProductBracket 1000000000000 29200 (1357632050163,1357632053334) := by
  have hc : qLeadingRoundedRun 29100 100 (1357631997436,1357632000596)=(1357632050163,1357632053334) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 29100 100 (1357631997436,1357632000596) (qLeadingProductBracket_29100)
  simpa only [hc] using h

end TwinJacobsthal
