import TwinJacobsthal.QCoefficientCertificate01

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_00500 :
    QLeadingProductBracket 1000000000000 500 (1356531301949,1356531302042) := by
  have hc : qLeadingRoundedRun 400 100 (1356184996450,1356184996526)=(1356531301949,1356531302042) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 400 100 (1356184996450,1356184996526) (qLeadingProductBracket_00400)
  simpa only [hc] using h

theorem qLeadingProductBracket_00600 :
    QLeadingProductBracket 1000000000000 600 (1356718668529,1356718668636) := by
  have hc : qLeadingRoundedRun 500 100 (1356531301949,1356531302042)=(1356718668529,1356718668636) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 500 100 (1356531301949,1356531302042) (qLeadingProductBracket_00500)
  simpa only [hc] using h

theorem qLeadingProductBracket_00700 :
    QLeadingProductBracket 1000000000000 700 (1356876347105,1356876347228) := by
  have hc : qLeadingRoundedRun 600 100 (1356718668529,1356718668636)=(1356876347105,1356876347228) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 600 100 (1356718668529,1356718668636) (qLeadingProductBracket_00600)
  simpa only [hc] using h

theorem qLeadingProductBracket_00800 :
    QLeadingProductBracket 1000000000000 800 (1356978830210,1356978830347) := by
  have hc : qLeadingRoundedRun 700 100 (1356876347105,1356876347228)=(1356978830210,1356978830347) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 700 100 (1356876347105,1356876347228) (qLeadingProductBracket_00700)
  simpa only [hc] using h

end TwinJacobsthal
