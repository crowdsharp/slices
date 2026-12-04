import TwinJacobsthal.QCoefficientRounding

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_00100 :
    QLeadingProductBracket 1000000000000 100 (1350229928608,1350229928631) := by
  have hc : qLeadingRoundedRun 0 100 (1000000000000,1000000000000)=(1350229928608,1350229928631) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 0 100 (1000000000000,1000000000000) (qLeadingProductBracket_initial 1000000000000)
  simpa only [hc] using h

theorem qLeadingProductBracket_00200 :
    QLeadingProductBracket 1000000000000 200 (1354596879344,1354596879388) := by
  have hc : qLeadingRoundedRun 100 100 (1350229928608,1350229928631)=(1354596879344,1354596879388) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 100 100 (1350229928608,1350229928631) (qLeadingProductBracket_00100)
  simpa only [hc] using h

theorem qLeadingProductBracket_00300 :
    QLeadingProductBracket 1000000000000 300 (1355644222712,1355644222772) := by
  have hc : qLeadingRoundedRun 200 100 (1354596879344,1354596879388)=(1355644222712,1355644222772) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 200 100 (1354596879344,1354596879388) (qLeadingProductBracket_00200)
  simpa only [hc] using h

theorem qLeadingProductBracket_00400 :
    QLeadingProductBracket 1000000000000 400 (1356184996450,1356184996526) := by
  have hc : qLeadingRoundedRun 300 100 (1355644222712,1355644222772)=(1356184996450,1356184996526) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 300 100 (1355644222712,1355644222772) (qLeadingProductBracket_00300)
  simpa only [hc] using h

end TwinJacobsthal
