import TwinJacobsthal.QCoefficientCertificate23

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_09300 :
    QLeadingProductBracket 1000000000000 9300 (1357601058972,1357601060121) := by
  have hc : qLeadingRoundedRun 9200 100 (1357600535123,1357600536261)=(1357601058972,1357601060121) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 9200 100 (1357600535123,1357600536261) (qLeadingProductBracket_09200)
  simpa only [hc] using h

theorem qLeadingProductBracket_09400 :
    QLeadingProductBracket 1000000000000 9400 (1357601571390,1357601572550) := by
  have hc : qLeadingRoundedRun 9300 100 (1357601058972,1357601060121)=(1357601571390,1357601572550) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 9300 100 (1357601058972,1357601060121) (qLeadingProductBracket_09300)
  simpa only [hc] using h

theorem qLeadingProductBracket_09500 :
    QLeadingProductBracket 1000000000000 9500 (1357602255774,1357602256949) := by
  have hc : qLeadingRoundedRun 9400 100 (1357601571390,1357601572550)=(1357602255774,1357602256949) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 9400 100 (1357601571390,1357601572550) (qLeadingProductBracket_09400)
  simpa only [hc] using h

theorem qLeadingProductBracket_09600 :
    QLeadingProductBracket 1000000000000 9600 (1357602568965,1357602570147) := by
  have hc : qLeadingRoundedRun 9500 100 (1357602255774,1357602256949)=(1357602568965,1357602570147) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 9500 100 (1357602255774,1357602256949) (qLeadingProductBracket_09500)
  simpa only [hc] using h

end TwinJacobsthal
