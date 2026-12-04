import TwinJacobsthal.QCoefficientCertificate27

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_10900 :
    QLeadingProductBracket 1000000000000 10900 (1357608075606,1357608076929) := by
  have hc : qLeadingRoundedRun 10800 100 (1357607730370,1357607731683)=(1357608075606,1357608076929) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 10800 100 (1357607730370,1357607731683) (qLeadingProductBracket_10800)
  simpa only [hc] using h

theorem qLeadingProductBracket_11000 :
    QLeadingProductBracket 1000000000000 11000 (1357608415146,1357608416479) := by
  have hc : qLeadingRoundedRun 10900 100 (1357608075606,1357608076929)=(1357608415146,1357608416479) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 10900 100 (1357608075606,1357608076929) (qLeadingProductBracket_10900)
  simpa only [hc] using h

theorem qLeadingProductBracket_11100 :
    QLeadingProductBracket 1000000000000 11100 (1357608748146,1357608749489) := by
  have hc : qLeadingRoundedRun 11000 100 (1357608415146,1357608416479)=(1357608748146,1357608749489) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 11000 100 (1357608415146,1357608416479) (qLeadingProductBracket_11000)
  simpa only [hc] using h

theorem qLeadingProductBracket_11200 :
    QLeadingProductBracket 1000000000000 11200 (1357609108432,1357609109786) := by
  have hc : qLeadingRoundedRun 11100 100 (1357608748146,1357608749489)=(1357609108432,1357609109786) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 11100 100 (1357608748146,1357608749489) (qLeadingProductBracket_11100)
  simpa only [hc] using h

end TwinJacobsthal
