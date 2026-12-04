import TwinJacobsthal.QCoefficientCertificate49

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_19700 :
    QLeadingProductBracket 1000000000000 19700 (1357625344873,1357625347101) := by
  have hc : qLeadingRoundedRun 19600 100 (1357625271129,1357625273350)=(1357625344873,1357625347101) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 19600 100 (1357625271129,1357625273350) (qLeadingProductBracket_19600)
  simpa only [hc] using h

theorem qLeadingProductBracket_19800 :
    QLeadingProductBracket 1000000000000 19800 (1357625449300,1357625451538) := by
  have hc : qLeadingRoundedRun 19700 100 (1357625344873,1357625347101)=(1357625449300,1357625451538) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 19700 100 (1357625344873,1357625347101) (qLeadingProductBracket_19700)
  simpa only [hc] using h

theorem qLeadingProductBracket_19900 :
    QLeadingProductBracket 1000000000000 19900 (1357625552689,1357625554937) := by
  have hc : qLeadingRoundedRun 19800 100 (1357625449300,1357625451538)=(1357625552689,1357625554937) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 19800 100 (1357625449300,1357625451538) (qLeadingProductBracket_19800)
  simpa only [hc] using h

theorem qLeadingProductBracket_20000 :
    QLeadingProductBracket 1000000000000 20000 (1357625675382,1357625677642) := by
  have hc : qLeadingRoundedRun 19900 100 (1357625552689,1357625554937)=(1357625675382,1357625677642) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 19900 100 (1357625552689,1357625554937) (qLeadingProductBracket_19900)
  simpa only [hc] using h

end TwinJacobsthal
