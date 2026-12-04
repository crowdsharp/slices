import TwinJacobsthal.QCoefficientCertificate67

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_26900 :
    QLeadingProductBracket 1000000000000 26900 (1357630901128,1357630904077) := by
  have hc : qLeadingRoundedRun 26800 100 (1357630833347,1357630836284)=(1357630901128,1357630904077) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 26800 100 (1357630833347,1357630836284) (qLeadingProductBracket_26800)
  simpa only [hc] using h

theorem qLeadingProductBracket_27000 :
    QLeadingProductBracket 1000000000000 27000 (1357630957192,1357630960151) := by
  have hc : qLeadingRoundedRun 26900 100 (1357630901128,1357630904077)=(1357630957192,1357630960151) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 26900 100 (1357630901128,1357630904077) (qLeadingProductBracket_26900)
  simpa only [hc] using h

theorem qLeadingProductBracket_27100 :
    QLeadingProductBracket 1000000000000 27100 (1357631012840,1357631015809) := by
  have hc : qLeadingRoundedRun 27000 100 (1357630957192,1357630960151)=(1357631012840,1357631015809) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 27000 100 (1357630957192,1357630960151) (qLeadingProductBracket_27000)
  simpa only [hc] using h

theorem qLeadingProductBracket_27200 :
    QLeadingProductBracket 1000000000000 27200 (1357631057058,1357631060035) := by
  have hc : qLeadingRoundedRun 27100 100 (1357631012840,1357631015809)=(1357631057058,1357631060035) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 27100 100 (1357631012840,1357631015809) (qLeadingProductBracket_27100)
  simpa only [hc] using h

end TwinJacobsthal
