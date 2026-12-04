import TwinJacobsthal.QCoefficientCertificate68

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_27300 :
    QLeadingProductBracket 1000000000000 27300 (1357631111857,1357631114844) := by
  have hc : qLeadingRoundedRun 27200 100 (1357631057058,1357631060035)=(1357631111857,1357631114844) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 27200 100 (1357631057058,1357631060035) (qLeadingProductBracket_27200)
  simpa only [hc] using h

theorem qLeadingProductBracket_27400 :
    QLeadingProductBracket 1000000000000 27400 (1357631139064,1357631142056) := by
  have hc : qLeadingRoundedRun 27300 100 (1357631111857,1357631114844)=(1357631139064,1357631142056) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 27300 100 (1357631111857,1357631114844) (qLeadingProductBracket_27300)
  simpa only [hc] using h

theorem qLeadingProductBracket_27500 :
    QLeadingProductBracket 1000000000000 27500 (1357631193127,1357631196129) := by
  have hc : qLeadingRoundedRun 27400 100 (1357631139064,1357631142056)=(1357631193127,1357631196129) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 27400 100 (1357631139064,1357631142056) (qLeadingProductBracket_27400)
  simpa only [hc] using h

theorem qLeadingProductBracket_27600 :
    QLeadingProductBracket 1000000000000 27600 (1357631236069,1357631239079) := by
  have hc : qLeadingRoundedRun 27500 100 (1357631193127,1357631196129)=(1357631236069,1357631239079) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 27500 100 (1357631193127,1357631196129) (qLeadingProductBracket_27500)
  simpa only [hc] using h

end TwinJacobsthal
