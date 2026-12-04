import TwinJacobsthal.QCoefficientCertificate39

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_15700 :
    QLeadingProductBracket 1000000000000 15700 (1357620083583,1357620085412) := by
  have hc : qLeadingRoundedRun 15600 100 (1357619867287,1357619869103)=(1357620083583,1357620085412) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 15600 100 (1357619867287,1357619869103) (qLeadingProductBracket_15600)
  simpa only [hc] using h

theorem qLeadingProductBracket_15800 :
    QLeadingProductBracket 1000000000000 15800 (1357620280419,1357620282260) := by
  have hc : qLeadingRoundedRun 15700 100 (1357620083583,1357620085412)=(1357620280419,1357620282260) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 15700 100 (1357620083583,1357620085412) (qLeadingProductBracket_15700)
  simpa only [hc] using h

theorem qLeadingProductBracket_15900 :
    QLeadingProductBracket 1000000000000 15900 (1357620426343,1357620428193) := by
  have hc : qLeadingRoundedRun 15800 100 (1357620280419,1357620282260)=(1357620426343,1357620428193) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 15800 100 (1357620280419,1357620282260) (qLeadingProductBracket_15800)
  simpa only [hc] using h

theorem qLeadingProductBracket_16000 :
    QLeadingProductBracket 1000000000000 16000 (1357620586656,1357620588516) := by
  have hc : qLeadingRoundedRun 15900 100 (1357620426343,1357620428193)=(1357620586656,1357620588516) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 15900 100 (1357620426343,1357620428193) (qLeadingProductBracket_15900)
  simpa only [hc] using h

end TwinJacobsthal
