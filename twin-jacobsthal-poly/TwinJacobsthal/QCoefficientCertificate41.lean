import TwinJacobsthal.QCoefficientCertificate40

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_16100 :
    QLeadingProductBracket 1000000000000 16100 (1357620776178,1357620778050) := by
  have hc : qLeadingRoundedRun 16000 100 (1357620586656,1357620588516)=(1357620776178,1357620778050) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 16000 100 (1357620586656,1357620588516) (qLeadingProductBracket_16000)
  simpa only [hc] using h

theorem qLeadingProductBracket_16200 :
    QLeadingProductBracket 1000000000000 16200 (1357620916675,1357620918556) := by
  have hc : qLeadingRoundedRun 16100 100 (1357620776178,1357620778050)=(1357620916675,1357620918556) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 16100 100 (1357620776178,1357620778050) (qLeadingProductBracket_16100)
  simpa only [hc] using h

theorem qLeadingProductBracket_16300 :
    QLeadingProductBracket 1000000000000 16300 (1357621040177,1357621042066) := by
  have hc : qLeadingRoundedRun 16200 100 (1357620916675,1357620918556)=(1357621040177,1357621042066) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 16200 100 (1357620916675,1357620918556) (qLeadingProductBracket_16200)
  simpa only [hc] using h

theorem qLeadingProductBracket_16400 :
    QLeadingProductBracket 1000000000000 16400 (1357621177367,1357621179265) := by
  have hc : qLeadingRoundedRun 16300 100 (1357621040177,1357621042066)=(1357621177367,1357621179265) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 16300 100 (1357621040177,1357621042066) (qLeadingProductBracket_16300)
  simpa only [hc] using h

end TwinJacobsthal
