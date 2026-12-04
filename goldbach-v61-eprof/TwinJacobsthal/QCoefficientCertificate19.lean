import TwinJacobsthal.QCoefficientCertificate18

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_07300 :
    QLeadingProductBracket 1000000000000 7300 (1357587807238,1357587808166) := by
  have hc : qLeadingRoundedRun 7200 100 (1357586952423,1357586953340)=(1357587807238,1357587808166) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 7200 100 (1357586952423,1357586953340) (qLeadingProductBracket_07200)
  simpa only [hc] using h

theorem qLeadingProductBracket_07400 :
    QLeadingProductBracket 1000000000000 7400 (1357588487622,1357588488559) := by
  have hc : qLeadingRoundedRun 7300 100 (1357587807238,1357587808166)=(1357588487622,1357588488559) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 7300 100 (1357587807238,1357587808166) (qLeadingProductBracket_07300)
  simpa only [hc] using h

theorem qLeadingProductBracket_07500 :
    QLeadingProductBracket 1000000000000 7500 (1357589292719,1357589293667) := by
  have hc : qLeadingRoundedRun 7400 100 (1357588487622,1357588488559)=(1357589292719,1357589293667) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 7400 100 (1357588487622,1357588488559) (qLeadingProductBracket_07400)
  simpa only [hc] using h

theorem qLeadingProductBracket_07600 :
    QLeadingProductBracket 1000000000000 7600 (1357590363954,1357590364917) := by
  have hc : qLeadingRoundedRun 7500 100 (1357589292719,1357589293667)=(1357590363954,1357590364917) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 7500 100 (1357589292719,1357589293667) (qLeadingProductBracket_07500)
  simpa only [hc] using h

end TwinJacobsthal
