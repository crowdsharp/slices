import TwinJacobsthal.QCoefficientCertificate17

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_06900 :
    QLeadingProductBracket 1000000000000 6900 (1357584320509,1357584321394) := by
  have hc : qLeadingRoundedRun 6800 100 (1357583278744,1357583279617)=(1357584320509,1357584321394) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 6800 100 (1357583278744,1357583279617) (qLeadingProductBracket_06800)
  simpa only [hc] using h

theorem qLeadingProductBracket_07000 :
    QLeadingProductBracket 1000000000000 7000 (1357585414685,1357585415583) := by
  have hc : qLeadingRoundedRun 6900 100 (1357584320509,1357584321394)=(1357585414685,1357585415583) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 6900 100 (1357584320509,1357584321394) (qLeadingProductBracket_06900)
  simpa only [hc] using h

theorem qLeadingProductBracket_07100 :
    QLeadingProductBracket 1000000000000 7100 (1357586154661,1357586155568) := by
  have hc : qLeadingRoundedRun 7000 100 (1357585414685,1357585415583)=(1357586154661,1357586155568) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 7000 100 (1357585414685,1357585415583) (qLeadingProductBracket_07000)
  simpa only [hc] using h

theorem qLeadingProductBracket_07200 :
    QLeadingProductBracket 1000000000000 7200 (1357586952423,1357586953340) := by
  have hc : qLeadingRoundedRun 7100 100 (1357586154661,1357586155568)=(1357586952423,1357586953340) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 7100 100 (1357586154661,1357586155568) (qLeadingProductBracket_07100)
  simpa only [hc] using h

end TwinJacobsthal
