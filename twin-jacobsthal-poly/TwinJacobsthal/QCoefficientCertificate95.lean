import TwinJacobsthal.QCoefficientCertificate94

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_37700 :
    QLeadingProductBracket 1000000000000 37700 (1357635077523,1357635081514) := by
  have hc : qLeadingRoundedRun 37600 100 (1357635048803,1357635052784)=(1357635077523,1357635081514) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 37600 100 (1357635048803,1357635052784) (qLeadingProductBracket_37600)
  simpa only [hc] using h

theorem qLeadingProductBracket_37800 :
    QLeadingProductBracket 1000000000000 37800 (1357635091800,1357635095796) := by
  have hc : qLeadingRoundedRun 37700 100 (1357635077523,1357635081514)=(1357635091800,1357635095796) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 37700 100 (1357635077523,1357635081514) (qLeadingProductBracket_37700)
  simpa only [hc] using h

theorem qLeadingProductBracket_37900 :
    QLeadingProductBracket 1000000000000 37900 (1357635120216,1357635124222) := by
  have hc : qLeadingRoundedRun 37800 100 (1357635091800,1357635095796)=(1357635120216,1357635124222) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 37800 100 (1357635091800,1357635095796) (qLeadingProductBracket_37800)
  simpa only [hc] using h

theorem qLeadingProductBracket_38000 :
    QLeadingProductBracket 1000000000000 38000 (1357635145640,1357635149655) := by
  have hc : qLeadingRoundedRun 37900 100 (1357635120216,1357635124222)=(1357635145640,1357635149655) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 37900 100 (1357635120216,1357635124222) (qLeadingProductBracket_37900)
  simpa only [hc] using h

end TwinJacobsthal
