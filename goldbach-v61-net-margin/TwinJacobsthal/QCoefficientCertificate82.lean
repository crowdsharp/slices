import TwinJacobsthal.QCoefficientCertificate81

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_32500 :
    QLeadingProductBracket 1000000000000 32500 (1357633395508,1357633398993) := by
  have hc : qLeadingRoundedRun 32400 100 (1357633352953,1357633356427)=(1357633395508,1357633398993) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 32400 100 (1357633352953,1357633356427) (qLeadingProductBracket_32400)
  simpa only [hc] using h

theorem qLeadingProductBracket_32600 :
    QLeadingProductBracket 1000000000000 32600 (1357633437791,1357633441287) := by
  have hc : qLeadingRoundedRun 32500 100 (1357633395508,1357633398993)=(1357633437791,1357633441287) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 32500 100 (1357633395508,1357633398993) (qLeadingProductBracket_32500)
  simpa only [hc] using h

theorem qLeadingProductBracket_32700 :
    QLeadingProductBracket 1000000000000 32700 (1357633472195,1357633475700) := by
  have hc : qLeadingRoundedRun 32600 100 (1357633437791,1357633441287)=(1357633472195,1357633475700) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 32600 100 (1357633437791,1357633441287) (qLeadingProductBracket_32600)
  simpa only [hc] using h

theorem qLeadingProductBracket_32800 :
    QLeadingProductBracket 1000000000000 32800 (1357633510159,1357633513674) := by
  have hc : qLeadingRoundedRun 32700 100 (1357633472195,1357633475700)=(1357633510159,1357633513674) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 32700 100 (1357633472195,1357633475700) (qLeadingProductBracket_32700)
  simpa only [hc] using h

end TwinJacobsthal
