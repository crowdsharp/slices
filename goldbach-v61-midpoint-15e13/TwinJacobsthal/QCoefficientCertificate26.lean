import TwinJacobsthal.QCoefficientCertificate25

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_10100 :
    QLeadingProductBracket 1000000000000 10100 (1357604927242,1357604928480) := by
  have hc : qLeadingRoundedRun 10000 100 (1357604484453,1357604485680)=(1357604927242,1357604928480) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 10000 100 (1357604484453,1357604485680) (qLeadingProductBracket_10000)
  simpa only [hc] using h

theorem qLeadingProductBracket_10200 :
    QLeadingProductBracket 1000000000000 10200 (1357605401520,1357605402770) := by
  have hc : qLeadingRoundedRun 10100 100 (1357604927242,1357604928480)=(1357605401520,1357605402770) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 10100 100 (1357604927242,1357604928480) (qLeadingProductBracket_10100)
  simpa only [hc] using h

theorem qLeadingProductBracket_10300 :
    QLeadingProductBracket 1000000000000 10300 (1357605788929,1357605790189) := by
  have hc : qLeadingRoundedRun 10200 100 (1357605401520,1357605402770)=(1357605788929,1357605790189) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 10200 100 (1357605401520,1357605402770) (qLeadingProductBracket_10200)
  simpa only [hc] using h

theorem qLeadingProductBracket_10400 :
    QLeadingProductBracket 1000000000000 10400 (1357606245958,1357606247230) := by
  have hc : qLeadingRoundedRun 10300 100 (1357605788929,1357605790189)=(1357606245958,1357606247230) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 10300 100 (1357605788929,1357605790189) (qLeadingProductBracket_10300)
  simpa only [hc] using h

end TwinJacobsthal
