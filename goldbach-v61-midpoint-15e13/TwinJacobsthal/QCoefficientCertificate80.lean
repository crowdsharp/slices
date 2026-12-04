import TwinJacobsthal.QCoefficientCertificate79

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_31700 :
    QLeadingProductBracket 1000000000000 31700 (1357633087748,1357633091155) := by
  have hc : qLeadingRoundedRun 31600 100 (1357633047093,1357633050490)=(1357633087748,1357633091155) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 31600 100 (1357633047093,1357633050490) (qLeadingProductBracket_31600)
  simpa only [hc] using h

theorem qLeadingProductBracket_31800 :
    QLeadingProductBracket 1000000000000 31800 (1357633128141,1357633131558) := by
  have hc : qLeadingRoundedRun 31700 100 (1357633087748,1357633091155)=(1357633128141,1357633131558) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 31700 100 (1357633087748,1357633091155) (qLeadingProductBracket_31700)
  simpa only [hc] using h

theorem qLeadingProductBracket_31900 :
    QLeadingProductBracket 1000000000000 31900 (1357633156225,1357633159649) := by
  have hc : qLeadingRoundedRun 31800 100 (1357633128141,1357633131558)=(1357633156225,1357633159649) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 31800 100 (1357633128141,1357633131558) (qLeadingProductBracket_31800)
  simpa only [hc] using h

theorem qLeadingProductBracket_32000 :
    QLeadingProductBracket 1000000000000 32000 (1357633180144,1357633183574) := by
  have hc : qLeadingRoundedRun 31900 100 (1357633156225,1357633159649)=(1357633180144,1357633183574) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 31900 100 (1357633156225,1357633159649) (qLeadingProductBracket_31900)
  simpa only [hc] using h

end TwinJacobsthal
