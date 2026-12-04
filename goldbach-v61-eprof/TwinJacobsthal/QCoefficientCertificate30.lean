import TwinJacobsthal.QCoefficientCertificate29

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_11700 :
    QLeadingProductBracket 1000000000000 11700 (1357610601068,1357610602470) := by
  have hc : qLeadingRoundedRun 11600 100 (1357610361365,1357610362759)=(1357610601068,1357610602470) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 11600 100 (1357610361365,1357610362759) (qLeadingProductBracket_11600)
  simpa only [hc] using h

theorem qLeadingProductBracket_11800 :
    QLeadingProductBracket 1000000000000 11800 (1357610866639,1357610868050) := by
  have hc : qLeadingRoundedRun 11700 100 (1357610601068,1357610602470)=(1357610866639,1357610868050) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 11700 100 (1357610601068,1357610602470) (qLeadingProductBracket_11700)
  simpa only [hc] using h

theorem qLeadingProductBracket_11900 :
    QLeadingProductBracket 1000000000000 11900 (1357611215269,1357611216692) := by
  have hc : qLeadingRoundedRun 11800 100 (1357610866639,1357610868050)=(1357611215269,1357611216692) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 11800 100 (1357610866639,1357610868050) (qLeadingProductBracket_11800)
  simpa only [hc] using h

theorem qLeadingProductBracket_12000 :
    QLeadingProductBracket 1000000000000 12000 (1357611586321,1357611587757) := by
  have hc : qLeadingRoundedRun 11900 100 (1357611215269,1357611216692)=(1357611586321,1357611587757) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 11900 100 (1357611215269,1357611216692) (qLeadingProductBracket_11900)
  simpa only [hc] using h

end TwinJacobsthal
