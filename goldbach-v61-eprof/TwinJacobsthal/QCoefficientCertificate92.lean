import TwinJacobsthal.QCoefficientCertificate91

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_36500 :
    QLeadingProductBracket 1000000000000 36500 (1357634713598,1357634717466) := by
  have hc : qLeadingRoundedRun 36400 100 (1357634686041,1357634689900)=(1357634713598,1357634717466) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 36400 100 (1357634686041,1357634689900) (qLeadingProductBracket_36400)
  simpa only [hc] using h

theorem qLeadingProductBracket_36600 :
    QLeadingProductBracket 1000000000000 36600 (1357634747116,1357634750995) := by
  have hc : qLeadingRoundedRun 36500 100 (1357634713598,1357634717466)=(1357634747116,1357634750995) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 36500 100 (1357634713598,1357634717466) (qLeadingProductBracket_36500)
  simpa only [hc] using h

theorem qLeadingProductBracket_36700 :
    QLeadingProductBracket 1000000000000 36700 (1357634777418,1357634781307) := by
  have hc : qLeadingRoundedRun 36600 100 (1357634747116,1357634750995)=(1357634777418,1357634781307) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 36600 100 (1357634747116,1357634750995) (qLeadingProductBracket_36600)
  simpa only [hc] using h

theorem qLeadingProductBracket_36800 :
    QLeadingProductBracket 1000000000000 36800 (1357634813585,1357634817486) := by
  have hc : qLeadingRoundedRun 36700 100 (1357634777418,1357634781307)=(1357634813585,1357634817486) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 36700 100 (1357634777418,1357634781307) (qLeadingProductBracket_36700)
  simpa only [hc] using h

end TwinJacobsthal
