import TwinJacobsthal.QCoefficientCertificate22

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_08900 :
    QLeadingProductBracket 1000000000000 8900 (1357598945605,1357598946711) := by
  have hc : qLeadingRoundedRun 8800 100 (1357598268676,1357598269769)=(1357598945605,1357598946711) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 8800 100 (1357598268676,1357598269769) (qLeadingProductBracket_08800)
  simpa only [hc] using h

theorem qLeadingProductBracket_09000 :
    QLeadingProductBracket 1000000000000 9000 (1357599402919,1357599404034) := by
  have hc : qLeadingRoundedRun 8900 100 (1357598945605,1357598946711)=(1357599402919,1357599404034) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 8900 100 (1357598945605,1357598946711) (qLeadingProductBracket_08900)
  simpa only [hc] using h

theorem qLeadingProductBracket_09100 :
    QLeadingProductBracket 1000000000000 9100 (1357599951503,1357599952629) := by
  have hc : qLeadingRoundedRun 9000 100 (1357599402919,1357599404034)=(1357599951503,1357599952629) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 9000 100 (1357599402919,1357599404034) (qLeadingProductBracket_09000)
  simpa only [hc] using h

theorem qLeadingProductBracket_09200 :
    QLeadingProductBracket 1000000000000 9200 (1357600535123,1357600536261) := by
  have hc : qLeadingRoundedRun 9100 100 (1357599951503,1357599952629)=(1357600535123,1357600536261) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 9100 100 (1357599951503,1357599952629) (qLeadingProductBracket_09100)
  simpa only [hc] using h

end TwinJacobsthal
