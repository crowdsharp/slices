import TwinJacobsthal.TwinProductCertificate03

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_01300 :
    TwinProductBracket 1000000000000 1300 (660223777425,660223777632) := by
  have hc : twinRoundedRun 1200 100 (660230120756,660230120948)=(660223777425,660223777632) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 1200 100 (660230120756,660230120948) (twinProductBracket_01200)
  simpa only [hc] using h

theorem twinProductBracket_01400 :
    TwinProductBracket 1000000000000 1400 (660219729723,660219729941) := by
  have hc : twinRoundedRun 1300 100 (660223777425,660223777632)=(660219729723,660219729941) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 1300 100 (660223777425,660223777632) (twinProductBracket_01300)
  simpa only [hc] using h

theorem twinProductBracket_01500 :
    TwinProductBracket 1000000000000 1500 (660214431496,660214431731) := by
  have hc : twinRoundedRun 1400 100 (660219729723,660219729941)=(660214431496,660214431731) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 1400 100 (660219729723,660219729941) (twinProductBracket_01400)
  simpa only [hc] using h

theorem twinProductBracket_01600 :
    TwinProductBracket 1000000000000 1600 (660211150452,660211150699) := by
  have hc : twinRoundedRun 1500 100 (660214431496,660214431731)=(660211150452,660211150699) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 1500 100 (660214431496,660214431731) (twinProductBracket_01500)
  simpa only [hc] using h

end TwinJacobsthal
