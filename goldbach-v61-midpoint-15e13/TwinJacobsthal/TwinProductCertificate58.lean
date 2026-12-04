import TwinJacobsthal.TwinProductCertificate57

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_22900 :
    TwinProductBracket 1000000000000 22900 (660164437468,660164440019) := by
  have hc : twinRoundedRun 22800 100 (660164447594,660164450137)=(660164437468,660164440019) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 22800 100 (660164447594,660164450137) (twinProductBracket_22800)
  simpa only [hc] using h

theorem twinProductBracket_23000 :
    TwinProductBracket 1000000000000 23000 (660164426177,660164428737) := by
  have hc : twinRoundedRun 22900 100 (660164437468,660164440019)=(660164426177,660164428737) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 22900 100 (660164437468,660164440019) (twinProductBracket_22900)
  simpa only [hc] using h

theorem twinProductBracket_23100 :
    TwinProductBracket 1000000000000 23100 (660164406283,660164408859) := by
  have hc : twinRoundedRun 23000 100 (660164426177,660164428737)=(660164406283,660164408859) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 23000 100 (660164426177,660164428737) (twinProductBracket_23000)
  simpa only [hc] using h

theorem twinProductBracket_23200 :
    TwinProductBracket 1000000000000 23200 (660164396433,660164399017) := by
  have hc : twinRoundedRun 23100 100 (660164406283,660164408859)=(660164396433,660164399017) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 23100 100 (660164406283,660164408859) (twinProductBracket_23100)
  simpa only [hc] using h

end TwinJacobsthal
