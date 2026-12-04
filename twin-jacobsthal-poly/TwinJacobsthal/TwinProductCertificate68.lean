import TwinJacobsthal.TwinProductCertificate67

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_26900 :
    TwinProductBracket 1000000000000 26900 (660164012622,660164015569) := by
  have hc : twinRoundedRun 26800 100 (660164023614,660164026549)=(660164012622,660164015569) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 26800 100 (660164023614,660164026549) (twinProductBracket_26800)
  simpa only [hc] using h

theorem twinProductBracket_27000 :
    TwinProductBracket 1000000000000 27000 (660164003529,660164006486) := by
  have hc : twinRoundedRun 26900 100 (660164012622,660164015569)=(660164003529,660164006486) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 26900 100 (660164012622,660164015569) (twinProductBracket_26900)
  simpa only [hc] using h

theorem twinProductBracket_27100 :
    TwinProductBracket 1000000000000 27100 (660163994504,660163997471) := by
  have hc : twinRoundedRun 27000 100 (660164003529,660164006486)=(660163994504,660163997471) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 27000 100 (660164003529,660164006486) (twinProductBracket_27000)
  simpa only [hc] using h

theorem twinProductBracket_27200 :
    TwinProductBracket 1000000000000 27200 (660163987332,660163990307) := by
  have hc : twinRoundedRun 27100 100 (660163994504,660163997471)=(660163987332,660163990307) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 27100 100 (660163994504,660163997471) (twinProductBracket_27100)
  simpa only [hc] using h

end TwinJacobsthal
