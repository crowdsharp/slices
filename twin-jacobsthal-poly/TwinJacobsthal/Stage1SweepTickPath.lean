import Init
import TwinJacobsthal.Stage1SweepMeshReplay
import TwinJacobsthal.Stage1SweepTickPathCore
import TwinJacobsthal.CheckedProofReplayO102

/- The declarations below were recovered from a Lean 4.19.0 object. Lean rechecks each proof term. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-

-/
run_cmd Lean.Elab.Command.liftCoreM (TwinJacobsthal.CheckedProofReplay.restore
"[[],[]]")
