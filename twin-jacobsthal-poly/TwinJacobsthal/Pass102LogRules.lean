import TwinJacobsthal.Pass102DPCuts
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
def logNumerator (i : Nat) := (10^15)*(6*i^2+2-3*i)
def logDenominator (i : Nat) := 3*i^3
def logCeilOK (i : Nat) : Bool := i=0 ||
  logStep i = (logNumerator i+logDenominator i-1)/logDenominator i
def logBlockOK (b : Nat) := (List.range 64).all (fun j => logCeilOK (64*b+j))
end TwinJacobsthal.Pass102.DPMesh
