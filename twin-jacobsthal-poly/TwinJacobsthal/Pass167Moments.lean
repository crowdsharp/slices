import TwinJacobsthal.Pass166Moments

namespace TwinJacobsthal.Pass167
open Pass102.DPMesh
open Pass166 (defect)

def edgeMoment (i j : Nat) : Nat := j^2*(1000000000001*i+95240000*j)

def edgeDenominator (i : Nat) : Nat := i^3*10^12

def internalMoment (i k : Nat) : Nat := (defect (i+k)-defect (i+k+1))*edgeMoment i (i+k+1)

def terminalMoment (i j : Nat) : Nat :=
  (defect (j-1)+(D-lower j))*edgeMoment i j

end TwinJacobsthal.Pass167
