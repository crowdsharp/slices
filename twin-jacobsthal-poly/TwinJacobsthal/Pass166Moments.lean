import TwinJacobsthal.Pass102DPRules

namespace TwinJacobsthal.Pass166
open Pass102.DPMesh

def edgeMoment (i j : Nat) : Nat := j^2*(1000224*i+223*j)

def edgeDenominator (i : Nat) : Nat := i^3*10^6

def defect (k : Nat) : Nat := upper (k-1024)-D

def internalMoment (i k : Nat) : Nat := (defect (i+k)-defect (i+k+1))*edgeMoment i (i+k+1)

def terminalMoment (i j : Nat) : Nat :=
  (defect (j-1)+(D-lower j))*edgeMoment i j

end TwinJacobsthal.Pass166
