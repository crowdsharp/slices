import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b0 : logBlockOK 0=true := by decide +kernel
private theorem b1 : logBlockOK 1=true := by decide +kernel
private theorem b2 : logBlockOK 2=true := by decide +kernel
private theorem b3 : logBlockOK 3=true := by decide +kernel
private theorem b4 : logBlockOK 4=true := by decide +kernel
private theorem b5 : logBlockOK 5=true := by decide +kernel
private theorem b6 : logBlockOK 6=true := by decide +kernel
private theorem b7 : logBlockOK 7=true := by decide +kernel
private theorem b8 : logBlockOK 8=true := by decide +kernel
private theorem b9 : logBlockOK 9=true := by decide +kernel
private theorem b10 : logBlockOK 10=true := by decide +kernel
private theorem b11 : logBlockOK 11=true := by decide +kernel
private theorem b12 : logBlockOK 12=true := by decide +kernel
private theorem b13 : logBlockOK 13=true := by decide +kernel
private theorem b14 : logBlockOK 14=true := by decide +kernel
private theorem b15 : logBlockOK 15=true := by decide +kernel
private theorem b16 : logBlockOK 16=true := by decide +kernel
private theorem b17 : logBlockOK 17=true := by decide +kernel
private theorem b18 : logBlockOK 18=true := by decide +kernel
private theorem b19 : logBlockOK 19=true := by decide +kernel
private theorem b20 : logBlockOK 20=true := by decide +kernel
private theorem b21 : logBlockOK 21=true := by decide +kernel
private theorem b22 : logBlockOK 22=true := by decide +kernel
private theorem b23 : logBlockOK 23=true := by decide +kernel
private theorem b24 : logBlockOK 24=true := by decide +kernel
private theorem b25 : logBlockOK 25=true := by decide +kernel
private theorem b26 : logBlockOK 26=true := by decide +kernel
private theorem b27 : logBlockOK 27=true := by decide +kernel
private theorem b28 : logBlockOK 28=true := by decide +kernel
private theorem b29 : logBlockOK 29=true := by decide +kernel
private theorem b30 : logBlockOK 30=true := by decide +kernel
private theorem b31 : logBlockOK 31=true := by decide +kernel
theorem logPage0 : (j : Nat) → j<32 → logBlockOK (0+j)=true
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | 4, _ => b4
  | 5, _ => b5
  | 6, _ => b6
  | 7, _ => b7
  | 8, _ => b8
  | 9, _ => b9
  | 10, _ => b10
  | 11, _ => b11
  | 12, _ => b12
  | 13, _ => b13
  | 14, _ => b14
  | 15, _ => b15
  | 16, _ => b16
  | 17, _ => b17
  | 18, _ => b18
  | 19, _ => b19
  | 20, _ => b20
  | 21, _ => b21
  | 22, _ => b22
  | 23, _ => b23
  | 24, _ => b24
  | 25, _ => b25
  | 26, _ => b26
  | 27, _ => b27
  | 28, _ => b28
  | 29, _ => b29
  | 30, _ => b30
  | 31, _ => b31
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
