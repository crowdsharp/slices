import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b32 : logBlockOK 32=true := by decide +kernel
private theorem b33 : logBlockOK 33=true := by decide +kernel
private theorem b34 : logBlockOK 34=true := by decide +kernel
private theorem b35 : logBlockOK 35=true := by decide +kernel
private theorem b36 : logBlockOK 36=true := by decide +kernel
private theorem b37 : logBlockOK 37=true := by decide +kernel
private theorem b38 : logBlockOK 38=true := by decide +kernel
private theorem b39 : logBlockOK 39=true := by decide +kernel
private theorem b40 : logBlockOK 40=true := by decide +kernel
private theorem b41 : logBlockOK 41=true := by decide +kernel
private theorem b42 : logBlockOK 42=true := by decide +kernel
private theorem b43 : logBlockOK 43=true := by decide +kernel
private theorem b44 : logBlockOK 44=true := by decide +kernel
private theorem b45 : logBlockOK 45=true := by decide +kernel
private theorem b46 : logBlockOK 46=true := by decide +kernel
private theorem b47 : logBlockOK 47=true := by decide +kernel
private theorem b48 : logBlockOK 48=true := by decide +kernel
private theorem b49 : logBlockOK 49=true := by decide +kernel
private theorem b50 : logBlockOK 50=true := by decide +kernel
private theorem b51 : logBlockOK 51=true := by decide +kernel
private theorem b52 : logBlockOK 52=true := by decide +kernel
private theorem b53 : logBlockOK 53=true := by decide +kernel
private theorem b54 : logBlockOK 54=true := by decide +kernel
private theorem b55 : logBlockOK 55=true := by decide +kernel
private theorem b56 : logBlockOK 56=true := by decide +kernel
private theorem b57 : logBlockOK 57=true := by decide +kernel
private theorem b58 : logBlockOK 58=true := by decide +kernel
private theorem b59 : logBlockOK 59=true := by decide +kernel
private theorem b60 : logBlockOK 60=true := by decide +kernel
private theorem b61 : logBlockOK 61=true := by decide +kernel
private theorem b62 : logBlockOK 62=true := by decide +kernel
private theorem b63 : logBlockOK 63=true := by decide +kernel
theorem logPage1 : (j : Nat) → j<32 → logBlockOK (32+j)=true
  | 0, _ => b32
  | 1, _ => b33
  | 2, _ => b34
  | 3, _ => b35
  | 4, _ => b36
  | 5, _ => b37
  | 6, _ => b38
  | 7, _ => b39
  | 8, _ => b40
  | 9, _ => b41
  | 10, _ => b42
  | 11, _ => b43
  | 12, _ => b44
  | 13, _ => b45
  | 14, _ => b46
  | 15, _ => b47
  | 16, _ => b48
  | 17, _ => b49
  | 18, _ => b50
  | 19, _ => b51
  | 20, _ => b52
  | 21, _ => b53
  | 22, _ => b54
  | 23, _ => b55
  | 24, _ => b56
  | 25, _ => b57
  | 26, _ => b58
  | 27, _ => b59
  | 28, _ => b60
  | 29, _ => b61
  | 30, _ => b62
  | 31, _ => b63
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
