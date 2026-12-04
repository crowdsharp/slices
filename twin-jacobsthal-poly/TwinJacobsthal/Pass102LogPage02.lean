import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b64 : logBlockOK 64=true := by decide +kernel
private theorem b65 : logBlockOK 65=true := by decide +kernel
private theorem b66 : logBlockOK 66=true := by decide +kernel
private theorem b67 : logBlockOK 67=true := by decide +kernel
private theorem b68 : logBlockOK 68=true := by decide +kernel
private theorem b69 : logBlockOK 69=true := by decide +kernel
private theorem b70 : logBlockOK 70=true := by decide +kernel
private theorem b71 : logBlockOK 71=true := by decide +kernel
private theorem b72 : logBlockOK 72=true := by decide +kernel
private theorem b73 : logBlockOK 73=true := by decide +kernel
private theorem b74 : logBlockOK 74=true := by decide +kernel
private theorem b75 : logBlockOK 75=true := by decide +kernel
private theorem b76 : logBlockOK 76=true := by decide +kernel
private theorem b77 : logBlockOK 77=true := by decide +kernel
private theorem b78 : logBlockOK 78=true := by decide +kernel
private theorem b79 : logBlockOK 79=true := by decide +kernel
private theorem b80 : logBlockOK 80=true := by decide +kernel
private theorem b81 : logBlockOK 81=true := by decide +kernel
private theorem b82 : logBlockOK 82=true := by decide +kernel
private theorem b83 : logBlockOK 83=true := by decide +kernel
private theorem b84 : logBlockOK 84=true := by decide +kernel
private theorem b85 : logBlockOK 85=true := by decide +kernel
private theorem b86 : logBlockOK 86=true := by decide +kernel
private theorem b87 : logBlockOK 87=true := by decide +kernel
private theorem b88 : logBlockOK 88=true := by decide +kernel
private theorem b89 : logBlockOK 89=true := by decide +kernel
private theorem b90 : logBlockOK 90=true := by decide +kernel
private theorem b91 : logBlockOK 91=true := by decide +kernel
private theorem b92 : logBlockOK 92=true := by decide +kernel
private theorem b93 : logBlockOK 93=true := by decide +kernel
private theorem b94 : logBlockOK 94=true := by decide +kernel
private theorem b95 : logBlockOK 95=true := by decide +kernel
theorem logPage2 : (j : Nat) → j<32 → logBlockOK (64+j)=true
  | 0, _ => b64
  | 1, _ => b65
  | 2, _ => b66
  | 3, _ => b67
  | 4, _ => b68
  | 5, _ => b69
  | 6, _ => b70
  | 7, _ => b71
  | 8, _ => b72
  | 9, _ => b73
  | 10, _ => b74
  | 11, _ => b75
  | 12, _ => b76
  | 13, _ => b77
  | 14, _ => b78
  | 15, _ => b79
  | 16, _ => b80
  | 17, _ => b81
  | 18, _ => b82
  | 19, _ => b83
  | 20, _ => b84
  | 21, _ => b85
  | 22, _ => b86
  | 23, _ => b87
  | 24, _ => b88
  | 25, _ => b89
  | 26, _ => b90
  | 27, _ => b91
  | 28, _ => b92
  | 29, _ => b93
  | 30, _ => b94
  | 31, _ => b95
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
