import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b128 : logBlockOK 128=true := by decide +kernel
private theorem b129 : logBlockOK 129=true := by decide +kernel
private theorem b130 : logBlockOK 130=true := by decide +kernel
private theorem b131 : logBlockOK 131=true := by decide +kernel
private theorem b132 : logBlockOK 132=true := by decide +kernel
private theorem b133 : logBlockOK 133=true := by decide +kernel
private theorem b134 : logBlockOK 134=true := by decide +kernel
private theorem b135 : logBlockOK 135=true := by decide +kernel
private theorem b136 : logBlockOK 136=true := by decide +kernel
private theorem b137 : logBlockOK 137=true := by decide +kernel
private theorem b138 : logBlockOK 138=true := by decide +kernel
private theorem b139 : logBlockOK 139=true := by decide +kernel
private theorem b140 : logBlockOK 140=true := by decide +kernel
private theorem b141 : logBlockOK 141=true := by decide +kernel
private theorem b142 : logBlockOK 142=true := by decide +kernel
private theorem b143 : logBlockOK 143=true := by decide +kernel
private theorem b144 : logBlockOK 144=true := by decide +kernel
private theorem b145 : logBlockOK 145=true := by decide +kernel
private theorem b146 : logBlockOK 146=true := by decide +kernel
private theorem b147 : logBlockOK 147=true := by decide +kernel
private theorem b148 : logBlockOK 148=true := by decide +kernel
private theorem b149 : logBlockOK 149=true := by decide +kernel
private theorem b150 : logBlockOK 150=true := by decide +kernel
private theorem b151 : logBlockOK 151=true := by decide +kernel
private theorem b152 : logBlockOK 152=true := by decide +kernel
private theorem b153 : logBlockOK 153=true := by decide +kernel
private theorem b154 : logBlockOK 154=true := by decide +kernel
private theorem b155 : logBlockOK 155=true := by decide +kernel
private theorem b156 : logBlockOK 156=true := by decide +kernel
private theorem b157 : logBlockOK 157=true := by decide +kernel
private theorem b158 : logBlockOK 158=true := by decide +kernel
private theorem b159 : logBlockOK 159=true := by decide +kernel
theorem logPage4 : (j : Nat) → j<32 → logBlockOK (128+j)=true
  | 0, _ => b128
  | 1, _ => b129
  | 2, _ => b130
  | 3, _ => b131
  | 4, _ => b132
  | 5, _ => b133
  | 6, _ => b134
  | 7, _ => b135
  | 8, _ => b136
  | 9, _ => b137
  | 10, _ => b138
  | 11, _ => b139
  | 12, _ => b140
  | 13, _ => b141
  | 14, _ => b142
  | 15, _ => b143
  | 16, _ => b144
  | 17, _ => b145
  | 18, _ => b146
  | 19, _ => b147
  | 20, _ => b148
  | 21, _ => b149
  | 22, _ => b150
  | 23, _ => b151
  | 24, _ => b152
  | 25, _ => b153
  | 26, _ => b154
  | 27, _ => b155
  | 28, _ => b156
  | 29, _ => b157
  | 30, _ => b158
  | 31, _ => b159
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
