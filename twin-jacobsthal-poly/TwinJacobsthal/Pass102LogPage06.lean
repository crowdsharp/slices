import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b192 : logBlockOK 192=true := by decide +kernel
private theorem b193 : logBlockOK 193=true := by decide +kernel
private theorem b194 : logBlockOK 194=true := by decide +kernel
private theorem b195 : logBlockOK 195=true := by decide +kernel
private theorem b196 : logBlockOK 196=true := by decide +kernel
private theorem b197 : logBlockOK 197=true := by decide +kernel
private theorem b198 : logBlockOK 198=true := by decide +kernel
private theorem b199 : logBlockOK 199=true := by decide +kernel
private theorem b200 : logBlockOK 200=true := by decide +kernel
private theorem b201 : logBlockOK 201=true := by decide +kernel
private theorem b202 : logBlockOK 202=true := by decide +kernel
private theorem b203 : logBlockOK 203=true := by decide +kernel
private theorem b204 : logBlockOK 204=true := by decide +kernel
private theorem b205 : logBlockOK 205=true := by decide +kernel
private theorem b206 : logBlockOK 206=true := by decide +kernel
private theorem b207 : logBlockOK 207=true := by decide +kernel
private theorem b208 : logBlockOK 208=true := by decide +kernel
private theorem b209 : logBlockOK 209=true := by decide +kernel
private theorem b210 : logBlockOK 210=true := by decide +kernel
private theorem b211 : logBlockOK 211=true := by decide +kernel
private theorem b212 : logBlockOK 212=true := by decide +kernel
private theorem b213 : logBlockOK 213=true := by decide +kernel
private theorem b214 : logBlockOK 214=true := by decide +kernel
private theorem b215 : logBlockOK 215=true := by decide +kernel
private theorem b216 : logBlockOK 216=true := by decide +kernel
private theorem b217 : logBlockOK 217=true := by decide +kernel
private theorem b218 : logBlockOK 218=true := by decide +kernel
private theorem b219 : logBlockOK 219=true := by decide +kernel
private theorem b220 : logBlockOK 220=true := by decide +kernel
private theorem b221 : logBlockOK 221=true := by decide +kernel
private theorem b222 : logBlockOK 222=true := by decide +kernel
private theorem b223 : logBlockOK 223=true := by decide +kernel
theorem logPage6 : (j : Nat) → j<32 → logBlockOK (192+j)=true
  | 0, _ => b192
  | 1, _ => b193
  | 2, _ => b194
  | 3, _ => b195
  | 4, _ => b196
  | 5, _ => b197
  | 6, _ => b198
  | 7, _ => b199
  | 8, _ => b200
  | 9, _ => b201
  | 10, _ => b202
  | 11, _ => b203
  | 12, _ => b204
  | 13, _ => b205
  | 14, _ => b206
  | 15, _ => b207
  | 16, _ => b208
  | 17, _ => b209
  | 18, _ => b210
  | 19, _ => b211
  | 20, _ => b212
  | 21, _ => b213
  | 22, _ => b214
  | 23, _ => b215
  | 24, _ => b216
  | 25, _ => b217
  | 26, _ => b218
  | 27, _ => b219
  | 28, _ => b220
  | 29, _ => b221
  | 30, _ => b222
  | 31, _ => b223
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
