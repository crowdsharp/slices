import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b224 : logBlockOK 224=true := by decide +kernel
private theorem b225 : logBlockOK 225=true := by decide +kernel
private theorem b226 : logBlockOK 226=true := by decide +kernel
private theorem b227 : logBlockOK 227=true := by decide +kernel
private theorem b228 : logBlockOK 228=true := by decide +kernel
private theorem b229 : logBlockOK 229=true := by decide +kernel
private theorem b230 : logBlockOK 230=true := by decide +kernel
private theorem b231 : logBlockOK 231=true := by decide +kernel
private theorem b232 : logBlockOK 232=true := by decide +kernel
private theorem b233 : logBlockOK 233=true := by decide +kernel
private theorem b234 : logBlockOK 234=true := by decide +kernel
private theorem b235 : logBlockOK 235=true := by decide +kernel
private theorem b236 : logBlockOK 236=true := by decide +kernel
private theorem b237 : logBlockOK 237=true := by decide +kernel
private theorem b238 : logBlockOK 238=true := by decide +kernel
private theorem b239 : logBlockOK 239=true := by decide +kernel
private theorem b240 : logBlockOK 240=true := by decide +kernel
private theorem b241 : logBlockOK 241=true := by decide +kernel
private theorem b242 : logBlockOK 242=true := by decide +kernel
private theorem b243 : logBlockOK 243=true := by decide +kernel
private theorem b244 : logBlockOK 244=true := by decide +kernel
private theorem b245 : logBlockOK 245=true := by decide +kernel
private theorem b246 : logBlockOK 246=true := by decide +kernel
private theorem b247 : logBlockOK 247=true := by decide +kernel
private theorem b248 : logBlockOK 248=true := by decide +kernel
private theorem b249 : logBlockOK 249=true := by decide +kernel
private theorem b250 : logBlockOK 250=true := by decide +kernel
private theorem b251 : logBlockOK 251=true := by decide +kernel
private theorem b252 : logBlockOK 252=true := by decide +kernel
private theorem b253 : logBlockOK 253=true := by decide +kernel
private theorem b254 : logBlockOK 254=true := by decide +kernel
private theorem b255 : logBlockOK 255=true := by decide +kernel
theorem logPage7 : (j : Nat) → j<32 → logBlockOK (224+j)=true
  | 0, _ => b224
  | 1, _ => b225
  | 2, _ => b226
  | 3, _ => b227
  | 4, _ => b228
  | 5, _ => b229
  | 6, _ => b230
  | 7, _ => b231
  | 8, _ => b232
  | 9, _ => b233
  | 10, _ => b234
  | 11, _ => b235
  | 12, _ => b236
  | 13, _ => b237
  | 14, _ => b238
  | 15, _ => b239
  | 16, _ => b240
  | 17, _ => b241
  | 18, _ => b242
  | 19, _ => b243
  | 20, _ => b244
  | 21, _ => b245
  | 22, _ => b246
  | 23, _ => b247
  | 24, _ => b248
  | 25, _ => b249
  | 26, _ => b250
  | 27, _ => b251
  | 28, _ => b252
  | 29, _ => b253
  | 30, _ => b254
  | 31, _ => b255
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
