import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b256 : logBlockOK 256=true := by decide +kernel
private theorem b257 : logBlockOK 257=true := by decide +kernel
private theorem b258 : logBlockOK 258=true := by decide +kernel
private theorem b259 : logBlockOK 259=true := by decide +kernel
private theorem b260 : logBlockOK 260=true := by decide +kernel
private theorem b261 : logBlockOK 261=true := by decide +kernel
private theorem b262 : logBlockOK 262=true := by decide +kernel
private theorem b263 : logBlockOK 263=true := by decide +kernel
private theorem b264 : logBlockOK 264=true := by decide +kernel
private theorem b265 : logBlockOK 265=true := by decide +kernel
private theorem b266 : logBlockOK 266=true := by decide +kernel
private theorem b267 : logBlockOK 267=true := by decide +kernel
private theorem b268 : logBlockOK 268=true := by decide +kernel
private theorem b269 : logBlockOK 269=true := by decide +kernel
private theorem b270 : logBlockOK 270=true := by decide +kernel
private theorem b271 : logBlockOK 271=true := by decide +kernel
private theorem b272 : logBlockOK 272=true := by decide +kernel
private theorem b273 : logBlockOK 273=true := by decide +kernel
private theorem b274 : logBlockOK 274=true := by decide +kernel
private theorem b275 : logBlockOK 275=true := by decide +kernel
private theorem b276 : logBlockOK 276=true := by decide +kernel
private theorem b277 : logBlockOK 277=true := by decide +kernel
private theorem b278 : logBlockOK 278=true := by decide +kernel
private theorem b279 : logBlockOK 279=true := by decide +kernel
private theorem b280 : logBlockOK 280=true := by decide +kernel
private theorem b281 : logBlockOK 281=true := by decide +kernel
private theorem b282 : logBlockOK 282=true := by decide +kernel
private theorem b283 : logBlockOK 283=true := by decide +kernel
private theorem b284 : logBlockOK 284=true := by decide +kernel
private theorem b285 : logBlockOK 285=true := by decide +kernel
private theorem b286 : logBlockOK 286=true := by decide +kernel
private theorem b287 : logBlockOK 287=true := by decide +kernel
theorem logPage8 : (j : Nat) → j<32 → logBlockOK (256+j)=true
  | 0, _ => b256
  | 1, _ => b257
  | 2, _ => b258
  | 3, _ => b259
  | 4, _ => b260
  | 5, _ => b261
  | 6, _ => b262
  | 7, _ => b263
  | 8, _ => b264
  | 9, _ => b265
  | 10, _ => b266
  | 11, _ => b267
  | 12, _ => b268
  | 13, _ => b269
  | 14, _ => b270
  | 15, _ => b271
  | 16, _ => b272
  | 17, _ => b273
  | 18, _ => b274
  | 19, _ => b275
  | 20, _ => b276
  | 21, _ => b277
  | 22, _ => b278
  | 23, _ => b279
  | 24, _ => b280
  | 25, _ => b281
  | 26, _ => b282
  | 27, _ => b283
  | 28, _ => b284
  | 29, _ => b285
  | 30, _ => b286
  | 31, _ => b287
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
