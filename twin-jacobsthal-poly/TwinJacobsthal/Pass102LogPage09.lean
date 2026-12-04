import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b288 : logBlockOK 288=true := by decide +kernel
private theorem b289 : logBlockOK 289=true := by decide +kernel
private theorem b290 : logBlockOK 290=true := by decide +kernel
private theorem b291 : logBlockOK 291=true := by decide +kernel
private theorem b292 : logBlockOK 292=true := by decide +kernel
private theorem b293 : logBlockOK 293=true := by decide +kernel
private theorem b294 : logBlockOK 294=true := by decide +kernel
private theorem b295 : logBlockOK 295=true := by decide +kernel
private theorem b296 : logBlockOK 296=true := by decide +kernel
private theorem b297 : logBlockOK 297=true := by decide +kernel
private theorem b298 : logBlockOK 298=true := by decide +kernel
private theorem b299 : logBlockOK 299=true := by decide +kernel
private theorem b300 : logBlockOK 300=true := by decide +kernel
private theorem b301 : logBlockOK 301=true := by decide +kernel
private theorem b302 : logBlockOK 302=true := by decide +kernel
private theorem b303 : logBlockOK 303=true := by decide +kernel
private theorem b304 : logBlockOK 304=true := by decide +kernel
private theorem b305 : logBlockOK 305=true := by decide +kernel
private theorem b306 : logBlockOK 306=true := by decide +kernel
private theorem b307 : logBlockOK 307=true := by decide +kernel
private theorem b308 : logBlockOK 308=true := by decide +kernel
private theorem b309 : logBlockOK 309=true := by decide +kernel
private theorem b310 : logBlockOK 310=true := by decide +kernel
private theorem b311 : logBlockOK 311=true := by decide +kernel
private theorem b312 : logBlockOK 312=true := by decide +kernel
private theorem b313 : logBlockOK 313=true := by decide +kernel
private theorem b314 : logBlockOK 314=true := by decide +kernel
private theorem b315 : logBlockOK 315=true := by decide +kernel
private theorem b316 : logBlockOK 316=true := by decide +kernel
private theorem b317 : logBlockOK 317=true := by decide +kernel
private theorem b318 : logBlockOK 318=true := by decide +kernel
private theorem b319 : logBlockOK 319=true := by decide +kernel
theorem logPage9 : (j : Nat) → j<32 → logBlockOK (288+j)=true
  | 0, _ => b288
  | 1, _ => b289
  | 2, _ => b290
  | 3, _ => b291
  | 4, _ => b292
  | 5, _ => b293
  | 6, _ => b294
  | 7, _ => b295
  | 8, _ => b296
  | 9, _ => b297
  | 10, _ => b298
  | 11, _ => b299
  | 12, _ => b300
  | 13, _ => b301
  | 14, _ => b302
  | 15, _ => b303
  | 16, _ => b304
  | 17, _ => b305
  | 18, _ => b306
  | 19, _ => b307
  | 20, _ => b308
  | 21, _ => b309
  | 22, _ => b310
  | 23, _ => b311
  | 24, _ => b312
  | 25, _ => b313
  | 26, _ => b314
  | 27, _ => b315
  | 28, _ => b316
  | 29, _ => b317
  | 30, _ => b318
  | 31, _ => b319
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
