import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b320 : logBlockOK 320=true := by decide +kernel
private theorem b321 : logBlockOK 321=true := by decide +kernel
private theorem b322 : logBlockOK 322=true := by decide +kernel
private theorem b323 : logBlockOK 323=true := by decide +kernel
private theorem b324 : logBlockOK 324=true := by decide +kernel
private theorem b325 : logBlockOK 325=true := by decide +kernel
private theorem b326 : logBlockOK 326=true := by decide +kernel
private theorem b327 : logBlockOK 327=true := by decide +kernel
private theorem b328 : logBlockOK 328=true := by decide +kernel
private theorem b329 : logBlockOK 329=true := by decide +kernel
private theorem b330 : logBlockOK 330=true := by decide +kernel
private theorem b331 : logBlockOK 331=true := by decide +kernel
private theorem b332 : logBlockOK 332=true := by decide +kernel
private theorem b333 : logBlockOK 333=true := by decide +kernel
private theorem b334 : logBlockOK 334=true := by decide +kernel
private theorem b335 : logBlockOK 335=true := by decide +kernel
private theorem b336 : logBlockOK 336=true := by decide +kernel
private theorem b337 : logBlockOK 337=true := by decide +kernel
private theorem b338 : logBlockOK 338=true := by decide +kernel
private theorem b339 : logBlockOK 339=true := by decide +kernel
private theorem b340 : logBlockOK 340=true := by decide +kernel
private theorem b341 : logBlockOK 341=true := by decide +kernel
private theorem b342 : logBlockOK 342=true := by decide +kernel
private theorem b343 : logBlockOK 343=true := by decide +kernel
private theorem b344 : logBlockOK 344=true := by decide +kernel
private theorem b345 : logBlockOK 345=true := by decide +kernel
private theorem b346 : logBlockOK 346=true := by decide +kernel
private theorem b347 : logBlockOK 347=true := by decide +kernel
private theorem b348 : logBlockOK 348=true := by decide +kernel
private theorem b349 : logBlockOK 349=true := by decide +kernel
private theorem b350 : logBlockOK 350=true := by decide +kernel
private theorem b351 : logBlockOK 351=true := by decide +kernel
theorem logPage10 : (j : Nat) → j<32 → logBlockOK (320+j)=true
  | 0, _ => b320
  | 1, _ => b321
  | 2, _ => b322
  | 3, _ => b323
  | 4, _ => b324
  | 5, _ => b325
  | 6, _ => b326
  | 7, _ => b327
  | 8, _ => b328
  | 9, _ => b329
  | 10, _ => b330
  | 11, _ => b331
  | 12, _ => b332
  | 13, _ => b333
  | 14, _ => b334
  | 15, _ => b335
  | 16, _ => b336
  | 17, _ => b337
  | 18, _ => b338
  | 19, _ => b339
  | 20, _ => b340
  | 21, _ => b341
  | 22, _ => b342
  | 23, _ => b343
  | 24, _ => b344
  | 25, _ => b345
  | 26, _ => b346
  | 27, _ => b347
  | 28, _ => b348
  | 29, _ => b349
  | 30, _ => b350
  | 31, _ => b351
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
