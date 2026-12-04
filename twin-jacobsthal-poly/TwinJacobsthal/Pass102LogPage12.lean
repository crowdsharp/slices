import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b384 : logBlockOK 384=true := by decide +kernel
private theorem b385 : logBlockOK 385=true := by decide +kernel
private theorem b386 : logBlockOK 386=true := by decide +kernel
private theorem b387 : logBlockOK 387=true := by decide +kernel
private theorem b388 : logBlockOK 388=true := by decide +kernel
private theorem b389 : logBlockOK 389=true := by decide +kernel
private theorem b390 : logBlockOK 390=true := by decide +kernel
private theorem b391 : logBlockOK 391=true := by decide +kernel
private theorem b392 : logBlockOK 392=true := by decide +kernel
private theorem b393 : logBlockOK 393=true := by decide +kernel
private theorem b394 : logBlockOK 394=true := by decide +kernel
private theorem b395 : logBlockOK 395=true := by decide +kernel
private theorem b396 : logBlockOK 396=true := by decide +kernel
private theorem b397 : logBlockOK 397=true := by decide +kernel
private theorem b398 : logBlockOK 398=true := by decide +kernel
private theorem b399 : logBlockOK 399=true := by decide +kernel
private theorem b400 : logBlockOK 400=true := by decide +kernel
private theorem b401 : logBlockOK 401=true := by decide +kernel
private theorem b402 : logBlockOK 402=true := by decide +kernel
private theorem b403 : logBlockOK 403=true := by decide +kernel
private theorem b404 : logBlockOK 404=true := by decide +kernel
private theorem b405 : logBlockOK 405=true := by decide +kernel
private theorem b406 : logBlockOK 406=true := by decide +kernel
private theorem b407 : logBlockOK 407=true := by decide +kernel
private theorem b408 : logBlockOK 408=true := by decide +kernel
private theorem b409 : logBlockOK 409=true := by decide +kernel
private theorem b410 : logBlockOK 410=true := by decide +kernel
private theorem b411 : logBlockOK 411=true := by decide +kernel
private theorem b412 : logBlockOK 412=true := by decide +kernel
private theorem b413 : logBlockOK 413=true := by decide +kernel
private theorem b414 : logBlockOK 414=true := by decide +kernel
private theorem b415 : logBlockOK 415=true := by decide +kernel
theorem logPage12 : (j : Nat) → j<32 → logBlockOK (384+j)=true
  | 0, _ => b384
  | 1, _ => b385
  | 2, _ => b386
  | 3, _ => b387
  | 4, _ => b388
  | 5, _ => b389
  | 6, _ => b390
  | 7, _ => b391
  | 8, _ => b392
  | 9, _ => b393
  | 10, _ => b394
  | 11, _ => b395
  | 12, _ => b396
  | 13, _ => b397
  | 14, _ => b398
  | 15, _ => b399
  | 16, _ => b400
  | 17, _ => b401
  | 18, _ => b402
  | 19, _ => b403
  | 20, _ => b404
  | 21, _ => b405
  | 22, _ => b406
  | 23, _ => b407
  | 24, _ => b408
  | 25, _ => b409
  | 26, _ => b410
  | 27, _ => b411
  | 28, _ => b412
  | 29, _ => b413
  | 30, _ => b414
  | 31, _ => b415
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
