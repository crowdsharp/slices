import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b416 : logBlockOK 416=true := by decide +kernel
private theorem b417 : logBlockOK 417=true := by decide +kernel
private theorem b418 : logBlockOK 418=true := by decide +kernel
private theorem b419 : logBlockOK 419=true := by decide +kernel
private theorem b420 : logBlockOK 420=true := by decide +kernel
private theorem b421 : logBlockOK 421=true := by decide +kernel
private theorem b422 : logBlockOK 422=true := by decide +kernel
private theorem b423 : logBlockOK 423=true := by decide +kernel
private theorem b424 : logBlockOK 424=true := by decide +kernel
private theorem b425 : logBlockOK 425=true := by decide +kernel
private theorem b426 : logBlockOK 426=true := by decide +kernel
private theorem b427 : logBlockOK 427=true := by decide +kernel
private theorem b428 : logBlockOK 428=true := by decide +kernel
private theorem b429 : logBlockOK 429=true := by decide +kernel
private theorem b430 : logBlockOK 430=true := by decide +kernel
private theorem b431 : logBlockOK 431=true := by decide +kernel
private theorem b432 : logBlockOK 432=true := by decide +kernel
private theorem b433 : logBlockOK 433=true := by decide +kernel
private theorem b434 : logBlockOK 434=true := by decide +kernel
private theorem b435 : logBlockOK 435=true := by decide +kernel
private theorem b436 : logBlockOK 436=true := by decide +kernel
private theorem b437 : logBlockOK 437=true := by decide +kernel
private theorem b438 : logBlockOK 438=true := by decide +kernel
private theorem b439 : logBlockOK 439=true := by decide +kernel
private theorem b440 : logBlockOK 440=true := by decide +kernel
private theorem b441 : logBlockOK 441=true := by decide +kernel
private theorem b442 : logBlockOK 442=true := by decide +kernel
private theorem b443 : logBlockOK 443=true := by decide +kernel
private theorem b444 : logBlockOK 444=true := by decide +kernel
private theorem b445 : logBlockOK 445=true := by decide +kernel
private theorem b446 : logBlockOK 446=true := by decide +kernel
private theorem b447 : logBlockOK 447=true := by decide +kernel
theorem logPage13 : (j : Nat) → j<32 → logBlockOK (416+j)=true
  | 0, _ => b416
  | 1, _ => b417
  | 2, _ => b418
  | 3, _ => b419
  | 4, _ => b420
  | 5, _ => b421
  | 6, _ => b422
  | 7, _ => b423
  | 8, _ => b424
  | 9, _ => b425
  | 10, _ => b426
  | 11, _ => b427
  | 12, _ => b428
  | 13, _ => b429
  | 14, _ => b430
  | 15, _ => b431
  | 16, _ => b432
  | 17, _ => b433
  | 18, _ => b434
  | 19, _ => b435
  | 20, _ => b436
  | 21, _ => b437
  | 22, _ => b438
  | 23, _ => b439
  | 24, _ => b440
  | 25, _ => b441
  | 26, _ => b442
  | 27, _ => b443
  | 28, _ => b444
  | 29, _ => b445
  | 30, _ => b446
  | 31, _ => b447
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
