import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b448 : logBlockOK 448=true := by decide +kernel
private theorem b449 : logBlockOK 449=true := by decide +kernel
private theorem b450 : logBlockOK 450=true := by decide +kernel
private theorem b451 : logBlockOK 451=true := by decide +kernel
private theorem b452 : logBlockOK 452=true := by decide +kernel
private theorem b453 : logBlockOK 453=true := by decide +kernel
private theorem b454 : logBlockOK 454=true := by decide +kernel
private theorem b455 : logBlockOK 455=true := by decide +kernel
private theorem b456 : logBlockOK 456=true := by decide +kernel
private theorem b457 : logBlockOK 457=true := by decide +kernel
private theorem b458 : logBlockOK 458=true := by decide +kernel
private theorem b459 : logBlockOK 459=true := by decide +kernel
private theorem b460 : logBlockOK 460=true := by decide +kernel
private theorem b461 : logBlockOK 461=true := by decide +kernel
private theorem b462 : logBlockOK 462=true := by decide +kernel
private theorem b463 : logBlockOK 463=true := by decide +kernel
private theorem b464 : logBlockOK 464=true := by decide +kernel
private theorem b465 : logBlockOK 465=true := by decide +kernel
private theorem b466 : logBlockOK 466=true := by decide +kernel
private theorem b467 : logBlockOK 467=true := by decide +kernel
private theorem b468 : logBlockOK 468=true := by decide +kernel
private theorem b469 : logBlockOK 469=true := by decide +kernel
private theorem b470 : logBlockOK 470=true := by decide +kernel
private theorem b471 : logBlockOK 471=true := by decide +kernel
private theorem b472 : logBlockOK 472=true := by decide +kernel
private theorem b473 : logBlockOK 473=true := by decide +kernel
private theorem b474 : logBlockOK 474=true := by decide +kernel
private theorem b475 : logBlockOK 475=true := by decide +kernel
private theorem b476 : logBlockOK 476=true := by decide +kernel
private theorem b477 : logBlockOK 477=true := by decide +kernel
private theorem b478 : logBlockOK 478=true := by decide +kernel
private theorem b479 : logBlockOK 479=true := by decide +kernel
theorem logPage14 : (j : Nat) → j<32 → logBlockOK (448+j)=true
  | 0, _ => b448
  | 1, _ => b449
  | 2, _ => b450
  | 3, _ => b451
  | 4, _ => b452
  | 5, _ => b453
  | 6, _ => b454
  | 7, _ => b455
  | 8, _ => b456
  | 9, _ => b457
  | 10, _ => b458
  | 11, _ => b459
  | 12, _ => b460
  | 13, _ => b461
  | 14, _ => b462
  | 15, _ => b463
  | 16, _ => b464
  | 17, _ => b465
  | 18, _ => b466
  | 19, _ => b467
  | 20, _ => b468
  | 21, _ => b469
  | 22, _ => b470
  | 23, _ => b471
  | 24, _ => b472
  | 25, _ => b473
  | 26, _ => b474
  | 27, _ => b475
  | 28, _ => b476
  | 29, _ => b477
  | 30, _ => b478
  | 31, _ => b479
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
