import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b480 : logBlockOK 480=true := by decide +kernel
private theorem b481 : logBlockOK 481=true := by decide +kernel
private theorem b482 : logBlockOK 482=true := by decide +kernel
private theorem b483 : logBlockOK 483=true := by decide +kernel
private theorem b484 : logBlockOK 484=true := by decide +kernel
private theorem b485 : logBlockOK 485=true := by decide +kernel
private theorem b486 : logBlockOK 486=true := by decide +kernel
private theorem b487 : logBlockOK 487=true := by decide +kernel
private theorem b488 : logBlockOK 488=true := by decide +kernel
private theorem b489 : logBlockOK 489=true := by decide +kernel
private theorem b490 : logBlockOK 490=true := by decide +kernel
private theorem b491 : logBlockOK 491=true := by decide +kernel
private theorem b492 : logBlockOK 492=true := by decide +kernel
private theorem b493 : logBlockOK 493=true := by decide +kernel
private theorem b494 : logBlockOK 494=true := by decide +kernel
private theorem b495 : logBlockOK 495=true := by decide +kernel
private theorem b496 : logBlockOK 496=true := by decide +kernel
private theorem b497 : logBlockOK 497=true := by decide +kernel
private theorem b498 : logBlockOK 498=true := by decide +kernel
private theorem b499 : logBlockOK 499=true := by decide +kernel
private theorem b500 : logBlockOK 500=true := by decide +kernel
private theorem b501 : logBlockOK 501=true := by decide +kernel
private theorem b502 : logBlockOK 502=true := by decide +kernel
private theorem b503 : logBlockOK 503=true := by decide +kernel
private theorem b504 : logBlockOK 504=true := by decide +kernel
private theorem b505 : logBlockOK 505=true := by decide +kernel
private theorem b506 : logBlockOK 506=true := by decide +kernel
private theorem b507 : logBlockOK 507=true := by decide +kernel
private theorem b508 : logBlockOK 508=true := by decide +kernel
private theorem b509 : logBlockOK 509=true := by decide +kernel
private theorem b510 : logBlockOK 510=true := by decide +kernel
private theorem b511 : logBlockOK 511=true := by decide +kernel
theorem logPage15 : (j : Nat) → j<32 → logBlockOK (480+j)=true
  | 0, _ => b480
  | 1, _ => b481
  | 2, _ => b482
  | 3, _ => b483
  | 4, _ => b484
  | 5, _ => b485
  | 6, _ => b486
  | 7, _ => b487
  | 8, _ => b488
  | 9, _ => b489
  | 10, _ => b490
  | 11, _ => b491
  | 12, _ => b492
  | 13, _ => b493
  | 14, _ => b494
  | 15, _ => b495
  | 16, _ => b496
  | 17, _ => b497
  | 18, _ => b498
  | 19, _ => b499
  | 20, _ => b500
  | 21, _ => b501
  | 22, _ => b502
  | 23, _ => b503
  | 24, _ => b504
  | 25, _ => b505
  | 26, _ => b506
  | 27, _ => b507
  | 28, _ => b508
  | 29, _ => b509
  | 30, _ => b510
  | 31, _ => b511
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
