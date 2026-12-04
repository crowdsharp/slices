import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b352 : logBlockOK 352=true := by decide +kernel
private theorem b353 : logBlockOK 353=true := by decide +kernel
private theorem b354 : logBlockOK 354=true := by decide +kernel
private theorem b355 : logBlockOK 355=true := by decide +kernel
private theorem b356 : logBlockOK 356=true := by decide +kernel
private theorem b357 : logBlockOK 357=true := by decide +kernel
private theorem b358 : logBlockOK 358=true := by decide +kernel
private theorem b359 : logBlockOK 359=true := by decide +kernel
private theorem b360 : logBlockOK 360=true := by decide +kernel
private theorem b361 : logBlockOK 361=true := by decide +kernel
private theorem b362 : logBlockOK 362=true := by decide +kernel
private theorem b363 : logBlockOK 363=true := by decide +kernel
private theorem b364 : logBlockOK 364=true := by decide +kernel
private theorem b365 : logBlockOK 365=true := by decide +kernel
private theorem b366 : logBlockOK 366=true := by decide +kernel
private theorem b367 : logBlockOK 367=true := by decide +kernel
private theorem b368 : logBlockOK 368=true := by decide +kernel
private theorem b369 : logBlockOK 369=true := by decide +kernel
private theorem b370 : logBlockOK 370=true := by decide +kernel
private theorem b371 : logBlockOK 371=true := by decide +kernel
private theorem b372 : logBlockOK 372=true := by decide +kernel
private theorem b373 : logBlockOK 373=true := by decide +kernel
private theorem b374 : logBlockOK 374=true := by decide +kernel
private theorem b375 : logBlockOK 375=true := by decide +kernel
private theorem b376 : logBlockOK 376=true := by decide +kernel
private theorem b377 : logBlockOK 377=true := by decide +kernel
private theorem b378 : logBlockOK 378=true := by decide +kernel
private theorem b379 : logBlockOK 379=true := by decide +kernel
private theorem b380 : logBlockOK 380=true := by decide +kernel
private theorem b381 : logBlockOK 381=true := by decide +kernel
private theorem b382 : logBlockOK 382=true := by decide +kernel
private theorem b383 : logBlockOK 383=true := by decide +kernel
theorem logPage11 : (j : Nat) → j<32 → logBlockOK (352+j)=true
  | 0, _ => b352
  | 1, _ => b353
  | 2, _ => b354
  | 3, _ => b355
  | 4, _ => b356
  | 5, _ => b357
  | 6, _ => b358
  | 7, _ => b359
  | 8, _ => b360
  | 9, _ => b361
  | 10, _ => b362
  | 11, _ => b363
  | 12, _ => b364
  | 13, _ => b365
  | 14, _ => b366
  | 15, _ => b367
  | 16, _ => b368
  | 17, _ => b369
  | 18, _ => b370
  | 19, _ => b371
  | 20, _ => b372
  | 21, _ => b373
  | 22, _ => b374
  | 23, _ => b375
  | 24, _ => b376
  | 25, _ => b377
  | 26, _ => b378
  | 27, _ => b379
  | 28, _ => b380
  | 29, _ => b381
  | 30, _ => b382
  | 31, _ => b383
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
