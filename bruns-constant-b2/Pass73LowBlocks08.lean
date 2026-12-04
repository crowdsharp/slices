import Pass73Floor
import BrunTitchmarsh.PrimeLogChunks47_64
import BrunTitchmarsh.PrimeLogChunks47_65
import BrunTitchmarsh.PrimeLogChunks47_66
import BrunTitchmarsh.PrimeLogChunks47_67

namespace TwinBrunSieve.Certificate73
open BrunTitchmarsh
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem lowBatch64 : (primeLogChunk47_512 ++ primeLogChunk47_513 ++ primeLogChunk47_514 ++ primeLogChunk47_515 ++ primeLogChunk47_516 ++ primeLogChunk47_517 ++ primeLogChunk47_518 ++ primeLogChunk47_519).foldl lowerStep 660161832396210133 = 660161832120966887 := by decide +kernel
theorem lowBatch65 : (primeLogChunk47_520 ++ primeLogChunk47_521 ++ primeLogChunk47_522 ++ primeLogChunk47_523 ++ primeLogChunk47_524 ++ primeLogChunk47_525 ++ primeLogChunk47_526 ++ primeLogChunk47_527).foldl lowerStep 660161832120966887 = 660161831859136996 := by decide +kernel
theorem lowBatch66 : (primeLogChunk47_528 ++ primeLogChunk47_529 ++ primeLogChunk47_530 ++ primeLogChunk47_531 ++ primeLogChunk47_532 ++ primeLogChunk47_533 ++ primeLogChunk47_534 ++ primeLogChunk47_535).foldl lowerStep 660161831859136996 = 660161831600273001 := by decide +kernel
theorem lowBatch67 : (primeLogChunk47_536 ++ primeLogChunk47_537 ++ primeLogChunk47_538 ++ primeLogChunk47_539 ++ primeLogChunk47_540 ++ primeLogChunk47_541 ++ primeLogChunk47_542 ++ primeLogChunk47_543).foldl lowerStep 660161831600273001 = 660161831352859919 := by decide +kernel
theorem lowBatch68 : (primeLogChunk47_544 ++ primeLogChunk47_545 ++ primeLogChunk47_546 ++ primeLogChunk47_547 ++ primeLogChunk47_548 ++ primeLogChunk47_549 ++ primeLogChunk47_550 ++ primeLogChunk47_551).foldl lowerStep 660161831352859919 = 660161831113860353 := by decide +kernel
theorem lowBatch69 : (primeLogChunk47_552 ++ primeLogChunk47_553 ++ primeLogChunk47_554 ++ primeLogChunk47_555 ++ primeLogChunk47_556 ++ primeLogChunk47_557 ++ primeLogChunk47_558 ++ primeLogChunk47_559).foldl lowerStep 660161831113860353 = 660161830881572997 := by decide +kernel
theorem lowBatch70 : (primeLogChunk47_560 ++ primeLogChunk47_561 ++ primeLogChunk47_562 ++ primeLogChunk47_563 ++ primeLogChunk47_564 ++ primeLogChunk47_565 ++ primeLogChunk47_566 ++ primeLogChunk47_567).foldl lowerStep 660161830881572997 = 660161830650778693 := by decide +kernel
theorem lowBatch71 : (primeLogChunk47_568 ++ primeLogChunk47_569 ++ primeLogChunk47_570 ++ primeLogChunk47_571 ++ primeLogChunk47_572 ++ primeLogChunk47_573 ++ primeLogChunk47_574 ++ primeLogChunk47_575).foldl lowerStep 660161830650778693 = 660161830430809484 := by decide +kernel
end TwinBrunSieve.Certificate73
