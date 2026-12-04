import Pass73Fold
import BrunTitchmarsh.PrimeLogChunks47_64
import BrunTitchmarsh.PrimeLogChunks47_65
import BrunTitchmarsh.PrimeLogChunks47_66
import BrunTitchmarsh.PrimeLogChunks47_67

namespace TwinBrunSieve.Certificate73
open BrunTitchmarsh
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem batch64 : (primeLogChunk47_512 ++ primeLogChunk47_513 ++ primeLogChunk47_514 ++ primeLogChunk47_515 ++ primeLogChunk47_516 ++ primeLogChunk47_517 ++ primeLogChunk47_518 ++ primeLogChunk47_519).foldl upperStep 660161832396396051 = 660161832121155542 := by decide +kernel
theorem batch65 : (primeLogChunk47_520 ++ primeLogChunk47_521 ++ primeLogChunk47_522 ++ primeLogChunk47_523 ++ primeLogChunk47_524 ++ primeLogChunk47_525 ++ primeLogChunk47_526 ++ primeLogChunk47_527).foldl upperStep 660161832121155542 = 660161831859328336 := by decide +kernel
theorem batch66 : (primeLogChunk47_528 ++ primeLogChunk47_529 ++ primeLogChunk47_530 ++ primeLogChunk47_531 ++ primeLogChunk47_532 ++ primeLogChunk47_533 ++ primeLogChunk47_534 ++ primeLogChunk47_535).foldl upperStep 660161831859328336 = 660161831600467078 := by decide +kernel
theorem batch67 : (primeLogChunk47_536 ++ primeLogChunk47_537 ++ primeLogChunk47_538 ++ primeLogChunk47_539 ++ primeLogChunk47_540 ++ primeLogChunk47_541 ++ primeLogChunk47_542 ++ primeLogChunk47_543).foldl upperStep 660161831600467078 = 660161831353056692 := by decide +kernel
theorem batch68 : (primeLogChunk47_544 ++ primeLogChunk47_545 ++ primeLogChunk47_546 ++ primeLogChunk47_547 ++ primeLogChunk47_548 ++ primeLogChunk47_549 ++ primeLogChunk47_550 ++ primeLogChunk47_551).foldl upperStep 660161831353056692 = 660161831114059808 := by decide +kernel
theorem batch69 : (primeLogChunk47_552 ++ primeLogChunk47_553 ++ primeLogChunk47_554 ++ primeLogChunk47_555 ++ primeLogChunk47_556 ++ primeLogChunk47_557 ++ primeLogChunk47_558 ++ primeLogChunk47_559).foldl upperStep 660161831114059808 = 660161830881775136 := by decide +kernel
theorem batch70 : (primeLogChunk47_560 ++ primeLogChunk47_561 ++ primeLogChunk47_562 ++ primeLogChunk47_563 ++ primeLogChunk47_564 ++ primeLogChunk47_565 ++ primeLogChunk47_566 ++ primeLogChunk47_567).foldl upperStep 660161830881775136 = 660161830650983577 := by decide +kernel
theorem batch71 : (primeLogChunk47_568 ++ primeLogChunk47_569 ++ primeLogChunk47_570 ++ primeLogChunk47_571 ++ primeLogChunk47_572 ++ primeLogChunk47_573 ++ primeLogChunk47_574 ++ primeLogChunk47_575).foldl upperStep 660161830650983577 = 660161830431017059 := by decide +kernel
end TwinBrunSieve.Certificate73
