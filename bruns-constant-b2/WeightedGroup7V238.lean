import BrunTitchmarsh.PrimeLogPrefix47_3001999
import WeightedChunk70V238
import WeightedChunk71V238
import WeightedChunk72V238
import WeightedChunk73V238
import WeightedChunk74V238
import WeightedChunk75V238

namespace JacobsthalFormal.Pass18.Weighted
open BrunTitchmarsh
set_option maxHeartbeats 0
set_option maxRecDepth 200000
attribute [local irreducible] Bounded

theorem group_70 : Bounded primeLogGroup47_3001999_70 5190121483872190 5190121483874937 := by
  have H := (join chunk_560 (join chunk_561 (join chunk_562 (join chunk_563 (join chunk_564 (join chunk_565 (join chunk_566 chunk_567)))))))
  simpa only [primeLogGroup47_3001999_70,Nat.reduceAdd] using H

theorem group_71 : Bounded primeLogGroup47_3001999_71 4951378760073960 4951378760076653 := by
  have H := (join chunk_568 (join chunk_569 (join chunk_570 (join chunk_571 (join chunk_572 (join chunk_573 (join chunk_574 chunk_575)))))))
  simpa only [primeLogGroup47_3001999_71,Nat.reduceAdd] using H

theorem group_72 : Bounded primeLogGroup47_3001999_72 4769018730419308 4769018730421974 := by
  have H := (join chunk_576 (join chunk_577 (join chunk_578 (join chunk_579 (join chunk_580 (join chunk_581 (join chunk_582 chunk_583)))))))
  simpa only [primeLogGroup47_3001999_72,Nat.reduceAdd] using H

theorem group_73 : Bounded primeLogGroup47_3001999_73 4680362793343697 4680362793346390 := by
  have H := (join chunk_584 (join chunk_585 (join chunk_586 (join chunk_587 (join chunk_588 (join chunk_589 (join chunk_590 chunk_591)))))))
  simpa only [primeLogGroup47_3001999_73,Nat.reduceAdd] using H

theorem group_74 : Bounded primeLogGroup47_3001999_74 4544792151623964 4544792151626642 := by
  have H := (join chunk_592 (join chunk_593 (join chunk_594 (join chunk_595 (join chunk_596 (join chunk_597 (join chunk_598 chunk_599)))))))
  simpa only [primeLogGroup47_3001999_74,Nat.reduceAdd] using H

theorem group_75 : Bounded primeLogGroup47_3001999_75 2235367072550864 2235367072552208 := by
  have H := (join chunk_600 (join chunk_601 (join chunk_602 chunk_603)))
  simpa only [primeLogGroup47_3001999_75,Nat.reduceAdd] using H
end JacobsthalFormal.Pass18.Weighted
