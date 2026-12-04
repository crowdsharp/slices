import Pass73Floor
import BrunTitchmarsh.PrimeLogChunks47_0
import BrunTitchmarsh.PrimeLogChunks47_1
import BrunTitchmarsh.PrimeLogChunks47_2
import BrunTitchmarsh.PrimeLogChunks47_3
import BrunTitchmarsh.PrimeLogChunks47_4
import BrunTitchmarsh.PrimeLogChunks47_5
import BrunTitchmarsh.PrimeLogChunks47_6
import BrunTitchmarsh.PrimeLogChunks47_7

namespace TwinBrunSieve.Certificate73
open BrunTitchmarsh
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem lowBatch0 : (primeLogChunk47_0 ++ primeLogChunk47_1 ++ primeLogChunk47_2 ++ primeLogChunk47_3 ++ primeLogChunk47_4 ++ primeLogChunk47_5 ++ primeLogChunk47_6 ++ primeLogChunk47_7).foldl lowerStep 1000000000000000000 = 660164016849973850 := by decide +kernel
theorem lowBatch1 : (primeLogChunk47_8 ++ primeLogChunk47_9 ++ primeLogChunk47_10 ++ primeLogChunk47_11 ++ primeLogChunk47_12 ++ primeLogChunk47_13 ++ primeLogChunk47_14 ++ primeLogChunk47_15).foldl lowerStep 660164016849973850 = 660162632815151874 := by decide +kernel
theorem lowBatch2 : (primeLogChunk47_16 ++ primeLogChunk47_17 ++ primeLogChunk47_18 ++ primeLogChunk47_19 ++ primeLogChunk47_20 ++ primeLogChunk47_21 ++ primeLogChunk47_22 ++ primeLogChunk47_23).foldl lowerStep 660162632815151874 = 660162308384721946 := by decide +kernel
theorem lowBatch3 : (primeLogChunk47_24 ++ primeLogChunk47_25 ++ primeLogChunk47_26 ++ primeLogChunk47_27 ++ primeLogChunk47_28 ++ primeLogChunk47_29 ++ primeLogChunk47_30 ++ primeLogChunk47_31).foldl lowerStep 660162308384721946 = 660162165222890520 := by decide +kernel
theorem lowBatch4 : (primeLogChunk47_32 ++ primeLogChunk47_33 ++ primeLogChunk47_34 ++ primeLogChunk47_35 ++ primeLogChunk47_36 ++ primeLogChunk47_37 ++ primeLogChunk47_38 ++ primeLogChunk47_39).foldl lowerStep 660162165222890520 = 660162085809367234 := by decide +kernel
theorem lowBatch5 : (primeLogChunk47_40 ++ primeLogChunk47_41 ++ primeLogChunk47_42 ++ primeLogChunk47_43 ++ primeLogChunk47_44 ++ primeLogChunk47_45 ++ primeLogChunk47_46 ++ primeLogChunk47_47).foldl lowerStep 660162085809367234 = 660162034794885492 := by decide +kernel
theorem lowBatch6 : (primeLogChunk47_48 ++ primeLogChunk47_49 ++ primeLogChunk47_50 ++ primeLogChunk47_51 ++ primeLogChunk47_52 ++ primeLogChunk47_53 ++ primeLogChunk47_54 ++ primeLogChunk47_55).foldl lowerStep 660162034794885492 = 660161999849036048 := by decide +kernel
theorem lowBatch7 : (primeLogChunk47_56 ++ primeLogChunk47_57 ++ primeLogChunk47_58 ++ primeLogChunk47_59 ++ primeLogChunk47_60 ++ primeLogChunk47_61 ++ primeLogChunk47_62 ++ primeLogChunk47_63).foldl lowerStep 660161999849036048 = 660161977151046529 := by decide +kernel
end TwinBrunSieve.Certificate73
