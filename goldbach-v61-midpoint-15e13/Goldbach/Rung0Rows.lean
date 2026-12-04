import Goldbach.Rung0Inputs

/-! Proposed first-rung states. Correctness is proved in Rung0Trace. -/
namespace Goldbach
namespace LogGridDP
namespace Rung0
open InPlaceDP LogDP

def lowerData0 : List ℤ := [1000000000000000] ++ List.replicate 885 0
def lowerRow0 : Buffer := lowerData0.toArray

def lowerData1 : List ℤ := [1000000000000000] ++ List.replicate 268 0 ++ [666666666666666] ++ List.replicate 616 0
def lowerRow1 : Buffer := lowerData1.toArray

def lowerData2 : List ℤ := [1000000000000000] ++ List.replicate 268 0 ++ [666666666666666] ++ List.replicate 55 0 ++ [400000000000000] ++ List.replicate 268 0 ++ [266666666666666] ++ List.replicate 291 0
def lowerRow2 : Buffer := lowerData2.toArray

def upperData0 : List ℤ := [1000000000000000] ++ List.replicate 885 0
def upperRow0 : Buffer := upperData0.toArray

def upperData1 : List ℤ := [1000000000000000] ++ List.replicate 267 0 ++ [4000000000000000] ++ List.replicate 617 0
def upperRow1 : Buffer := upperData1.toArray

def upperData2 : List ℤ := [1000000000000000] ++ List.replicate 267 0 ++ [4000000000000000] ++ List.replicate 55 0 ++ [3200000000000000] ++ List.replicate 267 0 ++ [12800000000000000] ++ List.replicate 293 0
def upperRow2 : Buffer := upperData2.toArray


end Rung0
end LogGridDP
end Goldbach
