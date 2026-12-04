import Init
namespace TwinJacobsthal.Pass103
def harmonicScale : Nat := 10000000000000000
def harmonicFloor : Nat → Nat
  | 0 => 0
  | n+1 => harmonicFloor n + harmonicScale/(n+1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem floor8192 : harmonicFloor 8192 = 95881900460949126 := by decide +kernel
end TwinJacobsthal.Pass103
