import TwinJacobsthal.Pass102J0Data
namespace TwinJacobsthal.Pass102.J0Mesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0

theorem block320 : blockOK 320 = true := by decide +kernel

end TwinJacobsthal.Pass102.J0Mesh
