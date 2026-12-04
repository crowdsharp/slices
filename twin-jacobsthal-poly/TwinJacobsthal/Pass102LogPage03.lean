import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b96 : logBlockOK 96=true := by decide +kernel
private theorem b97 : logBlockOK 97=true := by decide +kernel
private theorem b98 : logBlockOK 98=true := by decide +kernel
private theorem b99 : logBlockOK 99=true := by decide +kernel
private theorem b100 : logBlockOK 100=true := by decide +kernel
private theorem b101 : logBlockOK 101=true := by decide +kernel
private theorem b102 : logBlockOK 102=true := by decide +kernel
private theorem b103 : logBlockOK 103=true := by decide +kernel
private theorem b104 : logBlockOK 104=true := by decide +kernel
private theorem b105 : logBlockOK 105=true := by decide +kernel
private theorem b106 : logBlockOK 106=true := by decide +kernel
private theorem b107 : logBlockOK 107=true := by decide +kernel
private theorem b108 : logBlockOK 108=true := by decide +kernel
private theorem b109 : logBlockOK 109=true := by decide +kernel
private theorem b110 : logBlockOK 110=true := by decide +kernel
private theorem b111 : logBlockOK 111=true := by decide +kernel
private theorem b112 : logBlockOK 112=true := by decide +kernel
private theorem b113 : logBlockOK 113=true := by decide +kernel
private theorem b114 : logBlockOK 114=true := by decide +kernel
private theorem b115 : logBlockOK 115=true := by decide +kernel
private theorem b116 : logBlockOK 116=true := by decide +kernel
private theorem b117 : logBlockOK 117=true := by decide +kernel
private theorem b118 : logBlockOK 118=true := by decide +kernel
private theorem b119 : logBlockOK 119=true := by decide +kernel
private theorem b120 : logBlockOK 120=true := by decide +kernel
private theorem b121 : logBlockOK 121=true := by decide +kernel
private theorem b122 : logBlockOK 122=true := by decide +kernel
private theorem b123 : logBlockOK 123=true := by decide +kernel
private theorem b124 : logBlockOK 124=true := by decide +kernel
private theorem b125 : logBlockOK 125=true := by decide +kernel
private theorem b126 : logBlockOK 126=true := by decide +kernel
private theorem b127 : logBlockOK 127=true := by decide +kernel
theorem logPage3 : (j : Nat) → j<32 → logBlockOK (96+j)=true
  | 0, _ => b96
  | 1, _ => b97
  | 2, _ => b98
  | 3, _ => b99
  | 4, _ => b100
  | 5, _ => b101
  | 6, _ => b102
  | 7, _ => b103
  | 8, _ => b104
  | 9, _ => b105
  | 10, _ => b106
  | 11, _ => b107
  | 12, _ => b108
  | 13, _ => b109
  | 14, _ => b110
  | 15, _ => b111
  | 16, _ => b112
  | 17, _ => b113
  | 18, _ => b114
  | 19, _ => b115
  | 20, _ => b116
  | 21, _ => b117
  | 22, _ => b118
  | 23, _ => b119
  | 24, _ => b120
  | 25, _ => b121
  | 26, _ => b122
  | 27, _ => b123
  | 28, _ => b124
  | 29, _ => b125
  | 30, _ => b126
  | 31, _ => b127
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
