import TwinJacobsthal.Pass102DPCheck084
import TwinJacobsthal.Pass102DPCheck085
namespace TwinJacobsthal.Pass102.DPMesh
theorem page21 : (k : Nat) → k < 33 → blockOK (2016+k)=true
  | 0, _ => block2016
  | 1, _ => block2017
  | 2, _ => block2018
  | 3, _ => block2019
  | 4, _ => block2020
  | 5, _ => block2021
  | 6, _ => block2022
  | 7, _ => block2023
  | 8, _ => block2024
  | 9, _ => block2025
  | 10, _ => block2026
  | 11, _ => block2027
  | 12, _ => block2028
  | 13, _ => block2029
  | 14, _ => block2030
  | 15, _ => block2031
  | 16, _ => block2032
  | 17, _ => block2033
  | 18, _ => block2034
  | 19, _ => block2035
  | 20, _ => block2036
  | 21, _ => block2037
  | 22, _ => block2038
  | 23, _ => block2039
  | 24, _ => block2040
  | 25, _ => block2041
  | 26, _ => block2042
  | 27, _ => block2043
  | 28, _ => block2044
  | 29, _ => block2045
  | 30, _ => block2046
  | 31, _ => block2047
  | 32, _ => block2048
  | n+33, h => by omega
end TwinJacobsthal.Pass102.DPMesh
