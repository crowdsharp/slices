import TwinJacobsthal.Pass102LogRules
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem b160 : logBlockOK 160=true := by decide +kernel
private theorem b161 : logBlockOK 161=true := by decide +kernel
private theorem b162 : logBlockOK 162=true := by decide +kernel
private theorem b163 : logBlockOK 163=true := by decide +kernel
private theorem b164 : logBlockOK 164=true := by decide +kernel
private theorem b165 : logBlockOK 165=true := by decide +kernel
private theorem b166 : logBlockOK 166=true := by decide +kernel
private theorem b167 : logBlockOK 167=true := by decide +kernel
private theorem b168 : logBlockOK 168=true := by decide +kernel
private theorem b169 : logBlockOK 169=true := by decide +kernel
private theorem b170 : logBlockOK 170=true := by decide +kernel
private theorem b171 : logBlockOK 171=true := by decide +kernel
private theorem b172 : logBlockOK 172=true := by decide +kernel
private theorem b173 : logBlockOK 173=true := by decide +kernel
private theorem b174 : logBlockOK 174=true := by decide +kernel
private theorem b175 : logBlockOK 175=true := by decide +kernel
private theorem b176 : logBlockOK 176=true := by decide +kernel
private theorem b177 : logBlockOK 177=true := by decide +kernel
private theorem b178 : logBlockOK 178=true := by decide +kernel
private theorem b179 : logBlockOK 179=true := by decide +kernel
private theorem b180 : logBlockOK 180=true := by decide +kernel
private theorem b181 : logBlockOK 181=true := by decide +kernel
private theorem b182 : logBlockOK 182=true := by decide +kernel
private theorem b183 : logBlockOK 183=true := by decide +kernel
private theorem b184 : logBlockOK 184=true := by decide +kernel
private theorem b185 : logBlockOK 185=true := by decide +kernel
private theorem b186 : logBlockOK 186=true := by decide +kernel
private theorem b187 : logBlockOK 187=true := by decide +kernel
private theorem b188 : logBlockOK 188=true := by decide +kernel
private theorem b189 : logBlockOK 189=true := by decide +kernel
private theorem b190 : logBlockOK 190=true := by decide +kernel
private theorem b191 : logBlockOK 191=true := by decide +kernel
theorem logPage5 : (j : Nat) → j<32 → logBlockOK (160+j)=true
  | 0, _ => b160
  | 1, _ => b161
  | 2, _ => b162
  | 3, _ => b163
  | 4, _ => b164
  | 5, _ => b165
  | 6, _ => b166
  | 7, _ => b167
  | 8, _ => b168
  | 9, _ => b169
  | 10, _ => b170
  | 11, _ => b171
  | 12, _ => b172
  | 13, _ => b173
  | 14, _ => b174
  | 15, _ => b175
  | 16, _ => b176
  | 17, _ => b177
  | 18, _ => b178
  | 19, _ => b179
  | 20, _ => b180
  | 21, _ => b181
  | 22, _ => b182
  | 23, _ => b183
  | 24, _ => b184
  | 25, _ => b185
  | 26, _ => b186
  | 27, _ => b187
  | 28, _ => b188
  | 29, _ => b189
  | 30, _ => b190
  | 31, _ => b191
  | n+32, h => by omega
end TwinJacobsthal.Pass102.DPMesh
