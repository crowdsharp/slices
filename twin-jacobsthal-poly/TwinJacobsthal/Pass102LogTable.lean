import TwinJacobsthal.Pass102LogPage00
import TwinJacobsthal.Pass102LogPage01
import TwinJacobsthal.Pass102LogPage02
import TwinJacobsthal.Pass102LogPage03
import TwinJacobsthal.Pass102LogPage04
import TwinJacobsthal.Pass102LogPage05
import TwinJacobsthal.Pass102LogPage06
import TwinJacobsthal.Pass102LogPage07
import TwinJacobsthal.Pass102LogPage08
import TwinJacobsthal.Pass102LogPage09
import TwinJacobsthal.Pass102LogPage10
import TwinJacobsthal.Pass102LogPage11
import TwinJacobsthal.Pass102LogPage12
import TwinJacobsthal.Pass102LogPage13
import TwinJacobsthal.Pass102LogPage14
import TwinJacobsthal.Pass102LogPage15
namespace TwinJacobsthal.Pass102.DPMesh
set_option maxRecDepth 8000
set_option maxHeartbeats 0
private theorem logBlocks (b : Nat) (hb : b<512) : logBlockOK b=true := by
  by_cases h0 : b<32
  · have he : 0+(b-0)=b := by omega
    simpa only [he] using (logPage0 (b-0) (by omega))
  by_cases h1 : b<64
  · have he : 32+(b-32)=b := by omega
    simpa only [he] using (logPage1 (b-32) (by omega))
  by_cases h2 : b<96
  · have he : 64+(b-64)=b := by omega
    simpa only [he] using (logPage2 (b-64) (by omega))
  by_cases h3 : b<128
  · have he : 96+(b-96)=b := by omega
    simpa only [he] using (logPage3 (b-96) (by omega))
  by_cases h4 : b<160
  · have he : 128+(b-128)=b := by omega
    simpa only [he] using (logPage4 (b-128) (by omega))
  by_cases h5 : b<192
  · have he : 160+(b-160)=b := by omega
    simpa only [he] using (logPage5 (b-160) (by omega))
  by_cases h6 : b<224
  · have he : 192+(b-192)=b := by omega
    simpa only [he] using (logPage6 (b-192) (by omega))
  by_cases h7 : b<256
  · have he : 224+(b-224)=b := by omega
    simpa only [he] using (logPage7 (b-224) (by omega))
  by_cases h8 : b<288
  · have he : 256+(b-256)=b := by omega
    simpa only [he] using (logPage8 (b-256) (by omega))
  by_cases h9 : b<320
  · have he : 288+(b-288)=b := by omega
    simpa only [he] using (logPage9 (b-288) (by omega))
  by_cases h10 : b<352
  · have he : 320+(b-320)=b := by omega
    simpa only [he] using (logPage10 (b-320) (by omega))
  by_cases h11 : b<384
  · have he : 352+(b-352)=b := by omega
    simpa only [he] using (logPage11 (b-352) (by omega))
  by_cases h12 : b<416
  · have he : 384+(b-384)=b := by omega
    simpa only [he] using (logPage12 (b-384) (by omega))
  by_cases h13 : b<448
  · have he : 416+(b-416)=b := by omega
    simpa only [he] using (logPage13 (b-416) (by omega))
  by_cases h14 : b<480
  · have he : 448+(b-448)=b := by omega
    simpa only [he] using (logPage14 (b-448) (by omega))
  by_cases h15 : b<512
  · have he : 480+(b-480)=b := by omega
    simpa only [he] using (logPage15 (b-480) (by omega))
  omega
theorem exact_log_ceiling {i : Nat} (h : 0<i) (ht : i<32768) :
    logStep i = (logNumerator i+logDenominator i-1)/logDenominator i := by
  have hb := logBlocks (i/64) (by omega)
  have hh := List.all_eq_true.mp hb (i%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 64*(i/64)+i%64=i := by omega
  simpa [he,logCeilOK,show i≠0 by omega] using hh
end TwinJacobsthal.Pass102.DPMesh
