import TwinJacobsthal.Pass102DPPage00
import TwinJacobsthal.Pass102DPPage01
import TwinJacobsthal.Pass102DPPage02
import TwinJacobsthal.Pass102DPPage03
import TwinJacobsthal.Pass102DPPage04
import TwinJacobsthal.Pass102DPPage05
import TwinJacobsthal.Pass102DPPage06
import TwinJacobsthal.Pass102DPPage07
import TwinJacobsthal.Pass102DPPage08
import TwinJacobsthal.Pass102DPPage09
import TwinJacobsthal.Pass102DPPage10
import TwinJacobsthal.Pass102DPPage11
import TwinJacobsthal.Pass102DPPage12
import TwinJacobsthal.Pass102DPPage13
import TwinJacobsthal.Pass102DPPage14
import TwinJacobsthal.Pass102DPPage15
import TwinJacobsthal.Pass102DPPage16
import TwinJacobsthal.Pass102DPPage17
import TwinJacobsthal.Pass102DPPage18
import TwinJacobsthal.Pass102DPPage19
import TwinJacobsthal.Pass102DPPage20
import TwinJacobsthal.Pass102DPPage21
namespace TwinJacobsthal.Pass102.DPMesh
private theorem blocks (b : Nat) (h : b<2049) : blockOK b=true := by
  by_cases h0 : b < 96
  · have he : b = 0 + (b-0) := by omega
    simpa only [← he] using (page0 (b-0) (by omega))
  by_cases h1 : b < 192
  · have he : b = 96 + (b-96) := by omega
    simpa only [← he] using (page1 (b-96) (by omega))
  by_cases h2 : b < 288
  · have he : b = 192 + (b-192) := by omega
    simpa only [← he] using (page2 (b-192) (by omega))
  by_cases h3 : b < 384
  · have he : b = 288 + (b-288) := by omega
    simpa only [← he] using (page3 (b-288) (by omega))
  by_cases h4 : b < 480
  · have he : b = 384 + (b-384) := by omega
    simpa only [← he] using (page4 (b-384) (by omega))
  by_cases h5 : b < 576
  · have he : b = 480 + (b-480) := by omega
    simpa only [← he] using (page5 (b-480) (by omega))
  by_cases h6 : b < 672
  · have he : b = 576 + (b-576) := by omega
    simpa only [← he] using (page6 (b-576) (by omega))
  by_cases h7 : b < 768
  · have he : b = 672 + (b-672) := by omega
    simpa only [← he] using (page7 (b-672) (by omega))
  by_cases h8 : b < 864
  · have he : b = 768 + (b-768) := by omega
    simpa only [← he] using (page8 (b-768) (by omega))
  by_cases h9 : b < 960
  · have he : b = 864 + (b-864) := by omega
    simpa only [← he] using (page9 (b-864) (by omega))
  by_cases h10 : b < 1056
  · have he : b = 960 + (b-960) := by omega
    simpa only [← he] using (page10 (b-960) (by omega))
  by_cases h11 : b < 1152
  · have he : b = 1056 + (b-1056) := by omega
    simpa only [← he] using (page11 (b-1056) (by omega))
  by_cases h12 : b < 1248
  · have he : b = 1152 + (b-1152) := by omega
    simpa only [← he] using (page12 (b-1152) (by omega))
  by_cases h13 : b < 1344
  · have he : b = 1248 + (b-1248) := by omega
    simpa only [← he] using (page13 (b-1248) (by omega))
  by_cases h14 : b < 1440
  · have he : b = 1344 + (b-1344) := by omega
    simpa only [← he] using (page14 (b-1344) (by omega))
  by_cases h15 : b < 1536
  · have he : b = 1440 + (b-1440) := by omega
    simpa only [← he] using (page15 (b-1440) (by omega))
  by_cases h16 : b < 1632
  · have he : b = 1536 + (b-1536) := by omega
    simpa only [← he] using (page16 (b-1536) (by omega))
  by_cases h17 : b < 1728
  · have he : b = 1632 + (b-1632) := by omega
    simpa only [← he] using (page17 (b-1632) (by omega))
  by_cases h18 : b < 1824
  · have he : b = 1728 + (b-1728) := by omega
    simpa only [← he] using (page18 (b-1728) (by omega))
  by_cases h19 : b < 1920
  · have he : b = 1824 + (b-1824) := by omega
    simpa only [← he] using (page19 (b-1824) (by omega))
  by_cases h20 : b < 2016
  · have he : b = 1920 + (b-1920) := by omega
    simpa only [← he] using (page20 (b-1920) (by omega))
  by_cases h21 : b < 2049
  · have he : b = 2016 + (b-2016) := by omega
    simpa only [← he] using (page21 (b-2016) (by omega))
  omega
theorem all_rows (i : Nat) (hi : i≤32768) : rowOK i = true := by
  have hb := blocks (i/16) (by omega)
  have hh := List.all_eq_true.mp hb (i%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 16*(i/16)+i%16=i := by omega
  simpa [he,show ¬ i>32768 by omega] using hh

theorem manuscript_anchors : lower 4374=114425116 ∧ lower 4384=11557982012 ∧ lower 4418=49466906782 := by decide +kernel
end TwinJacobsthal.Pass102.DPMesh
