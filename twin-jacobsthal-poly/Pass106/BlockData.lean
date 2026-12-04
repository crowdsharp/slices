import Pass106.BlockCore
namespace Subcubic.Pass106
set_option maxRecDepth 10000
theorem value0 : runBlock 0 32 1000000000 = 152852149 := by decide +kernel
theorem value32 : runBlock 32 32 152852149 = 131587346 := by decide +kernel
theorem value64 : runBlock 64 32 131587346 = 121570587 := by decide +kernel
theorem value96 : runBlock 96 32 121570587 = 113866328 := by decide +kernel
theorem value128 : runBlock 128 32 113866328 = 109185431 := by decide +kernel
theorem value160 : runBlock 160 32 109185431 = 105498720 := by decide +kernel
theorem value192 : runBlock 192 32 105498720 = 102938541 := by decide +kernel
theorem value224 : runBlock 224 32 102938541 = 100353274 := by decide +kernel
theorem value256 : runBlock 256 32 100353274 = 97792287 := by decide +kernel
theorem value288 : runBlock 288 32 97792287 = 96214883 := by decide +kernel
theorem value320 : runBlock 320 32 96214883 = 95090692 := by decide +kernel
theorem value352 : runBlock 352 32 95090692 = 93553672 := by decide +kernel
theorem value384 : runBlock 384 32 93553672 = 92619004 := by decide +kernel
theorem value416 : runBlock 416 32 92619004 = 91336574 := by decide +kernel
theorem value448 : runBlock 448 32 91336574 = 90158011 := by decide +kernel
theorem value480 : runBlock 480 32 90158011 = 89255844 := by decide +kernel
theorem value512 : runBlock 512 32 89255844 = 88749841 := by decide +kernel
theorem value544 : runBlock 544 32 88749841 = 87962025 := by decide +kernel
theorem value576 : runBlock 576 32 87962025 = 87077003 := by decide +kernel
theorem value608 : runBlock 608 32 87077003 = 86516507 := by decide +kernel
theorem value640 : runBlock 640 32 86516507 = 85721658 := by decide +kernel
theorem value672 : runBlock 672 32 85721658 = 85097641 := by decide +kernel
theorem value704 : runBlock 704 32 85097641 = 84627090 := by decide +kernel
theorem value736 : runBlock 736 32 84627090 = 84064491 := by decide +kernel
theorem value768 : runBlock 768 32 84064491 = 83634954 := by decide +kernel
theorem value800 : runBlock 800 32 83634954 = 83024799 := by decide +kernel
theorem value832 : runBlock 832 32 83024799 = 82539909 := by decide +kernel
theorem value864 : runBlock 864 32 82539909 = 82166205 := by decide +kernel
theorem value896 : runBlock 896 32 82166205 = 81896307 := by decide +kernel
theorem value928 : runBlock 928 32 81896307 = 81462224 := by decide +kernel
theorem value960 : runBlock 960 32 81462224 = 81046482 := by decide +kernel
theorem value992 : runBlock 992 32 81046482 = 80646735 := by decide +kernel
theorem value1024 : runBlock 1024 32 80646735 = 80259952 := by decide +kernel
theorem value1056 : runBlock 1056 32 80259952 = 79960305 := by decide +kernel
theorem value1088 : runBlock 1088 32 79960305 = 79525773 := by decide +kernel
theorem value1120 : runBlock 1120 32 79525773 = 79315609 := by decide +kernel
theorem value1152 : runBlock 1152 32 79315609 = 79044074 := by decide +kernel
theorem value1184 : runBlock 1184 32 79044074 = 78780575 := by decide +kernel
theorem value1216 : runBlock 1216 32 78780575 = 78460160 := by decide +kernel
theorem value1248 : runBlock 1248 29 78460160 = 78335071 := by decide +kernel
end Subcubic.Pass106
