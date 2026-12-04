import Pass69Join

namespace TwinBrunSieve.Certificate69
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checkedCredit_1801_25 : blockSum checkedCredit 1801 25 = 1544707 := by decide +kernel
private theorem checkedCredit_1826_25 : blockSum checkedCredit 1826 25 = 2316231 := by decide +kernel
private theorem checkedCredit_1801_50 : blockSum checkedCredit 1801 50 = 3860938 := 
  joinBlocks checkedCredit 1801 1826 25 25 50 1544707 2316231 3860938 rfl rfl rfl checkedCredit_1801_25 checkedCredit_1826_25
private theorem checkedCredit_1851_25 : blockSum checkedCredit 1851 25 = 2923913 := by decide +kernel
private theorem checkedCredit_1876_25 : blockSum checkedCredit 1876 25 = 3366608 := by decide +kernel
private theorem checkedCredit_1851_50 : blockSum checkedCredit 1851 50 = 6290521 := 
  joinBlocks checkedCredit 1851 1876 25 25 50 2923913 3366608 6290521 rfl rfl rfl checkedCredit_1851_25 checkedCredit_1876_25
private theorem checkedCredit_1801_100 : blockSum checkedCredit 1801 100 = 10151459 := 
  joinBlocks checkedCredit 1801 1851 50 50 100 3860938 6290521 10151459 rfl rfl rfl checkedCredit_1801_50 checkedCredit_1851_50
private theorem checkedCredit_1901_25 : blockSum checkedCredit 1901 25 = 2293530 := by decide +kernel
private theorem checkedCredit_1926_25 : blockSum checkedCredit 1926 25 = 2305708 := by decide +kernel
private theorem checkedCredit_1901_50 : blockSum checkedCredit 1901 50 = 4599238 := 
  joinBlocks checkedCredit 1901 1926 25 25 50 2293530 2305708 4599238 rfl rfl rfl checkedCredit_1901_25 checkedCredit_1926_25
private theorem checkedCredit_1951_25 : blockSum checkedCredit 1951 25 = 3198814 := by decide +kernel
private theorem checkedCredit_1976_25 : blockSum checkedCredit 1976 25 = 1916128 := by decide +kernel
private theorem checkedCredit_1951_50 : blockSum checkedCredit 1951 50 = 5114942 := 
  joinBlocks checkedCredit 1951 1976 25 25 50 3198814 1916128 5114942 rfl rfl rfl checkedCredit_1951_25 checkedCredit_1976_25
private theorem checkedCredit_1901_100 : blockSum checkedCredit 1901 100 = 9714180 := 
  joinBlocks checkedCredit 1901 1951 50 50 100 4599238 5114942 9714180 rfl rfl rfl checkedCredit_1901_50 checkedCredit_1951_50
theorem checkedCredit_1801_200 : blockSum checkedCredit 1801 200 = 19865639 := 
  joinBlocks checkedCredit 1801 1901 100 100 200 10151459 9714180 19865639 rfl rfl rfl checkedCredit_1801_100 checkedCredit_1901_100
private theorem trialTwin_1801_25 : blockSum trialTwin 1801 25 = 0 := by decide +kernel
private theorem trialTwin_1826_25 : blockSum trialTwin 1826 25 = 0 := by decide +kernel
private theorem trialTwin_1801_50 : blockSum trialTwin 1801 50 = 0 := 
  joinBlocks trialTwin 1801 1826 25 25 50 0 0 0 rfl rfl rfl trialTwin_1801_25 trialTwin_1826_25
private theorem trialTwin_1851_25 : blockSum trialTwin 1851 25 = 1 := by decide +kernel
private theorem trialTwin_1876_25 : blockSum trialTwin 1876 25 = 1 := by decide +kernel
private theorem trialTwin_1851_50 : blockSum trialTwin 1851 50 = 2 := 
  joinBlocks trialTwin 1851 1876 25 25 50 1 1 2 rfl rfl rfl trialTwin_1851_25 trialTwin_1876_25
private theorem trialTwin_1801_100 : blockSum trialTwin 1801 100 = 2 := 
  joinBlocks trialTwin 1801 1851 50 50 100 0 2 2 rfl rfl rfl trialTwin_1801_50 trialTwin_1851_50
private theorem trialTwin_1901_25 : blockSum trialTwin 1901 25 = 0 := by decide +kernel
private theorem trialTwin_1926_25 : blockSum trialTwin 1926 25 = 2 := by decide +kernel
private theorem trialTwin_1901_50 : blockSum trialTwin 1901 50 = 2 := 
  joinBlocks trialTwin 1901 1926 25 25 50 0 2 2 rfl rfl rfl trialTwin_1901_25 trialTwin_1926_25
private theorem trialTwin_1951_25 : blockSum trialTwin 1951 25 = 0 := by decide +kernel
private theorem trialTwin_1976_25 : blockSum trialTwin 1976 25 = 1 := by decide +kernel
private theorem trialTwin_1951_50 : blockSum trialTwin 1951 50 = 1 := 
  joinBlocks trialTwin 1951 1976 25 25 50 0 1 1 rfl rfl rfl trialTwin_1951_25 trialTwin_1976_25
private theorem trialTwin_1901_100 : blockSum trialTwin 1901 100 = 3 := 
  joinBlocks trialTwin 1901 1951 50 50 100 2 1 3 rfl rfl rfl trialTwin_1901_50 trialTwin_1951_50
theorem trialTwin_1801_200 : blockSum trialTwin 1801 200 = 5 := 
  joinBlocks trialTwin 1801 1901 100 100 200 2 3 5 rfl rfl rfl trialTwin_1801_100 trialTwin_1901_100
end TwinBrunSieve.Certificate69
