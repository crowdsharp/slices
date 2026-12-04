import Pass69Join

namespace TwinBrunSieve.Certificate69
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checkedCredit_801_25 : blockSum checkedCredit 801 25 = 8040444 := by decide +kernel
private theorem checkedCredit_826_25 : blockSum checkedCredit 826 25 = 2217105 := by decide +kernel
private theorem checkedCredit_801_50 : blockSum checkedCredit 801 50 = 10257549 := 
  joinBlocks checkedCredit 801 826 25 25 50 8040444 2217105 10257549 rfl rfl rfl checkedCredit_801_25 checkedCredit_826_25
private theorem checkedCredit_851_25 : blockSum checkedCredit 851 25 = 4912774 := by decide +kernel
private theorem checkedCredit_876_25 : blockSum checkedCredit 876 25 = 4824439 := by decide +kernel
private theorem checkedCredit_851_50 : blockSum checkedCredit 851 50 = 9737213 := 
  joinBlocks checkedCredit 851 876 25 25 50 4912774 4824439 9737213 rfl rfl rfl checkedCredit_851_25 checkedCredit_876_25
private theorem checkedCredit_801_100 : blockSum checkedCredit 801 100 = 19994762 := 
  joinBlocks checkedCredit 801 851 50 50 100 10257549 9737213 19994762 rfl rfl rfl checkedCredit_801_50 checkedCredit_851_50
private theorem checkedCredit_901_25 : blockSum checkedCredit 901 25 = 5236512 := by decide +kernel
private theorem checkedCredit_926_25 : blockSum checkedCredit 926 25 = 5533052 := by decide +kernel
private theorem checkedCredit_901_50 : blockSum checkedCredit 901 50 = 10769564 := 
  joinBlocks checkedCredit 901 926 25 25 50 5236512 5533052 10769564 rfl rfl rfl checkedCredit_901_25 checkedCredit_926_25
private theorem checkedCredit_951_25 : blockSum checkedCredit 951 25 = 4626053 := by decide +kernel
private theorem checkedCredit_976_25 : blockSum checkedCredit 976 25 = 4542977 := by decide +kernel
private theorem checkedCredit_951_50 : blockSum checkedCredit 951 50 = 9169030 := 
  joinBlocks checkedCredit 951 976 25 25 50 4626053 4542977 9169030 rfl rfl rfl checkedCredit_951_25 checkedCredit_976_25
private theorem checkedCredit_901_100 : blockSum checkedCredit 901 100 = 19938594 := 
  joinBlocks checkedCredit 901 951 50 50 100 10769564 9169030 19938594 rfl rfl rfl checkedCredit_901_50 checkedCredit_951_50
theorem checkedCredit_801_200 : blockSum checkedCredit 801 200 = 39933356 := 
  joinBlocks checkedCredit 801 901 100 100 200 19994762 19938594 39933356 rfl rfl rfl checkedCredit_801_100 checkedCredit_901_100
private theorem trialTwin_801_25 : blockSum trialTwin 801 25 = 2 := by decide +kernel
private theorem trialTwin_826_25 : blockSum trialTwin 826 25 = 1 := by decide +kernel
private theorem trialTwin_801_50 : blockSum trialTwin 801 50 = 3 := 
  joinBlocks trialTwin 801 826 25 25 50 2 1 3 rfl rfl rfl trialTwin_801_25 trialTwin_826_25
private theorem trialTwin_851_25 : blockSum trialTwin 851 25 = 1 := by decide +kernel
private theorem trialTwin_876_25 : blockSum trialTwin 876 25 = 1 := by decide +kernel
private theorem trialTwin_851_50 : blockSum trialTwin 851 50 = 2 := 
  joinBlocks trialTwin 851 876 25 25 50 1 1 2 rfl rfl rfl trialTwin_851_25 trialTwin_876_25
private theorem trialTwin_801_100 : blockSum trialTwin 801 100 = 5 := 
  joinBlocks trialTwin 801 851 50 50 100 3 2 5 rfl rfl rfl trialTwin_801_50 trialTwin_851_50
private theorem trialTwin_901_25 : blockSum trialTwin 901 25 = 0 := by decide +kernel
private theorem trialTwin_926_25 : blockSum trialTwin 926 25 = 0 := by decide +kernel
private theorem trialTwin_901_50 : blockSum trialTwin 901 50 = 0 := 
  joinBlocks trialTwin 901 926 25 25 50 0 0 0 rfl rfl rfl trialTwin_901_25 trialTwin_926_25
private theorem trialTwin_951_25 : blockSum trialTwin 951 25 = 0 := by decide +kernel
private theorem trialTwin_976_25 : blockSum trialTwin 976 25 = 0 := by decide +kernel
private theorem trialTwin_951_50 : blockSum trialTwin 951 50 = 0 := 
  joinBlocks trialTwin 951 976 25 25 50 0 0 0 rfl rfl rfl trialTwin_951_25 trialTwin_976_25
private theorem trialTwin_901_100 : blockSum trialTwin 901 100 = 0 := 
  joinBlocks trialTwin 901 951 50 50 100 0 0 0 rfl rfl rfl trialTwin_901_50 trialTwin_951_50
theorem trialTwin_801_200 : blockSum trialTwin 801 200 = 5 := 
  joinBlocks trialTwin 801 901 100 100 200 5 0 5 rfl rfl rfl trialTwin_801_100 trialTwin_901_100
end TwinBrunSieve.Certificate69
