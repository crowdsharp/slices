import Pass69Join

namespace TwinBrunSieve.Certificate69
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checkedCredit_601_25 : blockSum checkedCredit 601 25 = 4898367 := by decide +kernel
private theorem checkedCredit_626_25 : blockSum checkedCredit 626 25 = 5612115 := by decide +kernel
private theorem checkedCredit_601_50 : blockSum checkedCredit 601 50 = 10510482 := 
  joinBlocks checkedCredit 601 626 25 25 50 4898367 5612115 10510482 rfl rfl rfl checkedCredit_601_25 checkedCredit_626_25
private theorem checkedCredit_651_25 : blockSum checkedCredit 651 25 = 9940702 := by decide +kernel
private theorem checkedCredit_676_25 : blockSum checkedCredit 676 25 = 7376515 := by decide +kernel
private theorem checkedCredit_651_50 : blockSum checkedCredit 651 50 = 17317217 := 
  joinBlocks checkedCredit 651 676 25 25 50 9940702 7376515 17317217 rfl rfl rfl checkedCredit_651_25 checkedCredit_676_25
private theorem checkedCredit_601_100 : blockSum checkedCredit 601 100 = 27827699 := 
  joinBlocks checkedCredit 601 651 50 50 100 10510482 17317217 27827699 rfl rfl rfl checkedCredit_601_50 checkedCredit_651_50
private theorem checkedCredit_701_25 : blockSum checkedCredit 701 25 = 9391546 := by decide +kernel
private theorem checkedCredit_726_25 : blockSum checkedCredit 726 25 = 5938560 := by decide +kernel
private theorem checkedCredit_701_50 : blockSum checkedCredit 701 50 = 15330106 := 
  joinBlocks checkedCredit 701 726 25 25 50 9391546 5938560 15330106 rfl rfl rfl checkedCredit_701_25 checkedCredit_726_25
private theorem checkedCredit_751_25 : blockSum checkedCredit 751 25 = 5214244 := by decide +kernel
private theorem checkedCredit_776_25 : blockSum checkedCredit 776 25 = 6584684 := by decide +kernel
private theorem checkedCredit_751_50 : blockSum checkedCredit 751 50 = 11798928 := 
  joinBlocks checkedCredit 751 776 25 25 50 5214244 6584684 11798928 rfl rfl rfl checkedCredit_751_25 checkedCredit_776_25
private theorem checkedCredit_701_100 : blockSum checkedCredit 701 100 = 27129034 := 
  joinBlocks checkedCredit 701 751 50 50 100 15330106 11798928 27129034 rfl rfl rfl checkedCredit_701_50 checkedCredit_751_50
theorem checkedCredit_601_200 : blockSum checkedCredit 601 200 = 54956733 := 
  joinBlocks checkedCredit 601 701 100 100 200 27827699 27129034 54956733 rfl rfl rfl checkedCredit_601_100 checkedCredit_701_100
private theorem trialTwin_601_25 : blockSum trialTwin 601 25 = 1 := by decide +kernel
private theorem trialTwin_626_25 : blockSum trialTwin 626 25 = 1 := by decide +kernel
private theorem trialTwin_601_50 : blockSum trialTwin 601 50 = 2 := 
  joinBlocks trialTwin 601 626 25 25 50 1 1 2 rfl rfl rfl trialTwin_601_25 trialTwin_626_25
private theorem trialTwin_651_25 : blockSum trialTwin 651 25 = 1 := by decide +kernel
private theorem trialTwin_676_25 : blockSum trialTwin 676 25 = 0 := by decide +kernel
private theorem trialTwin_651_50 : blockSum trialTwin 651 50 = 1 := 
  joinBlocks trialTwin 651 676 25 25 50 1 0 1 rfl rfl rfl trialTwin_651_25 trialTwin_676_25
private theorem trialTwin_601_100 : blockSum trialTwin 601 100 = 3 := 
  joinBlocks trialTwin 601 651 50 50 100 2 1 3 rfl rfl rfl trialTwin_601_50 trialTwin_651_50
private theorem trialTwin_701_25 : blockSum trialTwin 701 25 = 0 := by decide +kernel
private theorem trialTwin_726_25 : blockSum trialTwin 726 25 = 0 := by decide +kernel
private theorem trialTwin_701_50 : blockSum trialTwin 701 50 = 0 := 
  joinBlocks trialTwin 701 726 25 25 50 0 0 0 rfl rfl rfl trialTwin_701_25 trialTwin_726_25
private theorem trialTwin_751_25 : blockSum trialTwin 751 25 = 0 := by decide +kernel
private theorem trialTwin_776_25 : blockSum trialTwin 776 25 = 0 := by decide +kernel
private theorem trialTwin_751_50 : blockSum trialTwin 751 50 = 0 := 
  joinBlocks trialTwin 751 776 25 25 50 0 0 0 rfl rfl rfl trialTwin_751_25 trialTwin_776_25
private theorem trialTwin_701_100 : blockSum trialTwin 701 100 = 0 := 
  joinBlocks trialTwin 701 751 50 50 100 0 0 0 rfl rfl rfl trialTwin_701_50 trialTwin_751_50
theorem trialTwin_601_200 : blockSum trialTwin 601 200 = 3 := 
  joinBlocks trialTwin 601 701 100 100 200 3 0 3 rfl rfl rfl trialTwin_601_100 trialTwin_701_100
end TwinBrunSieve.Certificate69
