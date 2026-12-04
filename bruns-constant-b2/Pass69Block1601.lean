import Pass69Join

namespace TwinBrunSieve.Certificate69
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checkedCredit_1601_25 : blockSum checkedCredit 1601 25 = 3038637 := by decide +kernel
private theorem checkedCredit_1626_25 : blockSum checkedCredit 1626 25 = 4115567 := by decide +kernel
private theorem checkedCredit_1601_50 : blockSum checkedCredit 1601 50 = 7154204 := 
  joinBlocks checkedCredit 1601 1626 25 25 50 3038637 4115567 7154204 rfl rfl rfl checkedCredit_1601_25 checkedCredit_1626_25
private theorem checkedCredit_1651_25 : blockSum checkedCredit 1651 25 = 2565806 := by decide +kernel
private theorem checkedCredit_1676_25 : blockSum checkedCredit 1676 25 = 2297797 := by decide +kernel
private theorem checkedCredit_1651_50 : blockSum checkedCredit 1651 50 = 4863603 := 
  joinBlocks checkedCredit 1651 1676 25 25 50 2565806 2297797 4863603 rfl rfl rfl checkedCredit_1651_25 checkedCredit_1676_25
private theorem checkedCredit_1601_100 : blockSum checkedCredit 1601 100 = 12017807 := 
  joinBlocks checkedCredit 1601 1651 50 50 100 7154204 4863603 12017807 rfl rfl rfl checkedCredit_1601_50 checkedCredit_1651_50
private theorem checkedCredit_1701_25 : blockSum checkedCredit 1701 25 = 3082637 := by decide +kernel
private theorem checkedCredit_1726_25 : blockSum checkedCredit 1726 25 = 3544598 := by decide +kernel
private theorem checkedCredit_1701_50 : blockSum checkedCredit 1701 50 = 6627235 := 
  joinBlocks checkedCredit 1701 1726 25 25 50 3082637 3544598 6627235 rfl rfl rfl checkedCredit_1701_25 checkedCredit_1726_25
private theorem checkedCredit_1751_25 : blockSum checkedCredit 1751 25 = 3581101 := by decide +kernel
private theorem checkedCredit_1776_25 : blockSum checkedCredit 1776 25 = 2367268 := by decide +kernel
private theorem checkedCredit_1751_50 : blockSum checkedCredit 1751 50 = 5948369 := 
  joinBlocks checkedCredit 1751 1776 25 25 50 3581101 2367268 5948369 rfl rfl rfl checkedCredit_1751_25 checkedCredit_1776_25
private theorem checkedCredit_1701_100 : blockSum checkedCredit 1701 100 = 12575604 := 
  joinBlocks checkedCredit 1701 1751 50 50 100 6627235 5948369 12575604 rfl rfl rfl checkedCredit_1701_50 checkedCredit_1751_50
theorem checkedCredit_1601_200 : blockSum checkedCredit 1601 200 = 24593411 := 
  joinBlocks checkedCredit 1601 1701 100 100 200 12017807 12575604 24593411 rfl rfl rfl checkedCredit_1601_100 checkedCredit_1701_100
private theorem trialTwin_1601_25 : blockSum trialTwin 1601 25 = 2 := by decide +kernel
private theorem trialTwin_1626_25 : blockSum trialTwin 1626 25 = 0 := by decide +kernel
private theorem trialTwin_1601_50 : blockSum trialTwin 1601 50 = 2 := 
  joinBlocks trialTwin 1601 1626 25 25 50 2 0 2 rfl rfl rfl trialTwin_1601_25 trialTwin_1626_25
private theorem trialTwin_1651_25 : blockSum trialTwin 1651 25 = 1 := by decide +kernel
private theorem trialTwin_1676_25 : blockSum trialTwin 1676 25 = 1 := by decide +kernel
private theorem trialTwin_1651_50 : blockSum trialTwin 1651 50 = 2 := 
  joinBlocks trialTwin 1651 1676 25 25 50 1 1 2 rfl rfl rfl trialTwin_1651_25 trialTwin_1676_25
private theorem trialTwin_1601_100 : blockSum trialTwin 1601 100 = 4 := 
  joinBlocks trialTwin 1601 1651 50 50 100 2 2 4 rfl rfl rfl trialTwin_1601_50 trialTwin_1651_50
private theorem trialTwin_1701_25 : blockSum trialTwin 1701 25 = 1 := by decide +kernel
private theorem trialTwin_1726_25 : blockSum trialTwin 1726 25 = 0 := by decide +kernel
private theorem trialTwin_1701_50 : blockSum trialTwin 1701 50 = 1 := 
  joinBlocks trialTwin 1701 1726 25 25 50 1 0 1 rfl rfl rfl trialTwin_1701_25 trialTwin_1726_25
private theorem trialTwin_1751_25 : blockSum trialTwin 1751 25 = 0 := by decide +kernel
private theorem trialTwin_1776_25 : blockSum trialTwin 1776 25 = 1 := by decide +kernel
private theorem trialTwin_1751_50 : blockSum trialTwin 1751 50 = 1 := 
  joinBlocks trialTwin 1751 1776 25 25 50 0 1 1 rfl rfl rfl trialTwin_1751_25 trialTwin_1776_25
private theorem trialTwin_1701_100 : blockSum trialTwin 1701 100 = 2 := 
  joinBlocks trialTwin 1701 1751 50 50 100 1 1 2 rfl rfl rfl trialTwin_1701_50 trialTwin_1751_50
theorem trialTwin_1601_200 : blockSum trialTwin 1601 200 = 6 := 
  joinBlocks trialTwin 1601 1701 100 100 200 4 2 6 rfl rfl rfl trialTwin_1601_100 trialTwin_1701_100
end TwinBrunSieve.Certificate69
