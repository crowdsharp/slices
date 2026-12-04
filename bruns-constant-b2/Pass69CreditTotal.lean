import Pass69Join
import Pass69Block0001
import Pass69Block0201
import Pass69Block0401
import Pass69Block0601
import Pass69Block0801
import Pass69Block1001
import Pass69Block1201
import Pass69Block1401
import Pass69Block1601
import Pass69Block1801

namespace TwinBrunSieve.Certificate69
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checkedCreditPrefix400 : blockSum checkedCredit 1 400 = 862508843 :=
  joinBlocks checkedCredit 1 201 200 200 400 736464880 126043963 862508843 rfl rfl rfl checkedCredit_1_200 checkedCredit_201_200
private theorem checkedCreditPrefix600 : blockSum checkedCredit 1 600 = 941999771 :=
  joinBlocks checkedCredit 1 401 400 200 600 862508843 79490928 941999771 rfl rfl rfl checkedCreditPrefix400 checkedCredit_401_200
private theorem checkedCreditPrefix800 : blockSum checkedCredit 1 800 = 996956504 :=
  joinBlocks checkedCredit 1 601 600 200 800 941999771 54956733 996956504 rfl rfl rfl checkedCreditPrefix600 checkedCredit_601_200
private theorem checkedCreditPrefix1000 : blockSum checkedCredit 1 1000 = 1036889860 :=
  joinBlocks checkedCredit 1 801 800 200 1000 996956504 39933356 1036889860 rfl rfl rfl checkedCreditPrefix800 checkedCredit_801_200
private theorem checkedCreditPrefix1200 : blockSum checkedCredit 1 1200 = 1076958986 :=
  joinBlocks checkedCredit 1 1001 1000 200 1200 1036889860 40069126 1076958986 rfl rfl rfl checkedCreditPrefix1000 checkedCredit_1001_200
private theorem checkedCreditPrefix1400 : blockSum checkedCredit 1 1400 = 1109412619 :=
  joinBlocks checkedCredit 1 1201 1200 200 1400 1076958986 32453633 1109412619 rfl rfl rfl checkedCreditPrefix1200 checkedCredit_1201_200
private theorem checkedCreditPrefix1600 : blockSum checkedCredit 1 1600 = 1137487571 :=
  joinBlocks checkedCredit 1 1401 1400 200 1600 1109412619 28074952 1137487571 rfl rfl rfl checkedCreditPrefix1400 checkedCredit_1401_200
private theorem checkedCreditPrefix1800 : blockSum checkedCredit 1 1800 = 1162080982 :=
  joinBlocks checkedCredit 1 1601 1600 200 1800 1137487571 24593411 1162080982 rfl rfl rfl checkedCreditPrefix1600 checkedCredit_1601_200
private theorem checkedCreditPrefix2000 : blockSum checkedCredit 1 2000 = 1181946621 :=
  joinBlocks checkedCredit 1 1801 1800 200 2000 1162080982 19865639 1181946621 rfl rfl rfl checkedCreditPrefix1800 checkedCredit_1801_200
theorem checkedCredit_total : blockSum checkedCredit 1 2000 = 1181946621 := checkedCreditPrefix2000
end TwinBrunSieve.Certificate69
