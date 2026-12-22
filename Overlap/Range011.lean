module

public import Overlap.Block79
import Overlap.Range000

@[expose] public section

open Erdos36UpperBound Erdos36UpperBound.Direct Coefficients Coefficient79
namespace Complete
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem ok11 : checkTree (sliceBlockZip 258048 A B 11) 126 cap 11 = true := by
  decide +kernel

theorem ok12 : checkTree (sliceBlockZip 258048 A B 12) 126 cap 11 = true := by
  decide +kernel

theorem ok13 : checkTree (sliceBlockZip 258048 A B 13) 126 cap 11 = true := by
  decide +kernel

theorem ok14 : checkTree (sliceBlockZip 258048 A B 14) 126 cap 11 = true := by
  decide +kernel

theorem ok15 : checkTree (sliceBlockZip 258048 A B 15) 126 cap 11 = true := by
  decide +kernel

theorem ok16 : checkTree (sliceBlockZip 258048 A B 16) 126 cap 11 = true := by
  decide +kernel

theorem ok17 : checkTree (sliceBlockZip 258048 A B 17) 126 cap 11 = true := by
  decide +kernel

theorem ok18 : checkTree (sliceBlockZip 258048 A B 18) 126 cap 11 = true := by
  decide +kernel

theorem ok19 : checkTree (sliceBlockZip 258048 A B 19) 126 cap 11 = true := by
  decide +kernel

theorem ok20 : checkTree (sliceBlockZip 258048 A B 20) 126 cap 11 = true := by
  decide +kernel

theorem ok21 : checkTree (sliceBlockZip 258048 A B 21) 126 cap 11 = true := by
  decide +kernel
end Complete
