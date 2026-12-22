module

public import Overlap.Batch090

@[expose] public section
noncomputable section
namespace InputRows
open Coefficients
set_option maxHeartbeats 1000000000
set_option Elab.async false
set_option maxRecDepth 12000

theorem checked100 : summarize (row a100) = ⟨2048, true, 1799, a100, b6⟩ :=
  certified a100 b6 1799 (by decide +kernel)

theorem checked101 : summarize (row a101) = ⟨2048, true, 0, a101, b5⟩ :=
  certified a101 b5 0 (by decide +kernel)

theorem checked102 : summarize (row a102) = ⟨2048, true, 0, a102, b4⟩ :=
  certified a102 b4 0 (by decide +kernel)

theorem checked103 : summarize (row a103) = ⟨2048, true, 0, a103, b3⟩ :=
  certified a103 b3 0 (by decide +kernel)

theorem checked104 : summarize (row a104) = ⟨2048, true, 0, a104, b2⟩ :=
  certified a104 b2 0 (by decide +kernel)

theorem checked105 : summarize (row a105) = ⟨2048, true, 0, a105, b1⟩ :=
  certified a105 b1 0 (by decide +kernel)

theorem checked106 : summarize (row a106) = ⟨2048, true, 0, a106, b0⟩ :=
  certified a106 b0 0 (by decide +kernel)

end InputRows
