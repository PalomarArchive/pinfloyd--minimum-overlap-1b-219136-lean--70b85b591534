module

public import Overlap.Blocks

@[expose] public section
noncomputable section
namespace InputRows
open Coefficients
set_option maxHeartbeats 1000000000
set_option Elab.async false
set_option maxRecDepth 12000

theorem checked0 : summarize (row a0) = ⟨2048, true, 0, a0, b106⟩ :=
  certified a0 b106 0 (by decide +kernel)

theorem checked1 : summarize (row a1) = ⟨2048, true, 0, a1, b105⟩ :=
  certified a1 b105 0 (by decide +kernel)

theorem checked2 : summarize (row a2) = ⟨2048, true, 0, a2, b104⟩ :=
  certified a2 b104 0 (by decide +kernel)

theorem checked3 : summarize (row a3) = ⟨2048, true, 0, a3, b103⟩ :=
  certified a3 b103 0 (by decide +kernel)

theorem checked4 : summarize (row a4) = ⟨2048, true, 0, a4, b102⟩ :=
  certified a4 b102 0 (by decide +kernel)

theorem checked5 : summarize (row a5) = ⟨2048, true, 0, a5, b101⟩ :=
  certified a5 b101 0 (by decide +kernel)

theorem checked6 : summarize (row a6) = ⟨2048, true, 0, a6, b100⟩ :=
  certified a6 b100 0 (by decide +kernel)

theorem checked7 : summarize (row a7) = ⟨2048, true, 3786712, a7, b99⟩ :=
  certified a7 b99 3786712 (by decide +kernel)

theorem checked8 : summarize (row a8) = ⟨2048, true, 0, a8, b98⟩ :=
  certified a8 b98 0 (by decide +kernel)

theorem checked9 : summarize (row a9) = ⟨2048, true, 108, a9, b97⟩ :=
  certified a9 b97 108 (by decide +kernel)

end InputRows
