module

public import Overlap.Batch060

@[expose] public section
noncomputable section
namespace InputRows
open Coefficients
set_option maxHeartbeats 1000000000
set_option Elab.async false
set_option maxRecDepth 12000

theorem checked70 : summarize (row a70) = ⟨2048, true, 9921284057555887498, a70, b36⟩ :=
  certified a70 b36 9921284057555887498 (by decide +kernel)

theorem checked71 : summarize (row a71) = ⟨2048, true, 8292327293780405971, a71, b35⟩ :=
  certified a71 b35 8292327293780405971 (by decide +kernel)

theorem checked72 : summarize (row a72) = ⟨2048, true, 8900430963148789487, a72, b34⟩ :=
  certified a72 b34 8900430963148789487 (by decide +kernel)

theorem checked73 : summarize (row a73) = ⟨2048, true, 9084221305796467002, a73, b33⟩ :=
  certified a73 b33 9084221305796467002 (by decide +kernel)

theorem checked74 : summarize (row a74) = ⟨2048, true, 6864925302909658377, a74, b32⟩ :=
  certified a74 b32 6864925302909658377 (by decide +kernel)

theorem checked75 : summarize (row a75) = ⟨2048, true, 9753499317448417226, a75, b31⟩ :=
  certified a75 b31 9753499317448417226 (by decide +kernel)

theorem checked76 : summarize (row a76) = ⟨2048, true, 18098007440264549961, a76, b30⟩ :=
  certified a76 b30 18098007440264549961 (by decide +kernel)

theorem checked77 : summarize (row a77) = ⟨2048, true, 15618711220232284355, a77, b29⟩ :=
  certified a77 b29 15618711220232284355 (by decide +kernel)

theorem checked78 : summarize (row a78) = ⟨2048, true, 9293237125818318249, a78, b28⟩ :=
  certified a78 b28 9293237125818318249 (by decide +kernel)

theorem checked79 : summarize (row a79) = ⟨2048, true, 2648258195542061925, a79, b27⟩ :=
  certified a79 b27 2648258195542061925 (by decide +kernel)

end InputRows
