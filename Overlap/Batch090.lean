module

public import Overlap.Batch080

@[expose] public section
noncomputable section
namespace InputRows
open Coefficients
set_option maxHeartbeats 1000000000
set_option Elab.async false
set_option maxRecDepth 12000

theorem checked90 : summarize (row a90) = ⟨2048, true, 16742153163741835500, a90, b16⟩ :=
  certified a90 b16 16742153163741835500 (by decide +kernel)

theorem checked91 : summarize (row a91) = ⟨2048, true, 18119099572771513677, a91, b15⟩ :=
  certified a91 b15 18119099572771513677 (by decide +kernel)

theorem checked92 : summarize (row a92) = ⟨2048, true, 9739864307194720032, a92, b14⟩ :=
  certified a92 b14 9739864307194720032 (by decide +kernel)

theorem checked93 : summarize (row a93) = ⟨2048, true, 11266376579843826316, a93, b13⟩ :=
  certified a93 b13 11266376579843826316 (by decide +kernel)

theorem checked94 : summarize (row a94) = ⟨2048, true, 4121052138151018374, a94, b12⟩ :=
  certified a94 b12 4121052138151018374 (by decide +kernel)

theorem checked95 : summarize (row a95) = ⟨2048, true, 287238840396483525, a95, b11⟩ :=
  certified a95 b11 287238840396483525 (by decide +kernel)

theorem checked96 : summarize (row a96) = ⟨2048, true, 517724, a96, b10⟩ :=
  certified a96 b10 517724 (by decide +kernel)

theorem checked97 : summarize (row a97) = ⟨2048, true, 128, a97, b9⟩ :=
  certified a97 b9 128 (by decide +kernel)

theorem checked98 : summarize (row a98) = ⟨2048, true, 1363, a98, b8⟩ :=
  certified a98 b8 1363 (by decide +kernel)

theorem checked99 : summarize (row a99) = ⟨2048, true, 3666041, a99, b7⟩ :=
  certified a99 b7 3666041 (by decide +kernel)

end InputRows
