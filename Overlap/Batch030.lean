module

public import Overlap.Batch020

@[expose] public section
noncomputable section
namespace InputRows
open Coefficients
set_option maxHeartbeats 1000000000
set_option Elab.async false
set_option maxRecDepth 12000

theorem checked30 : summarize (row a30) = ⟨2048, true, 18098007440226805540, a30, b76⟩ :=
  certified a30 b76 18098007440226805540 (by decide +kernel)

theorem checked31 : summarize (row a31) = ⟨2048, true, 9753499317478778051, a31, b75⟩ :=
  certified a31 b75 9753499317478778051 (by decide +kernel)

theorem checked32 : summarize (row a32) = ⟨2048, true, 6864925302934821553, a32, b74⟩ :=
  certified a32 b74 6864925302934821553 (by decide +kernel)

theorem checked33 : summarize (row a33) = ⟨2048, true, 9084221305917564003, a33, b73⟩ :=
  certified a33 b73 9084221305917564003 (by decide +kernel)

theorem checked34 : summarize (row a34) = ⟨2048, true, 8854897431425446670, a34, b72⟩ :=
  certified a34 b72 8854897431425446670 (by decide +kernel)

theorem checked35 : summarize (row a35) = ⟨2048, true, 8337860825362037337, a35, b71⟩ :=
  certified a35 b71 8337860825362037337 (by decide +kernel)

theorem checked36 : summarize (row a36) = ⟨2048, true, 9921271198338922094, a36, b70⟩ :=
  certified a36 b70 9921271198338922094 (by decide +kernel)

theorem checked37 : summarize (row a37) = ⟨2048, true, 14892888816797548669, a37, b69⟩ :=
  certified a37 b69 14892888816797548669 (by decide +kernel)

theorem checked38 : summarize (row a38) = ⟨2048, true, 13035970068003261559, a38, b68⟩ :=
  certified a38 b68 13035970068003261559 (by decide +kernel)

theorem checked39 : summarize (row a39) = ⟨2048, true, 13515533919399225139, a39, b67⟩ :=
  certified a39 b67 13515533919399225139 (by decide +kernel)

end InputRows
