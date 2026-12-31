import Lake
open Lake DSL

package teorema_3935_tresmenos where
  leanOptions := #[]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib Teorema3935TresMenos where
  roots := #[`Teorema3935TresMenos]

lean_lib Teorema3935TresMenosVerificado where
  roots := #[`Teorema3935TresMenosVerificado]
