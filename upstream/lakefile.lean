import Lake
open Lake DSL

package FermatSources where
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require Cli from "vendor/Cli"
require batteries from "vendor/batteries"
require Qq from "vendor/Qq"
require aesop from "vendor/aesop"
require proofwidgets from "vendor/proofwidgets"
require importGraph from "vendor/importGraph"
require LeanSearchClient from "vendor/LeanSearchClient"
require plausible from "vendor/plausible"
require mathlib from "vendor/mathlib"

lean_lib OAI
