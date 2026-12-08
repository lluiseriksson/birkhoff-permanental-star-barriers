import Lake
open Lake DSL

package «birkhoff_star_barriers» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «BirkhoffStarBarriers» where
  srcDir := "lean"

@[default_target]
lean_lib «BirkhoffStarCerts» where
  srcDir := "lean"

lean_lib «AuditAxioms» where
  srcDir := "lean"
