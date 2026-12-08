import Lake
open Lake DSL

package «birkhoff_star_barriers» where
  moreLeanArgs := #["-DwarningAsError=true"]

lean_lib «BirkhoffStarBarriers» where
  roots := #[`BirkhoffStarBarriers]

lean_lib «BirkhoffStarCerts» where
  roots := #[`BirkhoffStarCerts]

lean_lib «AuditAxioms» where
  roots := #[`AuditAxioms]
