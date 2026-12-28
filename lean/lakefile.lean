import Lake
open Lake DSL

package «proofplane» where
  version := v!"5.0.0"

lean_lib «ProofPlane» where
  roots := #[`ProofPlane]

@[default_target]
lean_exe «proofplane_audit» where
  root := `AuditMain
