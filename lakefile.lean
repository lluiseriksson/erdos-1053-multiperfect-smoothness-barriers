import Lake
open Lake DSL

package erdos_1053_multiperfect_smoothness_barriers where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib Erdos1053Multiperfect where
  srcDir := "lean"
