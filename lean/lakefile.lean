import Lake
open Lake DSL

package «erdos791-fourier-bochner» where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib «Erdos791FourierBochner» where
  roots := #[`Erdos791FourierBochner]
