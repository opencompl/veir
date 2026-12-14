module

import Veir.Passes.InstructionSelection.Proofs.RISCV64.Arithmetic
import Veir.Passes.InstructionSelection.Proofs.RISCV64.BitManipulation
import Veir.Passes.InstructionSelection.Proofs.RISCV64.Bitwise
import Veir.Passes.InstructionSelection.Proofs.RISCV64.Casts
import Veir.Passes.InstructionSelection.Proofs.RISCV64.Comparisons
import Veir.Passes.InstructionSelection.Proofs.RISCV64.Constants
import Veir.Passes.InstructionSelection.Proofs.RISCV64.GMIRFoldedLoads
import Veir.Passes.InstructionSelection.Proofs.RISCV64.GMIRLoads
import Veir.Passes.InstructionSelection.Proofs.RISCV64.Loads
import Veir.Passes.InstructionSelection.Proofs.RISCV64.Memory
import Veir.Passes.InstructionSelection.Proofs.RISCV64.Rotates
import Veir.Passes.InstructionSelection.Proofs.RISCV64.Selects
import Veir.Passes.InstructionSelection.Proofs.RISCV64.Shifts
import Veir.Passes.InstructionSelection.Proofs.RISCV64.StorePatterns

/-!
# Correctness of the RISC-V 64-bit instruction-selection patterns

`Puddle.CTree.Pattern.Valid` proofs for the Puddle patterns of `isel-riscv64`
(`Veir.Passes.InstructionSelection.RISCV64`), one submodule per family of operations. A pattern
that is built from a parameter is proven at every instantiation the pass uses.

| Module | Patterns | Theorems |
| --- | --- | ---: |
| `Arithmetic` | `add`, `sub`, `mul`, `div`, `rem`, their word and immediate forms | 19 |
| `Bitwise` | `and`, `or`, `xor`, their immediate and inverted forms | 14 |
| `Shifts` | `shl`, `lshr`, `ashr`, their word and immediate forms | 14 |
| `Rotates` | `rotl`, `rotr`, funnel shifts | 14 |
| `BitManipulation` | `ctlz`, `cttz`, `ctpop`, `bswap`, `min`/`max`, `abs`, shift-and-add | 22 |
| `Comparisons` | `icmp` | 21 |
| `Selects` | `select`, `freeze`, fused comparison and select | 9 |
| `Constants` | `constant` | 4 |
| `Casts` | `trunc`, `zext`, `sext`, `anyext`, `sext_inreg`, `ptrtoint`, `inttoptr` | 15 |
| `Loads` | LLVM `load` | 12 |
| `GMIRLoads`, `GMIRFoldedLoads` | `g_load`, `g_sextload`, `g_zextload`, with a folded offset | 12 |
| `StorePatterns` | LLVM `store` | 12 |
| `Memory` | `g_global_value`, lifetime markers | 3 |

The patterns that are not proven yet are `gmirStore_pattern`, `gmirPtrAdd_pattern`,
`gmirPtrAddi_pattern`, `gmirPtrShAdd_pattern`, `gmirSmulh_pattern`, `gmirUmulh_pattern` and
`memIntrinsicCallPattern`. The rewrites of the pass that are not Puddle patterns (`getelementptr`,
split loads and stores, inlined memory intrinsics) have no `Pattern.Valid` statement.
-/
