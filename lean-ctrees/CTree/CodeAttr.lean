-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

module

public import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Meta.Tactic.Simp.Attr

/-- Lemmas that push `CTree.Code.den` through each construct of a program. -/
register_simp_attr code_den
