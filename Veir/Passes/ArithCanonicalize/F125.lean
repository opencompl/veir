import Veir.Passes.ArithCanonicalize.ExtremaSupport
import Veir.Passes.ArithCanonicalize.SelectSupport

/-! Pinned minsi(x, signed maximum) fold. -/
namespace Veir.ArithCanonicalize.F125

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
open Veir.ArithCanonicalize.SelectSupport
open Veir.ArithCanonicalize.ExtremaSupport

def pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value ty
      let c ← MatchProg.operation (.arith .constant) #[] #[ty]
      MatchProg.matchNative (ty, c.properties) (fun (ty, p) =>
        p.intAttr?.any (fun attr =>
          (attr.type : TypeAttr) == ty &&
            (BitVec.ofInt attr.type.bitwidth attr.value) ==
              BitVec.intMin attr.type.bitwidth))
      let _ ← MatchProg.root (.arith .minsi) #[x, c.res[0]!] #[ty]
      return c.res[0]!)
    pure
    (fun result => result)

theorem valid : Pattern.Valid pattern := by
  simp only [pattern]
  provePuddleValid
  rintro ⟨w, s⟩ x hx cp cv _ hc p v _ hv hguard
  obtain ⟨x, rfl⟩ := RuntimeValue.Conforms.integerType.mp hx
  obtain ⟨cp, rfl, rfl⟩ := (constant_iff_exists _ _ _).mp hc
  obtain rfl := (minsi_iff _ _ _ _).mp hv
  simp only [ArithConstantProperties.intAttr?, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hguard
  obtain ⟨hty, hbits⟩ := hguard
  have htype : cp.type = IntegerType.mk w s := by grind
  rw [htype] at hbits
  simpa only [hbits] using minsi_bottom x

end Veir.ArithCanonicalize.F125
