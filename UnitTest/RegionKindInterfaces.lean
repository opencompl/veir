import Veir.Interfaces.RegionKindInterfaces
import UnitTest.Helpers

open Veir
open Veir.Input

private def firstRegion (parsed : ParsedSource)
    (hcount : 0 < parsed.op.getNumRegions parsed.ctx.raw parsed.opIn := by native_decide) :
    {region : RegionPtr // region.InBounds parsed.ctx.raw} :=
  ⟨parsed.op.getRegion parsed.ctx.raw 0 parsed.opIn hcount, by grind⟩

private def emptyRegion := parseFixture r#""test.test"() ({}) : () -> ()"#

private def oneBlockRegion := parseFixture r#""test.test"() ({
  "test.test"() : () -> ()
}) : () -> ()"#

/- A `test` operation declares all its regions to be graph regions. -/
#guard (firstRegion emptyRegion).val.getRegionKind emptyRegion.ctx == .Graph
#guard (firstRegion oneBlockRegion).val.getRegionKind oneBlockRegion.ctx == .Graph

/- Only a single-block graph region disables SSA dominance. -/
#guard (firstRegion emptyRegion).val.hasSSADominance emptyRegion.ctx
#guard !(firstRegion oneBlockRegion).val.hasSSADominance oneBlockRegion.ctx

/- An `hw.module` body is a graph region, as in CIRCT. -/
private def hwModule := parseFixture r#""hw.module"() <{module_type = !hw.modty<input clk : i1, output q : i1>, parameters = [], per_port_attrs = [], sym_name = "m"}> ({
^bb0(%clk: i1):
  "hw.output"(%clk) : (i1) -> ()
}) : () -> ()"#

#guard (firstRegion hwModule).val.getRegionKind hwModule.ctx == .Graph
#guard !(firstRegion hwModule).val.hasSSADominance hwModule.ctx

/- Ordinary function bodies remain SSACFG regions. -/
private def funcBody := parseFixture r#""func.func"() <{function_type = () -> (), sym_name = "f"}> ({
^bb0():
  "func.return"() : () -> ()
}) : () -> ()"#

#guard (firstRegion funcBody).val.getRegionKind funcBody.ctx == .SSACFG
#guard (firstRegion funcBody).val.hasSSADominance funcBody.ctx
