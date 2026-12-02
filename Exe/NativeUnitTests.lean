import UnitTest

/-- Importing the unit suite also executes its native module initializers. -/
def main : IO UInt32 := do
  if (← IO.getEnv "LEAN_ABORT_ON_NONLINEAR") != some "1" then
    IO.eprintln "Run with LEAN_ABORT_ON_NONLINEAR=1 to check native context ownership"
    return 1
  if DominanceAnalysis.testDomAfterFirstOpErasure != "ok" then
    IO.eprintln DominanceAnalysis.testDomAfterFirstOpErasure
    return 1
  if !RewriteScheduling.passed then
    IO.eprintln "Native rewrite-scheduling checks failed"
    return 1
  IO.println "Native unit initialization, cached-dominance erasure, and rewrite scheduling passed"
  return 0
