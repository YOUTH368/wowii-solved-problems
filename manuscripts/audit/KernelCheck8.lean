import AuditExtensions
import Lean
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods : Array String := #["AuditExtensions", "HyperBudget", "HyperCancellation", "HyperConsequences", "HyperCube", "HyperCycles", "HyperForce", "HyperIsolates", "HyperMain", "HyperPadding", "HyperParts", "HyperPaths", "HyperPatterns", "HyperStrict", "HyperTable", "HyperTrades", "HyperWeights", "PNTAsymptotics", "PNTBasic", "PNTConsequences", "PNTDefs", "PNTFourier", "PNTSmoothExistence", "PNTSobolev", "PNTSupport", "PNTWiener", "Positive", "REGSCaterpillarTwins", "RegsHyperSwitch", "TreesCoefficients", "TreesExtremal", "TreesLimits", "TreesLower", "TreesPrimes", "TreesReal", "TreesRuzsa", "TreesStructure", "TreesUpper", "VarianceEndpoint", "VarianceFill", "VarianceGamma", "VarianceNumerics", "VariancePolar", "VarianceRadius", "VarianceScalar", "VarianceScale", "VarianceThreshold"]
  for name in mods do
    let some idx := env.header.moduleNames.findIdx? (· == name.toName) | throwError "missing module {name}"
    let mut count : Nat := 0
    for c in env.header.moduleData[idx]!.constants do
      if let .axiomInfo _ := c then throwError "axiom declaration {c.name}"
      if let .thmInfo _ := c then
        let axs ← collectAxioms c.name
        for ax in axs do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {c.name}"
        count := count + 1
    logInfo m!"PASSED {name} {count}"
