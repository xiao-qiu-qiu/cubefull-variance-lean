import CubicSolution

open Lean

set_option pp.proofs false
set_option pp.funBinderTypes true
set_option pp.fullNames true
set_option maxHeartbeats 0

#check Chan.Cubic.solution
#print axioms Chan.Cubic.solution
#check Chan.Cubic.critical
#print axioms Chan.Cubic.critical
#check Chan.Cubic.constants
#print axioms Chan.Cubic.constants
#check Chan.Cubic.integrability
#print axioms Chan.Cubic.integrability

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules : Array Name := #[
    `ChanDefs,
    `TransExp,
    `CubicDivisors,
    `TransGaussianTail,
    `CubicBV,
    `ChanBlockOps,
    `CubicDefs,
    `ChanNative,
    `ChanDiagKernel,
    `ChanEnergy,
    `ChanArithmetic,
    `ChanSpacingSum,
    `ChanFourierWeight,
    `ChanFourierSeries,
    `ChanMaxCov,
    `TransKLKernel,
    `TransFresnelCells,
    `TransFresnelIntegral,
    `ChanBlockProfile,
    `ChanBlockWindow,
    `CubicDrift,
    `CubicCount,
    `CubicCut,
    `CubicSmallDefs,
    `CubicSieve,
    `CubicRatios,
    `CubicDiagKernel,
    `ChanContinuous,
    `ChanFourierApprox,
    `ChanMaxBlock,
    `TransKLSum,
    `CubicPhase,
    `ChanBlockRatio,
    `CubicShiftLimit,
    `CubicNear,
    `CubicSmallScale,
    `CubicDiagGrid,
    `TransMellin,
    `CubicEnergy,
    `ChanMaxMass,
    `TransKL,
    `CubicKernel,
    `CubicFirst,
    `CubicLogSum,
    `ChanBlock,
    `CubicCrossScale,
    `CubicSmallMean,
    `CubicDiagDivisors,
    `TransZeta,
    `CubicVdC,
    `CubicMass,
    `CubicCurve,
    `CubicMomentDefs,
    `CubicSqrtFejer,
    `CubicPulse,
    `CubicLogIntegral,
    `CubicThird,
    `CubicParseval,
    `CubicArc,
    `CubicCross,
    `CubicSmallPairs,
    `CubicDiagonal,
    `CubicContDensity,
    `CubicRadicalPhase,
    `CubicVdCLog,
    `CubicSample,
    `CubicCoordinate,
    `CubicSpacing,
    `CubicEightDefs,
    `CubicProduct,
    `CubicPrice,
    `CubicGram,
    `CubicSqrtWave,
    `CubicRecover,
    `CubicSupport,
    `CubicSmallRemainder,
    `CubicSmallTotal,
    `CubicContDilation,
    `CubicRadicalSum,
    `CubicLow,
    `CubicHarmonic,
    `CubicRay,
    `CubicMeanSquare,
    `CubicTwistCompletion,
    `CubicLocalAvg,
    `CubicGramCoeff,
    `CubicMixed,
    `CubicGramClip,
    `CubicGramRow,
    `CubicPartition,
    `CubicRegular,
    `CubicRowExpansion,
    `CubicSpectral,
    `CubicSmallFourier,
    `CubicContTail,
    `CubicModes,
    `CubicSqrtMoment,
    `CubicFixedTwist,
    `CubicRadical,
    `CubicLevelBlocks,
    `CubicLogSpacing,
    `CubicLocalMass,
    `CubicMoments,
    `CubicScale,
    `CubicGramMoment,
    `CubicObservation,
    `CubicRows,
    `CubicContinuous,
    `CubicStationary,
    `CubicSqrtSpacing,
    `CubicRadicalAbel,
    `CubicPolyDefs,
    `CubicLogRoot,
    `CubicDirMoment,
    `CubicTransfer,
    `CubicSize,
    `CubicBand,
    `CubicLocalSetup,
    `CubicRadicalKernel,
    `CubicAggregate,
    `CubicShortEighth,
    `CubicAxisRaw,
    `CubicShortBounds,
    `CubicPath,
    `CubicCore,
    `CubicRaw,
    `CubicLocalWeight,
    `CubicLocalCurve,
    `CubicRadicalQuad,
    `CubicLogCurve,
    `CubicAxisBounds,
    `CubicDiagTail,
    `CubicMinor,
    `CubicCover,
    `CubicCost,
    `CubicLocalPoint,
    `CubicRadicalFourth,
    `CubicAllMoments,
    `CubicZero,
    `CubicLocalError,
    `CubicLocalAmplitude,
    `CubicSpectrumBound,
    `CubicLocalTaylor,
    `CubicSieved,
    `CubicLocalRows,
    `CubicRest,
    `CubicLocalFourth,
    `CubicComplete,
    `CubicLocalRadical,
    `CubicApprox,
    `CubicMain,
    `CubicCompare,
    `CubicLocalLaw,
    `CubicRescale,
    `CubicPrimitive,
    `CubicLaw,
    `CubicConstants,
    `CubicSolution]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless modules.contains mod do continue
    count := count + 1
    for info in data.constants do
      if let .axiomInfo _ := info then throwError "Postulate {info.name}"
      let deps ← collectAxioms info.name
      for ax in deps do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
        found := found.insert ax
      logInfo m!"Declaration {mod} {info.name} {deps}"
      decls := decls + 1
      if info.isTheorem then proofs := proofs + 1
    logInfo m!"Audited {mod} ({data.constants.size} declarations)"
  unless count == modules.size do throwError "Missing local modules"
  logInfo m!"{count} modules, {decls} declarations, {proofs} theorems"
  logInfo m!"Axiom union {found.toList}"
  for name in [``Chan.Cubic.solution, ``Chan.Cubic.critical, ``Chan.Cubic.constants, ``Chan.Cubic.integrability] do
    let some (.thmInfo info) := env.find? name | throwError "Missing theorem {name}"
    unless info.levelParams.isEmpty do throwError "Universe parameters on {name}"
    let used := info.type.getUsedConstants
    for c in used do
      let some idx := env.getModuleIdxFor? c | throwError "Unknown constant {c}"
      let mod := env.header.moduleNames[idx.toNat]!
      unless #[`Init, `Lean, `Std, `Mathlib].any (·.isPrefixOf mod) do
        throwError "{name} mentions {c} from {mod} in its statement"
    logInfo m!"Native type {name} ({used.size} constants) {used.toList}"
