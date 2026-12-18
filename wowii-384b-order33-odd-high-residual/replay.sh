#!/bin/sh
set -eu
b37="$(cd "$b37" && pwd)"
b36="$(cd "$b36" && pwd)"
b35="$(cd "$b35" && pwd)"
b34="$(cd "$b34" && pwd)"
b33="$(cd "$b33" && pwd)"
res33="$(cd "$res33" && pwd)"
even33="$(cd "$even33" && pwd)"
sha256sum -c SHA256SUMS
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
cat Order33T31Close.part1 Order33T31Close.part2 Order33T31Close.part3 Order33T31Close.part4 Order33T31Close.part5 Order33T31Close.part6 > "$D/Order33T31Close.lean"
cat OddTripleCanonicalExclusion.part1.lean OddTripleCanonicalExclusion.part2.lean > "$D/OddTripleCanonicalExclusion.lean"
cat OddOrder33PairedExclusion.part1.lean OddOrder33PairedExclusion.part2.lean OddOrder33PairedExclusion.part3.lean > "$D/OddOrder33PairedExclusion.lean"
cat OddOrder33RepeatedBReduction.part1.lean OddOrder33RepeatedBReduction.part2.lean > "$D/OddOrder33RepeatedBReduction.lean"
cat OddAOnlyFinal.part1.lean OddAOnlyFinal.part2.lean > "$D/OddAOnlyFinal.lean"
cat OddT33BothClean.part1.lean OddT33BothClean.part2.lean > "$D/OddT33BothClean.lean"
cat OddTwoOrdinaryOverlapExclusion.part1.lean OddTwoOrdinaryOverlapExclusion.part2.lean > "$D/OddTwoOrdinaryOverlapExclusion.lean"
cat OddOrdinaryCaseClosed.part1.lean OddOrdinaryCaseClosed.part2.lean > "$D/OddOrdinaryCaseClosed.lean"
cat OddSingleD4MixedReduction.part1.lean OddSingleD4MixedReduction.part2.lean > "$D/OddSingleD4MixedReduction.lean"
cat OddDegreeFourReachableOne.part1.lean OddDegreeFourReachableOne.part2.lean OddDegreeFourReachableOne.part3.lean OddDegreeFourReachableOne.part4.lean > "$D/OddDegreeFourReachableOne.lean"
cat OddSingleD4TriangleRefinedFresh.part1.lean OddSingleD4TriangleRefinedFresh.part2.lean OddSingleD4TriangleRefinedFresh.part3.lean OddSingleD4TriangleRefinedFresh.part4.lean | sed '$d' > "$D/OddSingleD4TriangleRefinedFresh.lean"
cat OddSingleD4TriangleRefinedFresh.suffix.lean >> "$D/OddSingleD4TriangleRefinedFresh.lean"
cat OddT33BothCleanSmallFourEdges.part1.lean OddT33BothCleanSmallFourEdges.part2.lean OddT33BothCleanSmallFourEdges.part3.lean > "$D/OddT33BothCleanSmallFourEdges.lean"
cat "$D/OddDegreeFourReachableOne.lean" > "$D/OddD4ActualMobileCapLevels.lean"
printf '\n' >> "$D/OddD4ActualMobileCapLevels.lean"
cat OddD4ActualMobileCapLevels.suffix.lean >> "$D/OddD4ActualMobileCapLevels.lean"
cat OddT33BothCleanSmallFourEdges.part1.lean OddT33BothCleanSmallFiveEdges.part2.lean OddT33BothCleanSmallFiveEdges.part3.lean OddT33BothCleanSmallFiveEdges.part4.lean OddT33BothCleanSmallFiveEdges.part5.lean > "$D/OddT33BothCleanSmallFiveEdges.lean"
cp CanonicalDegreeThreeRanks33.lean OddSplitForcesFragile.lean OddFragileBudget.lean OddT33CleanBranching.lean OddAOnlyFrame.lean OddAOnlyOrdinaryCases.lean OddAOnlyTiedCases.lean OddAOnlySingleTie.lean OddAOnlySingleTieAllLarge.lean OddAOnlyReduction.lean OddOrder33SupportGeometry.lean OddT33FragileCap.lean OddOrdinaryFreshBound.lean OddOrdinaryTwoFreshBound.lean OddTwoIdenticalRows.lean OddLowRetargetBlocker.lean OddT33SplitThreeBranching.lean OddT33SplitFourBranching.lean OddOrdinaryRetainedMark.lean OddOneOrdinaryExclusion.lean OddOneLargeOrdinaryExclusion.lean OddTwoOrdinaryDifferentMarks.lean OddT33CleanSmallTwoEdges.lean OddSingleD4FreshBound.lean MODULE_SHA256SUMS "$D/"
(cd "$D" && sha256sum -c MODULE_SHA256SUMS)
lp="$(cd "$b37" && lake env printenv LEAN_PATH)"
lean_bin="$(cd "$b37" && lake env which lean)"
for mod in CanonicalDegreeThreeRanks33 Order33T31Close OddSplitForcesFragile OddFragileBudget OddTripleCanonicalExclusion OddOrder33PairedExclusion OddOrder33RepeatedBReduction OddT33CleanBranching OddAOnlyFrame OddAOnlyOrdinaryCases OddAOnlyTiedCases OddAOnlySingleTie OddAOnlySingleTieAllLarge OddAOnlyReduction OddAOnlyFinal OddOrder33SupportGeometry OddT33BothClean OddT33FragileCap OddOrdinaryFreshBound OddOrdinaryTwoFreshBound OddTwoIdenticalRows OddLowRetargetBlocker OddT33SplitThreeBranching OddT33SplitFourBranching OddOrdinaryRetainedMark OddOneOrdinaryExclusion OddOneLargeOrdinaryExclusion OddTwoOrdinaryDifferentMarks OddTwoOrdinaryOverlapExclusion OddOrdinaryCaseClosed OddT33CleanSmallTwoEdges OddSingleD4FreshBound OddSingleD4MixedReduction OddDegreeFourReachableOne OddSingleD4TriangleRefinedFresh OddT33BothCleanSmallFourEdges OddD4ActualMobileCapLevels OddT33BothCleanSmallFiveEdges; do
  LEAN_PATH="$D:$even33:$res33:$b33:$b34:$b35:$b36:$b37:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$mod.olean" "$D/$mod.lean"
done
