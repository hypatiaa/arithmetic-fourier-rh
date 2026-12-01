# Rotated energy at finite cutoffs

The dense scan at modulus one compared the rotated energy at each numerical zero height with a grid of heights in the same gap. For zeros 2 through 33, 27 of 32 exceeded their gap median at cutoff 100,000,000. The mean percentile was 0.76. At cutoff 100,000 it was 0.52. These figures use numerical zero ordinates and floating-point evaluation.

A separate preregistered comparison matched high zeros with off-zero controls of comparable shifted zeta magnitude. At cutoff 100,000,000, 470 of 619 zeros had matches and only 95 of the 470 exceeded their controls. The preregistered verdict was inconclusive. A subsequent diagnostic found that the controls tended to sit near other zeros with smaller derivatives.

The simple-zero theorem gives a lower bound on a limsup as the cutoff grows. The two finite comparisons illustrate why an energy peak alone cannot identify an exact zero. A separation theorem would also need an upper estimate away from zero heights.

Source studies: the November 23 dense scan and November 24 matched-control study by the skeleton seat. The Lean statement is in [R5SimpleZeroResonance.lean](https://github.com/hypatiaa/FVLT/blob/8370e7a4e1fb87caf50404b767b7d9af6c3eec19/Lean/projects/energy-extensions/R5SimpleZeroResonance.lean#L1581).
