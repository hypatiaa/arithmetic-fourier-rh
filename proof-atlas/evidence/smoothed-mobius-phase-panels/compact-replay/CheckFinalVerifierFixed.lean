module
import FirstSampleShortSumFinalize
meta import FirstSampleShortSumFinalize
open FVLT.PhaseAwarePanels.FirstSampleShortSum Enclosure

theorem verifyAcceptedRectangle
  (h : Real.IsNear (∑ n ∈ Finset.Ico 1 691009, component false false n) false 5875442868327698 (10^16) 0 1 ∧
       Real.IsNear (∑ n ∈ Finset.Ico 1 691009, component false true n) false 983657933600666 (10^16) 0 1 ∧
       Real.IsNear (∑ n ∈ Finset.Ico 1 691009, component true false n) false 69114771857970743943 (10^16) 0 1 ∧
       Real.IsNear (∑ n ∈ Finset.Ico 1 691009, component true true n) false 5695581463677182702 (10^16) 0 1) :
  directDisk ∧ reflectedDisk := certifiedPairedShortSumDisks% h
#print axioms verifyAcceptedRectangle
