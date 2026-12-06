import ActualFixedMarkedBranch
import ActualSplitMarkedBranch
import MarkedRingTransport
import MarkedFamilyAssembly
import ActualMarkedTraceChoice

/-! Combine the split and fixed arithmetic branches on the literal original
orbit rings. On a fixed orbit the measure is transported back along the
evaluation equivalence, with its prescribed trace gauge as the image. -/

open Function Matrix MeasureTheory MeasureTheory.Measure NumberField Set
open Liu.TopPlaces Liu.FixedCompletion Liu.FloorHaar Liu.SplitTopPlace Liu.SplitPivotNull
open LiuGluedFactors
open scoped Matrix Valued

namespace Liu.Eq26TopFloor

set_option linter.overlappingInstances false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n d q : ℕ}
  (S : Finset (FinitePlace E)) (stable : ∀ w ∈ S, conjugatePlace w ∈ S)
  (hd : d % 18480 = 9239) (hq : 0 < q) (hq₀ : 18480 ∣ q)
  {b ζ : E} (hb : b^2 = -(d : E)) (hζ : IsPrimitiveRoot ζ q)

local instance (t : PlaceOrbit S stable) : StarRing (orbitCompletion S stable t) :=
  orbitCompletionStarRing (S := S) (stable := stable) t

variable [mOrbit : ∀ t : PlaceOrbit S stable, MeasurableSpace (orbitCompletion S stable t)]
  [∀ t : PlaceOrbit S stable, BorelSpace (orbitCompletion S stable t)]
  [mGram : ∀ t : PlaceOrbit S stable, MeasurableSpace (Matrix (Fin (n+2)) (Fin (n+2)) (orbitCompletion S stable t))ˣ]
  [∀ t : PlaceOrbit S stable, BorelSpace (Matrix (Fin (n+2)) (Fin (n+2)) (orbitCompletion S stable t))ˣ]

/-- A chart law on the marked matrix fibre with the prescribed measurable
structure of its specific place orbit. -/
abbrev OrbitMarkedLaw (t : PlaceOrbit S stable) (B : Matrix (Fin n) (Fin n) (orbitCompletion S stable t)) (N : ℕ) :=
  letI : MeasurableSpace (orbitCompletion S stable t) := mOrbit t
  Measure (topNormFibre (markedFrameGram B) N) → Prop

abbrev OrbitMarkedLocalWitness (t : PlaceOrbit S stable) (B : Matrix (Fin n) (Fin n) (orbitCompletion S stable t))
    (N : ℕ) (z : Fin (n+2) → orbitCompletion S stable t) (law : OrbitMarkedLaw S stable t B N) :=
  letI : MeasurableSpace (orbitCompletion S stable t) := mOrbit t
  letI : MeasurableSpace (Matrix (Fin (n+2)) (Fin (n+2)) (orbitCompletion S stable t))ˣ := mGram t
  MarkedLocalWitness (markedFrameGram B) N z (Fin.succ 0) law

include hd hq hq₀ hb hζ in
/-- One local witness for every actual orbit, with the chart law chosen from
the branch that constructs the measure. The branch proofs explicitly identify
the measures with Liu's split law or the normalized fixed trace law. -/
theorem liu_actualMarked_hlocal (t : PlaceOrbit S stable)
    (B : (Matrix (Fin n) (Fin n) (orbitCompletion S stable t))ˣ) (hB : B.valᴴ = B.val)
    (N : ℕ) (hN : N ≠ 0) (z : Fin (n+2) → orbitCompletion S stable t)
    (hz : z ∈ topNormFibre (markedFrameGram B.val) N) :
    ∃ law : OrbitMarkedLaw S stable t B.val N,
      Nonempty (OrbitMarkedLocalWitness S stable t B.val N z law) := by
  revert B z
  refine Quotient.inductionOn t ?_
  intro w B hB z hz
  let t := orbitOf S stable w
  letI : MeasurableSpace (orbitCompletion S stable t) := mOrbit t
  letI : MeasurableSpace (Matrix (Fin (n+2)) (Fin (n+2)) (orbitCompletion S stable t))ˣ := mGram t
  let J := markedFrameGram B.val
  by_cases hw : conjugatePlace w.val = w.val
  · let K := PlaceField (realPlace w.val)
    let L := PlaceField w.val
    letI : MeasurableSpace K := borel K
    letI : BorelSpace K := ⟨rfl⟩
    letI : MeasurableSpace L := borel L
    letI : BorelSpace L := ⟨rfl⟩
    letI : MeasurableSpace (Matrix (Fin (n+2)) (Fin (n+2)) L)ˣ := borel _
    letI : BorelSpace (Matrix (Fin (n+2)) (Fin (n+2)) L)ˣ := ⟨rfl⟩
    letI := fixedCompletionStarRing w.val hw
    let ξ := fixedCompletionSingle S stable w hw
    have hc : Continuous ξ := fixedCompletionSingle_continuous S stable w hw
    have hci : Continuous ξ.symm := fixedCompletionSingle_inverse_continuous S stable w hw
    have hs (r : orbitCompletion S stable t) : ξ (star r) = star (ξ r) := fixedCompletionSingle_star S stable w hw r
    let C : (Matrix (Fin n) (Fin n) L)ˣ := Units.map ξ.toRingHom.mapMatrix.toMonoidHom B
    have hC : C.valᴴ = C.val := by
      apply Matrix.ext
      intro i j
      have hh : star (B.val j i) = B.val i j := congrFun (congrFun hB i) j
      exact (hs (B.val j i)).symm.trans (congrArg (fun r : orbitCompletion S stable t => ξ r) hh)
    have hJ : markedFrameGram C.val = J.map ξ := (markedFrameGram_map ξ.toRingHom B.val).symm
    let e := ringFibreEquiv ξ hs hc.measurable hci.measurable J N
    have hz' : ξ ∘ z ∈ topNormFibre (markedFrameGram C.val) N := by
      rw [hJ]
      exact (e ⟨z,hz⟩).property
    have hf := liu_actualFixed_markedLocal w.val hw hd hq hq₀ hb hζ C hC N hN (ξ ∘ z) hz'
    dsimp only at hf
    rw [hJ] at hf
    obtain ⟨O,hO,hgood,ρ,hρ,_,hnull,hinv⟩ := hf
    obtain ⟨O₀,hO₀,hgood₀,μ,hμ,hmap,hnull₀,hinv₀⟩ :=
      ringLocalGauge ξ hc hci hs J N z hz (Fin.succ 0) O hO ρ (hσ := hρ) hgood hnull hinv
    exact ⟨(fun x => Measure.map e x = ρ), ⟨O₀,hO₀,hgood₀,μ,hμ,hmap,hnull₀,hinv₀⟩⟩
  · let K := CompletionAt w.val
    letI : MeasurableSpace K := borel K
    letI : BorelSpace K := ⟨rfl⟩
    letI := secondCountable_placeField w.val
    letI := properSpace_placeField w.val
    letI : LocallyCompactSpace K := inferInstance
    let ξ := splitCompletionPair S stable w hw
    let e := actualSplitNormCoordinates ξ
      (splitCompletionPair_continuous S stable w hw).measurable
      (splitCompletionPair_inverse_continuous S stable w hw).measurable
      (splitCompletionPair_star S stable w hw) (markedFrameGramUnit B)
      (markedFrameGram_hermitian B.val hB) N
    obtain ⟨O,hO,hgood,μ,hμ,hchart,hnull,hinv⟩ :=
      liu_actualSplit_markedLocal S stable w hw B hB N hN z hz
    exact ⟨(fun m => Measure.map (Subtype.val ∘ e) m =
      gaugeY (completionIntegerHaar w.val) (Fin.succ 0) (-(N : K))),
      ⟨O,hO,hgood,μ,hμ,hchart,hnull,hinv⟩⟩

include hd hq hq₀ hb hζ in
/-- Use the exceptional scalar in the global field and the actual integral
marked coordinate choice at every place. A single witness family supplies
the local argument to the compact completion floor. -/
theorem liu_gluedMarkedFamily_hlocal
    (B : ∀ t, (Matrix (Fin n) (Fin n) (orbitCompletion S stable t))ˣ) (hB : ∀ t, (B t).valᴴ = (B t).val)
    (π : Eˣ) (N : ℕ) (hN : N ≠ 0)
    (hπ : (π : E) * IsCMField.complexConj E (π : E) = (N : E))
    (τ : ∀ t, orbitCompletion S stable t) (hτ : ∀ t, τ t + star (τ t) = 1) :
    let z := fun t => markedFrameLastVector (n := n) (markedOrbitPi S stable t π) (τ t)
    ∃ laws : ∀ t, OrbitMarkedLaw S stable t (B t).val N,
      Nonempty (∀ t, OrbitMarkedLocalWitness S stable t (B t).val N (z t) (laws t)) := by
  classical
  let z := fun t => markedFrameLastVector (n := n) (markedOrbitPi S stable t π) (τ t)
  have hw (t : PlaceOrbit S stable) := liu_actualMarked_hlocal S stable hd hq hq₀ hb hζ t
    (B t) (hB t) N hN (z t) (markedOrbitLastVector_mem S stable t (B t).val π N hπ (τ t) (hτ t))
  choose laws witnesses using hw
  exact ⟨laws, ⟨fun t => Classical.choice (witnesses t)⟩⟩

#print axioms liu_actualMarked_hlocal
#print axioms liu_gluedMarkedFamily_hlocal

include hd hq hq₀ hb hζ in
/-- The integral marked frame and the joint `hlocal` witness on every
selected finite orbit. The trace-one scalars are produced inside the proof. -/
theorem liu_originalMarked_hlocal
    (B : ∀ t, (Matrix (Fin n) (Fin n) (orbitCompletion S stable t))ˣ) (hB : ∀ t, (B t).valᴴ = (B t).val)
    (π : Eˣ) (N : ℕ) (hN : N ≠ 0)
    (hπ : (π : E) * IsCMField.complexConj E (π : E) = (N : E)) :
    ∃ (τ : ∀ t, orbitCompletion S stable t),
      (∀ t, τ t ∈ orbitIntegerRing S stable t ∧ τ t + star (τ t) = 1) ∧
      let z := fun t => markedFrameLastVector (n := n) (markedOrbitPi S stable t π) (τ t)
      ∃ laws : ∀ t, OrbitMarkedLaw S stable t (B t).val N,
        Nonempty (∀ t, OrbitMarkedLocalWitness S stable t (B t).val N (z t) (laws t)) := by
  obtain ⟨τ,hτ⟩ := actualOrbit_traceOneFamily S stable hd hq hq₀ hb hζ
  exact ⟨τ,hτ,liu_gluedMarkedFamily_hlocal S stable hd hq hq₀ hb hζ B hB π N hN hπ τ
    (fun t => (hτ t).2)⟩

#print axioms liu_originalMarked_hlocal

end

end Liu.Eq26TopFloor
