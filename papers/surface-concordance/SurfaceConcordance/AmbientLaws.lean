import SurfaceConcordance.AmbientContinuous

/-! Lemma 2.6 with all covering data in the original ambient manifold.
The smooth structure is used only in the open spatial target of the tracks. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Topology
open scoped Manifold ContDiff
variable {S X W E : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [TopologicalSpace W] [TopologicalSpace E] {f g k : C(S,X)}
    (i : C(X,W)) (hi : IsEmbedding i) (A : Track f g) (B : Track g k)
    (p : C(E,W)) (v : E) (hp : IsCoveringMap (p : E → W)) (F G : C(S,E))
    (hf : (p : E → W) ∘ F = i.comp f) (hg : (p : E → W) ∘ G = i.comp g)

theorem RelEnds.intoAmbient {A B : Track f g} (h : RelEnds A B) :
    RelEnds (A.intoAmbient i) (B.intoAmbient i) := by
  obtain ⟨T,ct,rfl,rfl⟩ := h
  exact ⟨fun r => (T r).intoAmbient i,(i.continuous.comp ct.fst).prodMk ct.snd,rfl,rfl⟩

theorem ambient_concat :
    (Concat.concat A B).intoAmbient i = Concat.concat (A.intoAmbient i) (B.intoAmbient i) := by
  have eq : ((Concat.concat A B).intoAmbient i).map =
      (Concat.concat (A.intoAmbient i) (B.intoAmbient i)).map := by
    apply ContinuousMap.ext
    intro z
    change (i (Concat.concatMap A B z).1,(Concat.concatMap A B z).2) =
      Concat.concatMap (A.intoAmbient i) (B.intoAmbient i) z
    rcases le_total z.2 Concat.mid with h | h
    · rw [Concat.map_on_low _ _ z h,Concat.map_on_low _ _ z h]; rfl
    · rw [Concat.map_on_high _ _ z h,Concat.map_on_high _ _ z h]; rfl
  cases ha : (Concat.concat A B).intoAmbient i
  cases hb : Concat.concat (A.intoAmbient i) (B.intoAmbient i)
  rw [ha,hb] at eq
  cases eq
  rfl

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [CompactSpace S] [T2Space W] [PathConnectedSpace E]
    (fi : Function.Injective f) (gi : Function.Injective g) (ki : Function.Injective k)

theorem ambient_representative (a : Generic A)
    (T : Track (i.comp f) (i.comp g)) (e : A.intoAmbient i = T)
    (L : C(S × I,E)) (eq : T.liftFrom p hp F hf = L) (hL : ∀ z, p (L z) = (T.map z).1)
    [LocallyConnectedSpace (SpatialCount.Different T.map L)] :
    qLiftInAmbient i hi.injective A p v hp F hf fi gi a = SpatialCount.qGeneric p v T.map L hL hp := by
  subst T L
  rfl

theorem qLiftInAmbient_concat (a : Generic A) (b : Generic B)
    (matchLift : (A.intoAmbient i).terminalLift p hp F hf = G) :
    qLiftInAmbient i hi.injective (Concat.concat A B) p v hp F hf fi ki (a.concat b gi) =
    qLiftInAmbient i hi.injective A p v hp F hf fi gi a +
      qLiftInAmbient i hi.injective B p v hp G hg gi ki b := by
  let T := A.intoAmbient i
  let U := B.intoAmbient i
  let L := T.liftFrom p hp F hf
  let R := U.liftFrom p hp G hg
  let hL := T.liftFrom_projects p hp F hf
  let hR := U.liftFrom_projects p hp G hg
  let j := fun s => (DFunLike.congr_fun matchLift s).trans (U.liftFrom_start p hp G hg s).symm
  letI := covered_hausdorff hp
  letI := ambient_different_lc i hi.injective A L fi gi a
  letI := ambient_different_lc i hi.injective B R gi ki b
  have inj : Function.Injective (i.comp g) := hi.injective.comp gi
  letI := Concat.locallyConnected_concat T U L R j inj
  rw [ambient_representative i hi (Concat.concat A B) p v hp F hf fi ki (a.concat b gi)
    (Concat.concat T U) (ambient_concat i A B) (Concat.paste L R j)
    (Track.liftFrom_concat p hp hf hg T U matchLift) (Concat.pasted_lift T U p L R hL hR j)]
  exact Concat.additivity T U L R j inj p v hp hL hR

theorem qLiftInAmbient_reversed (a : Generic A)
    (matchLift : (A.intoAmbient i).terminalLift p hp F hf = G) :
    qLiftInAmbient i hi.injective A.reversed p v hp G hg gi fi a.reversed =
    qLiftInAmbient i hi.injective A p v hp F hf fi gi a := by
  let T := A.intoAmbient i
  let L := T.liftFrom p hp F hf
  let hL := T.liftFrom_projects p hp F hf
  letI := covered_hausdorff hp
  letI := ambient_different_lc i hi.injective A L fi gi a
  letI : LocallyConnectedSpace (SpatialCount.Different T.reversed.map (L.comp (Track.flipMap S))) :=
    ambient_different_lc i hi.injective A.reversed _ gi fi a.reversed
  rw [ambient_representative i hi A.reversed p v hp G hg gi fi a.reversed T.reversed rfl
    (L.comp (Track.flipMap S)) (Track.liftFrom_reverse_of_eq p hp hf hg T matchLift) (T.reversed_lifts p L hL)]
  letI : Finite (CircleCount.Crossed T.map (pointedSubgroup p v) (T.spatialLabel p v L hL)) :=
    SpatialCount.finite_crossed p v T.map L hL hp
  letI := T.reversed_finite p v L hL
  exact T.reversed_genericVector p v L hL

variable [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [LocallyPathConnectedSpace W] (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
    (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g) (sk : ContMDiff (𝓡 2) (𝓡 4) ∞ k)

theorem continuousQLiftInAmbient_concat (matchLift : (A.intoAmbient i).terminalLift p hp F hf = G) :
    continuousQLiftInAmbient i hi (Concat.concat A B) p v hp F hf fi ki sf sk =
    continuousQLiftInAmbient i hi A p v hp F hf fi gi sf sg +
      continuousQLiftInAmbient i hi B p v hp G hg gi ki sg sk := by
  obtain ⟨A',hA,a⟩ := exists_generic A fi gi sf sg
  obtain ⟨B',hB,b⟩ := exists_generic B gi ki sg sk
  rw [continuousQLiftInAmbient_eq i hi _ p v hp F hf fi ki sf sk _ (hA.concat hB) (a.concat b gi),
    continuousQLiftInAmbient_eq i hi A p v hp F hf fi gi sf sg _ hA a,
    continuousQLiftInAmbient_eq i hi B p v hp G hg gi ki sg sk _ hB b]
  exact qLiftInAmbient_concat i hi A' B' p v hp F G hf hg fi gi ki a b
    (((hA.intoAmbient i).terminalLift_eq p hp F hf).symm.trans matchLift)

theorem continuousQLiftInAmbient_reversed (matchLift : (A.intoAmbient i).terminalLift p hp F hf = G) :
    continuousQLiftInAmbient i hi A.reversed p v hp G hg gi fi sg sf =
    continuousQLiftInAmbient i hi A p v hp F hf fi gi sf sg := by
  obtain ⟨A',hA,a⟩ := exists_generic A fi gi sf sg
  rw [continuousQLiftInAmbient_eq i hi _ p v hp G hg gi fi sg sf _ hA.reverse a.reversed,
    continuousQLiftInAmbient_eq i hi A p v hp F hf fi gi sf sg _ hA a]
  exact qLiftInAmbient_reversed i hi A' p v hp F G hf hg fi gi a
    (((hA.intoAmbient i).terminalLift_eq p hp F hf).symm.trans matchLift)

theorem continuousQLiftInAmbient_level :
    continuousQLiftInAmbient i hi A p v hp F hf fi gi sf sg =
    continuousQLiftInAmbient i hi (A.deform 1) p v hp F hf fi gi sf sg :=
  continuousQLiftInAmbient_relEnds i hi A p v hp F hf fi gi sf sg _ (relEnds_level A)
end SurfaceConcordance.Geometric
