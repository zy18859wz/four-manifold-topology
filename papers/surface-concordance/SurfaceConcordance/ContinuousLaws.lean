import SurfaceConcordance.ContinuousObstruction
import SurfaceConcordance.GenericConcat
import SurfaceConcordance.ConcatLocal
noncomputable section
namespace SurfaceConcordance.Geometric
open scoped Manifold ContDiff
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    {f g k : C(S,X)} [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [CompactSpace S] [PathConnectedSpace E]
    (A : Track f g) (B : Track g k) (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    (F G : C(S,E)) (hf : (p : E → X) ∘ F = f) (hg : (p : E → X) ∘ G = g)
    (fi : Function.Injective f) (gi : Function.Injective g) (ki : Function.Injective k)

def qWith (L : C(S × I,E)) (hL : ∀ w, p (L w) = (A.map w).1) (a : Generic A) :
    ObstructionVector (pointedSubgroup p v) := by
  letI := covered_hausdorff hp
  letI := different_lc A L fi gi a
  exact SpatialCount.qGeneric p v A.map L hL hp

theorem qLift_using (L : C(S × I,E)) (eq : A.liftFrom p hp F hf = L)
    (hL : ∀ w, p (L w) = (A.map w).1) (a : Generic A) :
    qLift A p v hp F hf fi gi a = qWith A p v hp fi gi L hL a := by subst L; rfl

theorem qLift_concat (a : Generic A) (b : Generic B) (matchLift : A.terminalLift p hp F hf = G) :
    qLift (Concat.concat A B) p v hp F hf fi ki (a.concat b gi) =
      qLift A p v hp F hf fi gi a + qLift B p v hp G hg gi ki b := by
  let L := A.liftFrom p hp F hf
  let R := B.liftFrom p hp G hg
  let hL := A.liftFrom_projects p hp F hf
  let hR := B.liftFrom_projects p hp G hg
  let j := fun s => (DFunLike.congr_fun matchLift s).trans (B.liftFrom_start p hp G hg s).symm
  rw [qLift_using (Concat.concat A B) p v hp F hf fi ki (Concat.paste L R j)
    (Track.liftFrom_concat p hp hf hg A B matchLift) (Concat.pasted_lift A B p L R hL hR j)]
  letI := covered_hausdorff hp
  letI := different_lc A L fi gi a
  letI := different_lc B R gi ki b
  exact Concat.additivity A B L R j gi p v hp hL hR

theorem qLift_reversed (a : Generic A) (matchLift : A.terminalLift p hp F hf = G) :
    qLift A.reversed p v hp G hg gi fi a.reversed = qLift A p v hp F hf fi gi a := by
  let L := A.liftFrom p hp F hf
  let hL := A.liftFrom_projects p hp F hf
  rw [qLift_using A.reversed p v hp G hg gi fi (L.comp (Track.flipMap S))
    (Track.liftFrom_reverse_of_eq p hp hf hg A matchLift) (A.reversed_lifts p L hL)]
  letI := covered_hausdorff hp
  letI := different_lc A L fi gi a
  letI : Finite (CircleCount.Crossed A.map (pointedSubgroup p v) (A.spatialLabel p v L hL)) :=
    SpatialCount.finite_crossed p v A.map L hL hp
  letI := A.reversed_finite p v L hL
  exact A.reversed_genericVector p v L hL

variable [SecondCountableTopology S] [SecondCountableTopology X]
  (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)
  (sk : ContMDiff (𝓡 2) (𝓡 4) ∞ k)

/-- Lemma 2.6(1) for all continuous tracks in the same pointed cover. -/
theorem continuousQLift_concat (matchLift : A.terminalLift p hp F hf = G) :
    continuousQLift (Concat.concat A B) p v hp F hf fi ki sf sk =
      continuousQLift A p v hp F hf fi gi sf sg + continuousQLift B p v hp G hg gi ki sg sk := by
  obtain ⟨A',hA,a⟩ := exists_generic A fi gi sf sg
  obtain ⟨B',hB,b⟩ := exists_generic B gi ki sg sk
  rw [continuousQLift_eq_of_representative _ _ _ _ _ _ _ _ _ _ _ (hA.concat hB) (a.concat b gi),
    continuousQLift_eq_of_representative _ _ _ _ _ _ _ _ _ _ _ hA a,
    continuousQLift_eq_of_representative _ _ _ _ _ _ _ _ _ _ _ hB b]
  exact qLift_concat A' B' p v hp F G hf hg fi gi ki a b ((hA.terminalLift_eq p hp F hf).symm.trans matchLift)

/-- Lemma 2.6(2) for all continuous tracks, starting the reverse at the
terminal lift of the original track. -/
theorem continuousQLift_reversed (matchLift : A.terminalLift p hp F hf = G) :
    continuousQLift A.reversed p v hp G hg gi fi sg sf = continuousQLift A p v hp F hf fi gi sf sg := by
  obtain ⟨A',hA,a⟩ := exists_generic A fi gi sf sg
  rw [continuousQLift_eq_of_representative _ _ _ _ _ _ _ _ _ _ _ hA.reverse a.reversed,
    continuousQLift_eq_of_representative _ _ _ _ _ _ _ _ _ _ _ hA a]
  exact qLift_reversed A' p v hp F G hf hg fi gi a ((hA.terminalLift_eq p hp F hf).symm.trans matchLift)

theorem relEnds_level : RelEnds A (A.deform 1) := by
  refine ⟨A.deform,A.continuous_interpolate,?_,rfl⟩
  cases h₁ : A.deform 0; cases h₂ : A
  have e := A.deform_zero
  rw [h₁,h₂] at e
  rw [Track.mk.injEq]
  exact ContinuousMap.ext e

/-- Lemma 2.6(3). The terminal track has spatial map that of A and clock t. -/
theorem continuousQLift_level : continuousQLift A p v hp F hf fi gi sf sg =
    continuousQLift (A.deform 1) p v hp F hf fi gi sf sg :=
  continuousQLift_relEnds A p v hp F hf fi gi sf sg _ (relEnds_level A)
end SurfaceConcordance.Geometric
