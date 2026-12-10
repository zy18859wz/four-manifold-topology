import PhysicalForeignStages
import ActualFramedHistory

/-! Recover the normalization of the literal preliminary disk seed from
the terminal section, using the actual surgery collapse. -/
noncomputable section
open Function Set ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.DiskSeedStart
open Rim Rim.History Rim.Cutoff NormalUpdate KnotAbelianization RimIncidence
variable {S : ClosedOriented 2} {X : ClosedOriented 4}

theorem normalized (B : Embedded S X) (q : S.carrier) (as : List (Site S))
    (n : (B.perform as).NormalizedAt q)
    (χ : Exterior B q →* Zc) (pos : χ (Boundary.meridian B.tube.boundary q)=.ofAdd 1)
    (cyc : IsCyclic (Group.Abelianization (Exterior B q))) : B.NormalizedAt q := by
  refine ⟨SuccessorCharacter.signed χ _ pos cyc,pos,?_⟩
  intro x
  rw [←B.collapseHistory_push q as x,←Group.Abelianization.map_of,n.choose_spec.2,map_one]

theorem cyclic {g : ℕ} (hg : 0<g) (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin g → LongArc) (ss : ∀ i,Cutoff (arcs i)) (ts : ∀ i,FramedTube (ss i))
    (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
    (x : DiskWhiskers.Exterior p A arcs) : IsCyclic (Group.Abelianization (Loops _ x)) := by
  let F := DiskHistory.oriented p A arcs o v (List.finRange g) (List.nodup_finRange g)
  letI : PathConnectedSpace (DiskWhiskers.Exterior p A arcs) := surfaceComplement_pathConnected F
  let b := PathConnectedSpace.somePath (DiskWhiskers.base p A arcs ss) x
  exact SuccessorCharacter.cyclic_transport (RoofStep.rebase b).symm
    (SuccessorCharacter.preliminary_cyclic hg p A arcs ss o v (fun i=>endCharacter (ts i)) (fun i=>end_positive (ts i))
      (fun i=>(endEquiv (ts i)).isCyclic.mpr inferInstance))

theorem positive {F : SurfaceIn X} (D : ProductTube F.parametrization) (c : Coordinates F)
    {k : LongArc} (s : Cutoff k) (h : Aligned c s D) {q : F.surface.carrier} (θ : Circle)
    (a : Path q (entry c s θ)) (χ : OldGroup c s →* Zc) (pos : χ (oldMeridian c s)=.ofAdd 1) :
    (χ.comp (oldMark c s D h θ a).symm.toMonoidHom) (Boundary.meridian D.boundary q)=.ofAdd 1 := by
  change χ ((oldMark c s D h θ a).symm _)=_
  rw [←VerticalMeridian.oldMark_meridian c s D h θ a,MulEquiv.symm_apply_apply,pos]
end EmbeddedSurfaces.Geometry.Seed.DiskSeedStart
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskSeedStart.normalized
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskSeedStart.cyclic
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskSeedStart.positive
