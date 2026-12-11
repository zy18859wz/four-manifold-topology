import SurfaceConcordance.GeometricObstruction
import SurfaceConcordance.CoverComparison

/-! Naturality of the spatial double-coset labels and their parity under
pointed equivalence of covering spaces. -/
noncomputable section
namespace SurfaceConcordance
open CategoryTheory
open scoped Manifold ContDiff
variable {E F X M : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
   [TopologicalSpace M] [PathConnectedSpace E] [PathConnectedSpace F]

private theorem change_label {G : Type*} [Group G] {H K : Subgroup G} (e : H = K) (a : G) :
    e ▸ label H a = label K a := by subst K; rfl

/-- After identifying the two actual subgroup ranges, applying a map
over X to both preimages leaves their ordered label unchanged. -/
theorem fiberPairLabel_compare (j : C(E,F)) (p : C(F,X)) (v a b : E)
    (im : pointedSubgroup (p.comp j) v = pointedSubgroup p (j v))
    (eq : p (j a) = p (j b)) :
    (im ▸ fiberPairLabel (p.comp j) v a b eq) = fiberPairLabel p (j v) (j a) (j b) eq := by
  let α := PathConnectedSpace.somePath v a
  let β := PathConnectedSpace.somePath v b
  rw [fiberPairLabel_eq_of_paths (p.comp j) v eq α β,fiberPairLabel_eq_of_paths p (j v) eq (α.map j.continuous) (β.map j.continuous)]
  exact change_label im _

variable {S : Type*} [TopologicalSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
variable {x : X} (f : C(S,X)) (v : S) (b : Path x (f v))
variable [LocallyPathConnectedSpace X] (C D : SubgroupCover x (surfaceImage f v b))

/-- In any two pointed models of the surface subgroup cover, precisely the
same ordered double pairs have unequal lifts, including for a nonlevel track. -/
theorem differing_lifts_iff {g : C(S,X)} (A : Track f g) (s t : S × I) :
    let L := A.liftFrom C.projection C.covering (C.preferred f v b) (C.preferred_spec f v b).2.1
    let L' := A.liftFrom D.projection D.covering (D.preferred f v b) (D.preferred_spec f v b).2.1
    L s ≠ L t ↔ L' s ≠ L' t := by
  dsimp only
  rw [← SubgroupCover.compare_trackLift f v b C D A]
  exact (C.pointedHomeomorph D).injective.ne_iff.symm

end SurfaceConcordance

noncomputable section
namespace SurfaceConcordance
open CircleCount
variable {M Q G : Type*} [TopologicalSpace M] [Group G] {A : M → Q}
theorem genericVector_transport {H K : Subgroup G} (im : H = K) (l : OrderedDouble A → Label H)
    (r : OrderedDouble A → Label K) [Finite (Crossed A H l)] [Finite (Crossed A K r)]
    (same : ∀ q, (im ▸ l q) = r q) : (im ▸ genericVector l) = genericVector r := by
  subst K
  have e : l = r := funext same
  subst r
  rfl

variable {E F X : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  [PathConnectedSpace E] [PathConnectedSpace F] [CompactSpace M] [T2Space X]
  (j : C(E,F)) (p : C(F,X)) (v : E) (A : C(M,X × I)) (L : C(M,E))
  (hL : ∀ z, p (j (L z)) = (A z).1)

/-- Equality of parity counts in two presentations of the pointed spatial
projection, using precisely the transported initial lifts and the actual
double-coset index. The hypotheses on the distinct-lift loci are supplied
by the generic track theorem for smooth manifolds. -/
theorem qGeneric_compare
    (im : pointedSubgroup (p.comp j) v = pointedSubgroup p (j v))
    (h₁ : IsCoveringMap ((p.comp j) : E → X)) (h₂ : IsCoveringMap (p : F → X))
    [LocallyConnectedSpace (SpatialCount.Different A L)]
    [LocallyConnectedSpace (SpatialCount.Different A (j.comp L))] :
    (im ▸ SpatialCount.qGeneric (p.comp j) v A L hL h₁) =
      SpatialCount.qGeneric p (j v) A (j.comp L) hL h₂ := by
  letI := SpatialCount.finite_crossed (p.comp j) v A L hL h₁
  letI := SpatialCount.finite_crossed p (j v) A (j.comp L) hL h₂
  exact genericVector_transport im _ _ (fun q => fiberPairLabel_compare j p v (L q.val.1) (L q.val.2) im
    (SpatialCount.spatialEq (p.comp j) A L hL q))

end SurfaceConcordance

noncomputable section
namespace SurfaceConcordance
open CategoryTheory
variable {E F X : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
    (j : E ≃ₜ F) (p : C(F,X)) (v : E)
def continuousHomeo (j : E ≃ₜ F) : C(E,F) := ⟨j,j.continuous⟩

theorem pointedSubgroup_homeo :
    pointedSubgroup (p.comp (continuousHomeo j)) v = pointedSubgroup p (j v) := by
  ext g
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    have e : FundamentalGroup.fromPath ⟦γ⟧ = a := CategoryTheory.End.ext hγ
    subst a
    exact ⟨FundamentalGroup.fromPath ⟦γ.map j.continuous⟧,rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    have e : FundamentalGroup.fromPath ⟦γ⟧ = a := CategoryTheory.End.ext hγ
    subst a
    let γ' : Path v v := (γ.map j.symm.continuous).cast (j.symm_apply_apply v).symm (j.symm_apply_apply v).symm
    refine ⟨FundamentalGroup.fromPath ⟦γ'⟧,CategoryTheory.End.ext ?_⟩
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    exact congrArg p (j.apply_symm_apply (γ t))
end SurfaceConcordance
