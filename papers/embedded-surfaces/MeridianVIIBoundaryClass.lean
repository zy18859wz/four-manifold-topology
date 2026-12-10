import WallMayerVietoris
import EmbeddedSurfaces.Geometry.NormalBoundaryGerm
import EmbeddedSurfaces.Geometry.RimKnot

/-! The oriented ambient fundamental class has a natural boundary in every tube neighborhood.
For a surface in the four-sphere this class is nonzero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open Set Function Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti
namespace EmbeddedSurfaces.Geometry.MeridianBoundary
local notation "R" => ModuleCat.of ℤ ℤ
variable {X Y : ClosedOriented 4} (F : SurfaceIn X) (G : SurfaceIn Y)

abbrev outside := (range F.parametrization)ᶜ
theorem open_outside : IsOpen (outside F) := (isCompact_range F.embedded.contMDiff.continuous).isClosed.isOpen_compl

variable (N : Set X.carrier) (hN : IsOpen N) (inc : range F.parametrization ⊆ N)
include inc in
private theorem cover : outside F ∪ N=univ := by
  apply eq_univ_of_forall
  intro x; exact (em (x∈range F.parametrization)).elim (fun h => Or.inr (inc h)) Or.inl

/-- The boundary of the given ambient fundamental class. -/
def boundaryClass : Homology 3 ↥(outside F ∩ N) :=
  TopCat.mayerVietorisδ (X:=TopCat.of X.carrier) R (open_outside F) hN (cover F N inc) 4 3 (by decide)
    (X.orientation 1)

variable (M : Set Y.carrier) (hM : IsOpen M) (incM : range G.parametrization ⊆ M)
variable (A : X.carrier ≃ₜ Y.carrier) (b : F.surface.carrier ≃ₜ G.surface.carrier)
  (square : ∀ x,A (F.parametrization x)=G.parametrization (b x))
include square in
private theorem maps_outside : MapsTo A (outside F) (outside G) := by
  intro x hx bad
  obtain ⟨s,h⟩:=bad
  apply hx
  refine ⟨b.symm s,A.injective ?_⟩
  rw [square,b.apply_symm_apply,h]

def onOverlap (maps : MapsTo A N M) : C(↥(outside F ∩ N),↥(outside G ∩ M)) :=
  ⟨((maps_outside F G A b square).inter_inter maps).restrict,
    A.continuous.restrict _⟩

theorem naturality (pos : Preserves (X:=X) (Y:=Y) A) (maps : MapsTo A N M) :
    (integralHomology 3).map (TopCat.ofHom (onOverlap F G N M A b square maps)) (boundaryClass F N hN inc) =
      boundaryClass G M hM incM := by
  let f := TopCat.ofHom (A : C(X.carrier,Y.carrier))
  have e := TopCat.mayerVietorisδ_naturality (X:=TopCat.of X.carrier) (Y:=TopCat.of Y.carrier) R
    (open_outside F) hN (cover F N inc) (open_outside G) hM (cover G M incM) f
    (maps_outside F G A b square) maps 4 3
  have z := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (X.orientation 1)
  change _ = (TopCat.mayerVietorisδ (X:=TopCat.of Y.carrier) R (open_outside G) hM (cover G M incM) 4 3 (by decide))
    ((integralHomology 4).map f (X.orientation 1)) at z
  rw [show (integralHomology 4).map f (X.orientation 1)=Y.orientation 1 from pos] at z
  exact z

/-- Both inclusions in the four-sphere have zero map on top homology if they omit a point. -/
private theorem inclusion_zero {U : Set (StandardSphere 4)} (p : StandardSphere 4) (hp : p∉U) :
    (integralHomology 4).map (TopCat.ofHom (ContinuousMap.subtypeVal U))=0 := by
  let e := Rim.puncture p (ContinuousLinearEquiv.refl ℝ (Euclid 4))
  let h : ↥({p}ᶜ : Set (StandardSphere 4)) ≃ₜ Euclid 4 :=
    ((Homeomorph.setCongr (Rim.puncture_source ..).symm).trans e.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr (Rim.puncture_target ..)).trans (Homeomorph.Set.univ _))
  letI : ContractibleSpace ↥({p}ᶜ : Set (StandardSphere 4)) := h.toHomotopyEquiv.contractibleSpace
  let V := ({p}ᶜ : Set (StandardSphere 4))
  have sub : U ⊆ V := by intro x hx he; exact hp ((mem_singleton_iff.mp he) ▸ hx)
  let i := TopCat.ofHom (ContinuousMap.inclusion sub)
  let j := TopCat.ofHom (ContinuousMap.subtypeVal V)
  have z := isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of ↥V) (show 4≠0 by decide)
  change (integralHomology 4).map (i ≫ j)=0
  rw [Functor.map_comp,z.eq_of_src ((integralHomology 4).map j) 0,comp_zero]

theorem sphere_delta_injective (o : Orientation 4 (StandardSphere 4)) (F : SurfaceIn (roundSphere 4 (by decide) o))
    (N : Set (StandardSphere 4)) (hN : IsOpen N) (inc : range F.parametrization ⊆ N)
    (proper : ∃ p,p∉N) : Injective (TopCat.mayerVietorisδ (X:=TopCat.of (StandardSphere 4)) R (open_outside F) hN (cover F N inc) 4 3) := by
  let p := F.parametrization (Classical.arbitrary F.surface.carrier)
  have hp : p∉outside F := fun h => h (mem_range_self _)
  obtain ⟨q,hq⟩ := proper
  let d := TopCat.mayerVietorisδ (X:=TopCat.of (StandardSphere 4)) R (open_outside F) hN (cover F N inc) 4 3
  have mono : Mono d := (TopCat.mayerVietoris_exact₃ (X:=TopCat.of (StandardSphere 4)) R (open_outside F) hN (cover F N inc) 4 3).mono_g (by
    apply biprod.hom_ext'
    · rw [SSet.inl_mayerVietorisFromBiprod,comp_zero]
      exact inclusion_zero p hp
    · rw [SSet.inr_mayerVietorisFromBiprod,comp_zero]
      exact inclusion_zero q hq)
  exact (ModuleCat.mono_iff_injective d).mp mono

theorem sphere_nonzero (o : Orientation 4 (StandardSphere 4)) (F : SurfaceIn (roundSphere 4 (by decide) o))
    (N : Set (StandardSphere 4)) (hN : IsOpen N) (inc : range F.parametrization ⊆ N)
    (proper : ∃ p,p∉N) : boundaryClass F N hN inc ≠ 0 := by
  intro zero
  let d := TopCat.mayerVietorisδ (X:=TopCat.of (StandardSphere 4)) R (open_outside F) hN (cover F N inc) 4 3
  have inj := sphere_delta_injective o F N hN inc proper
  have orig : o 1=0 := inj (show d (o 1)=d 0 from zero.trans d.hom.map_zero.symm)
  exact one_ne_zero (o.injective (orig.trans o.map_zero.symm))

/-- In the bounded tube there is always a point outside, even without a homology
calculation for the surface or exterior. -/
theorem contains_surface (T : ProductTube F.parametrization) : range F.parametrization ⊆ T.interior := by
  rintro x ⟨p,rfl⟩
  exact ⟨(p,0),by change ‖(0:ℂ)‖<1; simp,T.zero p⟩

theorem tube_proper (T : ProductTube F.parametrization) : ∃ p,p∉T.interior := by
  let x := Classical.arbitrary F.surface.carrier
  refine ⟨T.chart (x,1),?_⟩
  rintro ⟨v,hv,ev⟩
  have e := T.chart.injOn (T.full ▸ mem_univ v) (T.full ▸ mem_univ (x,1)) ev
  rw [e] at hv
  exact lt_irrefl (1:ℝ) (by simpa using hv)

abbrev tubeClass (T : ProductTube F.parametrization) :=
  boundaryClass F T.interior T.interior_open (contains_surface F T)

theorem tube_sphere_nonzero (o : Orientation 4 (StandardSphere 4))
    (F : SurfaceIn (roundSphere 4 (by decide) o)) (T : ProductTube F.parametrization) :
    tubeClass F T ≠ 0 := sphere_nonzero o F _ _ _ (tube_proper F T)

/-- An arbitrary positive pair homeomorphism and the identity carry the very same
common-neighborhood boundary class to the boundary classes belonging to the two tubes. -/
theorem common (T : ProductTube F.parametrization) (T' : ProductTube G.parametrization)
    (positive : Preserves (X:=X) (Y:=Y) A) :
    ∃ (U : Set X.carrier) (hu : IsOpen U) (incl : range F.parametrization ⊆ U)
      (source : MapsTo (Homeomorph.refl X.carrier) U T.interior) (target : MapsTo A U T'.interior),
      (integralHomology 3).map (TopCat.ofHom (onOverlap F F U T.interior (.refl _) (.refl _) (fun _ => rfl) source))
        (boundaryClass F U hu incl)=tubeClass F T ∧
      (integralHomology 3).map (TopCat.ofHom (onOverlap F G U T'.interior A b square target))
        (boundaryClass F U hu incl)=tubeClass G T' := by
  let U := T.interior ∩ A ⁻¹' T'.interior
  have hu := T.interior_open.inter (T'.interior_open.preimage A.continuous)
  have incU : range F.parametrization ⊆ U := by
    rintro _ ⟨x,rfl⟩
    refine ⟨contains_surface F T (mem_range_self _),?_⟩
    change A (F.parametrization x)∈T'.interior
    rw [square]; exact contains_surface G T' (mem_range_self _)
  have src : MapsTo (Homeomorph.refl X.carrier) U T.interior := fun _ x => x.1
  have tgt : MapsTo A U T'.interior := fun _ x => x.2
  exact ⟨U,hu,incU,src,tgt,
    naturality F F U hu incU T.interior T.interior_open _ (.refl _) (.refl _) (fun _ => rfl) (preserves_id X) src,
    naturality F G U hu incU T'.interior T'.interior_open _ A b square positive tgt⟩

end EmbeddedSurfaces.Geometry.MeridianBoundary
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.naturality
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.sphere_nonzero
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.common
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.tube_sphere_nonzero

#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.sphere_delta_injective
