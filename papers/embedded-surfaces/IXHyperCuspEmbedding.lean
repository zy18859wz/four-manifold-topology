import IXHyperCusp

/-! Descending a precisely invariant closed horoball with locally finite translates.
Neither a quotient parametrization nor a closed embedding is required as an input. -/
noncomputable section
open Set Function Topology
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Horoball
variable {G : Type} [Group G] {A : Lattice G} {H : Subgroup G}
namespace Translations
variable (T : Translations A H)

private def includeHalf : HalfCylinder → Cylinder := Prod.map id ((↑) : ℝ≥0 → ℝ)
private theorem closed_half : IsClosedEmbedding includeHalf := IsClosedEmbedding.id.prodMap NNReal.isClosedEmbedding_coe

private def attach (v : HalfCylinder) : Orbit A.rho := A.intermediate H (T.cover (includeHalf v))
private theorem represent (v : HalfCylinder) : ∃ p : Upper,p∈T.region ∧ T.param p=includeHalf v := by
  obtain ⟨p,eqn⟩:=T.param_open.surjective (includeHalf v)
  refine ⟨p,?_,eqn⟩
  have z:=congrArg Prod.snd eqn
  change (T.coord p).2=(v.2:ℝ) at z
  change 0≤(T.coord p).2
  rw [z]; exact v.2.property

private theorem attach_apply {p : Upper} {v : HalfCylinder} (h : T.param p=includeHalf v) :
    T.attach v=project A.rho p := by
  change A.intermediate H (T.cover (includeHalf v))=_
  rw [←h,T.cover_param]; rfl

/-- Different translates of the closed horoball are disjoint. -/
def Precise : Prop := ∀ g : G,∀ p∈T.region,A.rho g p∈T.region → g∈H

/-- Local finiteness is indexed by left cosets of the translation subgroup, one
for each translated horoball. -/
def LocallyFiniteTranslates : Prop := LocallyFinite (fun k : G ⧸ H => A.rho k.out '' T.region)

private theorem closed_saturation (localFin : T.LocallyFiniteTranslates) {s : Set Upper}
    (hs : IsClosed s) (inside : s⊆T.region)
    (invariant : ∀ h : H,∀ x∈s,A.rho h.val x∈s) : IsClosed (project A.rho '' s) := by
  apply (isQuotientMap_quot_mk (r:=⇑(orbitRelation A.rho))).isClosed_preimage.mp
  have eqn : project A.rho ⁻¹' (project A.rho '' s) = ⋃ k : G ⧸ H, A.rho k.out '' s := by
    ext y
    constructor
    · rintro ⟨x,hx,e⟩
      obtain ⟨g,hg⟩ : ∃ g:G,A.rho g x=y := Quotient.exact e.symm
      let k : G ⧸ H := QuotientGroup.mk g
      have m : k.out⁻¹ * g ∈ H := QuotientGroup.leftRel_apply.mp
        (@Quotient.exact' _ (QuotientGroup.leftRel H) _ _ (Quotient.out_eq' k))
      let h : H:=⟨_,m⟩
      refine mem_iUnion.mpr ⟨k, A.rho h.val x,invariant h x hx,?_⟩
      change (A.rho k.out * A.rho (k.out⁻¹*g)) x=y
      rwa [←map_mul,mul_inv_cancel_left]
    · intro hy
      obtain ⟨k,x,hx,hy⟩:=mem_iUnion.mp hy
      exact ⟨x,hx,Quotient.sound (show ∃ g:G,A.rho g y=x from ⟨k.out⁻¹,by rw [←hy,map_inv]; exact (A.rho k.out).symm_apply_apply _⟩)⟩
  change IsClosed (project A.rho ⁻¹' (project A.rho '' s))
  rw [eqn]
  exact (localFin.subset (fun k=>image_mono inside)).isClosed_iUnion fun k=>(A.rho k.out).isClosedMap _ hs

/-- The closed half of the translation cover is embedded, including its frontier torus. -/
theorem closed_embedding (precise : T.Precise) (localFin : T.LocallyFiniteTranslates) :
    IsClosedEmbedding (fun p : HalfCylinder => A.intermediate H (T.cover (p.1,(p.2 : ℝ)))) := by
  change IsClosedEmbedding T.attach
  apply IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
  refine ⟨(A.covering H).continuous.comp (T.cover.continuous.comp closed_half.continuous),?_,?_⟩
  · intro a b e
    obtain ⟨p,hp,pa⟩:=T.represent a
    obtain ⟨q,hq,qb⟩:=T.represent b
    rw [T.attach_apply pa,T.attach_apply qb] at e
    obtain ⟨g,eqn⟩ : ∃ g:G,A.rho g q=p := Quotient.exact e
    have mem:=precise g q hq (eqn ▸ hp)
    exact closed_half.injective (pa.symm.trans (((T.fiber p q).2 ⟨⟨g,mem⟩,eqn⟩).trans qb))
  · intro s hs
    let b := T.param ⁻¹' (includeHalf '' s)
    have inside : b⊆T.region := by
      rintro p ⟨v,_,hv⟩
      have e:=congrArg Prod.snd hv
      change (v.2:ℝ)=(T.coord p).2 at e
      change 0≤(T.coord p).2
      rw [←e]; exact v.2.property
    have eqn : T.attach '' s = project A.rho '' b := by
      ext y
      constructor
      · rintro ⟨v,hv,rfl⟩
        obtain ⟨p,_,h⟩:=T.represent v
        exact ⟨p,⟨v,hv,h.symm⟩,(T.attach_apply h).symm⟩
      · rintro ⟨p,⟨v,hv,h⟩,rfl⟩
        exact ⟨v,hv,T.attach_apply h.symm⟩
    rw [eqn]
    apply T.closed_saturation localFin ((closed_half.isClosedMap _ hs).preimage T.param_open.continuous) inside
    intro h x hx
    change T.param (A.rho h.val x) ∈ includeHalf '' s
    rw [(T.fiber _ _).2 ⟨h,rfl⟩]
    exact hx
end Translations

/-- The ordinary horoball form of the finite-volume cusp theorem. -/
def CuspTheorem : Prop := ∀ (G : Type) [Group G] (A : Lattice G), ¬CompactSpace (Orbit A.rho) →
  ∃ (H : Subgroup G) (T : Translations A H), T.Precise ∧ T.LocallyFiniteTranslates

theorem CuspTheorem.truncated (h : CuspTheorem) : TruncatedCusp := by
  intro G _ A nc
  obtain ⟨H,T,disj,localFin⟩:=h G A nc
  exact ⟨H,T.cover,T.closed_embedding disj localFin⟩
end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Horoball

#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Horoball.Translations.closed_embedding
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Horoball.CuspTheorem.truncated
