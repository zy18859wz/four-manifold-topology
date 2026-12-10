import SeparatingComponent
import EmbeddedSurfaces.Geometry.MarkedRimRoutes
import EmbeddedSurfaces.Geometry.SeedSmoothLevelComponent
import EmbeddedSurfaces.Geometry.SeedSmoothLevelAccess

/-! Physical realization of a separating regular component by a smooth
intrinsic annulus. The two access paths stay in the same physical cylinder
outside the open cutoff, reaching opposite banks at angular coordinate one. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Topology Filter Manifold
open scoped Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.AnnulusSeparator
open Seed MarkedAnnulusPaths
open SmoothLevel
attribute [local irreducible] ProductMarking.actual

variable {g : ℕ} (hg : 0<g) (i : CircuitIndex.Color g) (θ : Circle ≃ₜ BoundaryCircles.Clock) (D : Data g)
private abbrev S := stripMap hg i θ
private abbrev cyl := VerticalTopologicalBlock.cylinder hg i θ
private abbrev Ann (g : ℕ) := PartialDiffeomorph (𝓡 2) Rim.annulusModel (surface g) Rim.Annulus ∞

theorem strip_embedding : IsEmbedding (S hg i θ) := by
  apply ((S hg i θ).continuous.isClosedEmbedding ?_).isEmbedding
  intro a b h
  have hh := (VerticalAnnuli.embedded g hg).injective h
  change ((i,θ a.1),a.2)=((i,θ b.1),b.2) at hh
  exact Prod.ext (θ.injective (congrArg (fun v => v.1.2) hh)) (congrArg (fun v : (CircuitIndex.Color g × BoundaryCircles.Clock) × unitInterval => v.2) hh)

private theorem mid_mem {z : Cylinder} (h : (z.2:ℝ)∈Ioo (1/3:ℝ) (2/3)) : S hg i θ z ∈ range (cyl hg i θ) := by
  let v : PageCover.Middle := ⟨z.2.val,h⟩
  refine ⟨(z.1,VerticalTopologicalBlock.transverse.symm v),?_⟩
  change S hg i θ (z.1,VerticalTopologicalBlock.height _)=S hg i θ z
  apply congrArg (S hg i θ)
  exact Prod.ext rfl (Subtype.ext (congrArg (fun t : PageCover.Middle => t.val) (VerticalTopologicalBlock.transverse.apply_symm_apply v)))

private theorem component_image (emb : IsOpenEmbedding (intoCurve hg i θ D)) (x : stripZero hg i θ D) :
    intoCurve hg i θ D '' connectedComponent x=connectedComponent (intoCurve hg i θ D x) := by
  let E := intoCurve hg i θ D
  have hZ : IsClosed (stripZero hg i θ D) := isClosed_singleton.preimage (D.smooth.continuous.comp (continuous_subtype_val.comp (S hg i θ).continuous))
  let : CompactSpace (stripZero hg i θ D) := isCompact_iff_compactSpace.mp hZ.isCompact
  let : LocallyConnectedSpace D.Curve := ChartedSpace.locallyConnectedSpace ℝ D.Curve
  let : LocallyConnectedSpace (stripZero hg i θ D) := emb.locallyConnectedSpace
  have h : IsClopen (E '' connectedComponent x) := ⟨(isClosed_connectedComponent.isCompact.image E.continuous).isClosed,
    emb.isOpenMap _ isOpen_connectedComponent⟩
  exact (E.continuous.image_connectedComponent_subset x).antisymm (h.connectedComponent_subset ⟨x,mem_connectedComponent,rfl⟩)

/-- An intrinsic annulus and its exact coordinates in the closed strip.
The core range is the given component in cylinder coordinates. -/
private theorem in_strip (thin : ∀ z : stripZero hg i θ D, (z.val.2:ℝ)∈Ioo (1/3:ℝ) (2/3))
    (emb : IsOpenEmbedding (intoCurve hg i θ D)) (x : stripZero hg i θ D) :
    ∃ (B : Ann g) (C : C(Rim.Annulus,Cylinder)), B.target=univ ∧ IsOpenEmbedding C ∧
      (∀ q, B.symm q=S hg i θ (C q)) ∧ (∀ q, ((C q).2:ℝ)∈Ioo (1/3:ℝ) (2/3)) ∧
      Bank.core C=Subtype.val '' connectedComponent x := by
  let p := intoCurve hg i θ D x
  have eqn : toSurface D '' connectedComponent p = S hg i θ '' (Subtype.val '' connectedComponent x) := by
    rw [←component_image hg i θ D emb x,image_image,image_image]
    rfl
  have inside : toSurface D '' connectedComponent p ⊆ range (cyl hg i θ) := by
    rw [eqn]
    rintro _ ⟨_,⟨z,_,rfl⟩,rfl⟩
    exact mid_mem hg i θ (thin z)
  obtain ⟨B,full,small,_,trace,_⟩ := component_annulus D p _ (VerticalTopologicalBlock.cylinder_open hg i θ).isOpen_range inside
  let b : C(Rim.Annulus,surface g) := ⟨B.symm,(contMDiffOn_univ.mp (full ▸ B.contMDiffOn_invFun)).continuous⟩
  have has q : b q∈range (cyl hg i θ) := small (B.map_target (full ▸ mem_univ q))
  have incl : range b ⊆ range (S hg i θ) := by
    rintro _ ⟨q,rfl⟩
    obtain ⟨u,hu⟩:=has q
    exact ⟨(u.1,VerticalTopologicalBlock.height u.2),hu⟩
  let C := coordinatesOf (S hg i θ) (strip_embedding hg i θ) b incl
  have spec q : S hg i θ (C q)=B.symm q := coordinatesOf_spec _ _ _ _ q
  have img : range C=(S hg i θ) ⁻¹' B.source := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩
      change S hg i θ (C q)∈B.source
      rw [spec]; exact B.map_target (full ▸ mem_univ q)
    · intro h
      refine ⟨B (S hg i θ z),(strip_embedding hg i θ).injective ?_⟩
      exact (spec _).trans (B.left_inv h)
  have embC : IsEmbedding C := by
    apply (strip_embedding hg i θ).of_comp_iff.mp
    have hi : (S hg i θ) ∘ C=b := funext spec
    exact hi ▸ (B.symm.toOpenPartialHomeomorph.isOpenEmbedding full).isEmbedding
  refine ⟨B,C,full,⟨embC,img ▸ B.open_source.preimage (S hg i θ).continuous⟩,fun q => (spec q).symm,?_,?_⟩
  · intro q
    obtain ⟨u,hu⟩:=has q
    have same : (u.1,VerticalTopologicalBlock.height u.2)=C q := (strip_embedding hg i θ).injective (hu.trans (spec q).symm)
    rw [← same]
    exact (VerticalTopologicalBlock.transverse u.2).property
  · apply (strip_embedding hg i θ).injective.image_injective
    calc S hg i θ '' Bank.core C = range (fun z : Circle => B.symm (z,0)) := by
           ext y
           exact ⟨fun ⟨_,⟨z,rfl⟩,h⟩ => ⟨z,(spec _).symm.trans h⟩,fun ⟨z,h⟩ => ⟨_,⟨z,rfl⟩,(spec _).trans h⟩⟩
         _ = _ := trace.trans eqn

private def reflectAxis : Rim.Annulus ≃ₘ⟮Rim.annulusModel,Rim.annulusModel⟯ Rim.Annulus where
  toFun z := (z.1,-z.2)
  invFun z := (z.1,-z.2)
  left_inv _ := Prod.ext rfl (neg_neg _)
  right_inv _ := Prod.ext rfl (neg_neg _)
  contMDiff_toFun := contMDiff_fst.prodMk contMDiff_snd.neg
  contMDiff_invFun := contMDiff_fst.prodMk contMDiff_snd.neg

private def flipped (C : C(Rim.Annulus,Cylinder)) : C(Rim.Annulus,Cylinder) := C.comp (reflectAxis.toHomeomorph : C(_,_))

private theorem flip_band (C : C(Rim.Annulus,Cylinder)) (d : ℝ) : Bank.openBand (flipped C) d=Bank.openBand C d := by
  ext y
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨(q.1,-q.2),⟨mem_univ _,by have h := hq.2; change -d<q.2 ∧ q.2<d at h; constructor <;> linarith⟩,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨(q.1,-q.2),⟨mem_univ _,?_⟩,?_⟩
    · have h:=hq.2
      change -d<q.2 ∧ q.2<d at h
      constructor <;> linarith
    · change C (q.1,-(-q.2))=C q
      rw [neg_neg]

/-- The actual smooth annulus with signs chosen so the north path enters
at -d and the south path leaves at +d. Angular orientation can be chosen
afterwards without altering the two endpoints at angle one. -/
theorem realize (thin : ∀ z : stripZero hg i θ D, (z.val.2:ℝ)∈Ioo (1/3:ℝ) (2/3))
    (emb : IsOpenEmbedding (intoCurve hg i θ D)) (x : stripZero hg i θ D)
    (separates : ¬JoinedIn (Subtype.val '' connectedComponent x)ᶜ north south) (d : ℝ) (hd : 0<d) :
    ∃ (B : Ann g) (C : C(Rim.Annulus,Cylinder)), B.target=univ ∧ IsOpenEmbedding C ∧
      (∀ q, B.symm q=stripMap hg i θ (C q)) ∧ (∀ q, ((C q).2:ℝ)∈Ioo (1/3:ℝ) (2/3)) ∧
      Bank.core C=Subtype.val '' connectedComponent x ∧
      JoinedIn (Bank.openBand C d)ᶜ north (C (1,-d)) ∧ JoinedIn (Bank.openBand C d)ᶜ (C (1,d)) south := by
  obtain ⟨B,C,full,openC,spec,middle,core⟩ := in_strip hg i θ D thin emb x
  have northOut : north∉Bank.closedBand C d := by
    rintro ⟨q,_,eqn⟩
    have h := (middle q).2
    rw [eqn] at h
    norm_num at h
  have southOut : south∉Bank.closedBand C d := by
    rintro ⟨q,_,eqn⟩
    have h := (middle q).1
    rw [eqn] at h
    norm_num at h
  let : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  rcases Bank.opposite C openC d hd north south northOut southOut (core.symm ▸ separates) 1 with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨B,C,full,openC,spec,middle,core,a,b⟩
  · let B' := B.trans reflectAxis.toPartialDiffeomorph
    refine ⟨B',flipped C,eq_univ_of_forall (fun q => ⟨mem_univ _,full ▸ mem_univ _⟩),
      openC.comp reflectAxis.toHomeomorph.isOpenEmbedding,fun q => spec (q.1,-q.2),fun q => middle (q.1,-q.2),?_,?_,?_⟩
    · have same : (fun z : Circle => flipped C (z,0))=(fun z : Circle => C (z,0)) := funext (fun z => congrArg C (Prod.ext rfl (neg_zero)))
      exact (congrArg range same).trans core
    · rw [flip_band]
      change JoinedIn _ north (C (1,-(-d)))
      rwa [neg_neg]
    · rw [flip_band]; exact b

/-- Distinct physical boundary circles give disjoint closed product cylinders,
including their endpoints on the horizontal pages. -/
theorem strip_disjoint (j : CircuitIndex.Color g) (φ : Circle ≃ₜ BoundaryCircles.Clock) (ne : i≠j) :
    Disjoint (range (stripMap hg i θ)) (range (stripMap hg j φ)) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨u,rfl⟩ ⟨v,eqn⟩
  have h := (VerticalAnnuli.embedded g hg).injective eqn
  exact ne (congrArg (fun z : (CircuitIndex.Color g × BoundaryCircles.Clock) × unitInterval => z.1.1) h).symm

/-- For the actual all-genus seed there exist smooth separating annuli in
all physical vertical strips. The prescribed cutoff is opposite-bank
accessible on each. -/
theorem realize_separating (g : ℕ) (hg : 0<g) :
    ∃ D : Data g, ∀ (i : CircuitIndex.Color g) (θ : Circle ≃ₜ BoundaryCircles.Clock) (d : ℝ), 0<d →
    ∃ (x : stripZero hg i θ D) (B : Ann g) (C : C(Rim.Annulus,Cylinder)),
      B.target=univ ∧ IsOpenEmbedding C ∧ (∀ q, B.symm q=stripMap hg i θ (C q)) ∧
      (∀ q, ((C q).2:ℝ)∈Ioo (1/3:ℝ) (2/3)) ∧
      Bank.core C=Subtype.val '' connectedComponent x ∧ ¬JoinedIn (Bank.core C)ᶜ north south ∧
      JoinedIn (Bank.openBand C d)ᶜ north (C (1,-d)) ∧ JoinedIn (Bank.openBand C d)ᶜ (C (1,d)) south := by
  obtain ⟨D,choose⟩ := marked_separates g hg
  refine ⟨D,fun i θ d hd => ?_⟩
  obtain ⟨thin,emb,x,sep⟩ := choose i θ
  obtain ⟨B,C,full,openC,spec,mid,core,a,b⟩ := realize hg i θ D thin emb x sep d hd
  exact ⟨x,B,C,full,openC,spec,mid,core,core.symm ▸ sep,a,b⟩

end EmbeddedSurfaces.Geometry.AnnulusSeparator
#print axioms EmbeddedSurfaces.Geometry.AnnulusSeparator.realize

#print axioms EmbeddedSurfaces.Geometry.AnnulusSeparator.realize_separating
