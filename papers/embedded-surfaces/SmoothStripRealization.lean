import MarkedSmoothAnnulus
import EmbeddedSurfaces.Geometry.SeedFirstOddAnnulus

/-! Smoothing inside arbitrary embedded compact annuli of the actual
polynomial surface. Tietze extension provides the transverse height and
the ambient smooth regular approximation gives a separating circle. -/
noncomputable section
open Set Function Topology Filter Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace EmbeddedSurfaces.Geometry.SmoothStrip
open AnnulusSeparator MarkedAnnulusPaths Seed Seed.SmoothLevel
attribute [local irreducible] ProductMarking.actual
variable {g : ℕ} (S : C(Cylinder,surface g)) (E : IsEmbedding S)
def interior : Set Cylinder := {p | 0 < p.2 ∧ p.2 < 1}
def middle : Set Cylinder := {p | (p.2:ℝ) ∈ Ioo (1/3:ℝ) (2/3)}
variable (O : IsOpen (S '' interior))
include E O in
private theorem midOpen : IsOpen (S '' middle) := by
  have op : IsOpen middle := isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
  obtain ⟨V,hV,hp⟩:=E.toIsInducing.isOpen_iff.mp op
  have h : S '' middle=V∩ S '' interior := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨(show z∈S ⁻¹' V from hp ▸ hz), z,?_,rfl⟩
      change (1/3:ℝ)<(z.2:ℝ) ∧ (z.2:ℝ)<2/3 at hz
      exact ⟨show (0:ℝ)<z.2 by linarith [hz.1],show (z.2:ℝ)<1 by linarith [hz.2]⟩
    · rintro ⟨hv,⟨z,_,rfl⟩⟩
      exact ⟨z,hp ▸ hv,rfl⟩
  rw [h]; exact hV.inter O

private def zero (D : Data g) := {z : Cylinder | D.f (S z).val=0}
private def inclusion (D : Data g) : C(zero S D,D.Curve) :=
  ⟨fun z => ⟨(S z.val).val,Prod.ext (S z.val).property z.property⟩,
    (continuous_subtype_val.comp (S.continuous.comp continuous_subtype_val)).subtype_mk _⟩

include E O in
private theorem openZero (D : Data g) (thin : zero S D ⊆ middle) : IsOpenEmbedding (inclusion S D) := by
  have cl : IsClosed (zero S D) := isClosed_singleton.preimage (D.smooth.continuous.comp (continuous_subtype_val.comp S.continuous))
  letI : CompactSpace (zero S D) := isCompact_iff_compactSpace.mp cl.isCompact
  have emb : IsEmbedding (inclusion S D) := ((inclusion S D).continuous.isClosedEmbedding
    (fun a b h => Subtype.ext (E.injective (Subtype.ext (congrArg (fun p : D.Curve => p.val) h))))).isEmbedding
  have hf : range (inclusion S D)=toSurface D ⁻¹' (S '' middle) := by
    ext p
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨z.val,thin z.property,rfl⟩
    · rintro ⟨z,hz,e⟩
      have he : D.f (S z).val=0 := (congrArg (fun y : surface g => D.f y.val) e).trans (congrArg Prod.snd p.property)
      exact ⟨⟨z,he⟩,Subtype.ext (congrArg (fun y : surface g => y.val) e)⟩
  exact ⟨emb,hf ▸ (midOpen S E O).preimage (continuous_subtype_val.subtype_mk _)⟩

include E O in
private theorem select : ∃ D : Data g, zero S D ⊆ middle ∧ IsOpenEmbedding (inclusion S D) ∧
    ∃ x : zero S D, ¬JoinedIn (Subtype.val '' connectedComponent x)ᶜ north south := by
  let height : C(Cylinder,ℝ) := ⟨fun p => (p.2:ℝ)-1/2,by fun_prop⟩
  obtain ⟨F,he⟩ := height.exists_extension (S.continuous.isClosedEmbedding E.injective)
  obtain ⟨f,hf,reg,near⟩:=approximate F (ε:=(1/12:ℝ)) (by norm_num)
  let D : Data g := ⟨f,hf,reg⟩
  let G : C(Cylinder,ℝ) := ⟨fun z => f (S z).val,hf.continuous.comp (continuous_subtype_val.comp S.continuous)⟩
  have dist (z : Cylinder) : |G z-((z.2:ℝ)-1/2)|<1/12 := by
    have hh:=near (S z)
    rw [Real.dist_eq,show F (S z)=height z from DFunLike.congr_fun he z] at hh
    exact hh
  have thin : zero S D ⊆ middle := by
    intro z hz
    have bounds:=abs_lt.mp (dist z)
    change G z=0 at hz; rw [hz] at bounds
    exact ⟨by linarith [bounds.2],by linarith [bounds.1]⟩
  have op:=openZero S E O D thin
  letI : LocallyPathConnectedSpace D.Curve := ChartedSpace.locallyPathConnectedSpace ℝ D.Curve
  letI : LocallyPathConnectedSpace (zero S D) := op.locallyPathConnectedSpace
  have up (z : Circle) : 0<G (z,1) := by have h:=(abs_lt.mp (dist (z,1))).1; change -(1/12:ℝ)<G (z,1)-(1-1/2) at h; linarith
  have low (z : Circle) : G (z,0)<0 := by have h:=(abs_lt.mp (dist (z,0))).2; change G (z,0)-(0-1/2)<1/12 at h; linarith
  refine ⟨D,thin,op,separating_component (isClosed_singleton.preimage G.continuous) (fun z => (up z).ne') ?_⟩
  rintro ⟨p,hp⟩
  let P:=G.comp p.toContinuousMap
  have hn : P 1<0 := by change G (p 1)<0; rw [p.target]; exact low _
  have hh : 0<P 0 := by change 0<G (p 0); rw [p.source]; exact up _
  obtain ⟨t,ht⟩:=intermediate_value_univ (1:unitInterval) 0 P.continuous ⟨hn.le,hh.le⟩
  exact hp t ht

private abbrev Ann (g : ℕ) := PartialDiffeomorph (𝓡 2) Rim.annulusModel (surface g) Rim.Annulus ∞
private theorem component_image (D : Data g) (emb : IsOpenEmbedding (inclusion S D)) (x : zero S D) :
    inclusion S D '' connectedComponent x=connectedComponent (inclusion S D x) := by
  let E := inclusion S D
  have hZ : IsClosed (zero S D) := isClosed_singleton.preimage (D.smooth.continuous.comp (continuous_subtype_val.comp (S).continuous))
  let : CompactSpace (zero S D) := isCompact_iff_compactSpace.mp hZ.isCompact
  let : LocallyConnectedSpace D.Curve := ChartedSpace.locallyConnectedSpace ℝ D.Curve
  let : LocallyConnectedSpace (zero S D) := emb.locallyConnectedSpace
  have h : IsClopen (E '' connectedComponent x) := ⟨(isClosed_connectedComponent.isCompact.image E.continuous).isClosed,
    emb.isOpenMap _ isOpen_connectedComponent⟩
  exact (E.continuous.image_connectedComponent_subset x).antisymm (h.connectedComponent_subset ⟨x,mem_connectedComponent,rfl⟩)

include E O in
/-- An intrinsic annulus and its exact coordinates in the closed strip.
The core range is the given component in cylinder coordinates. -/
private theorem in_strip (D : Data g) (thin : ∀ z : zero S D, (z.val.2:ℝ)∈Ioo (1/3:ℝ) (2/3))
    (emb : IsOpenEmbedding (inclusion S D)) (x : zero S D) :
    ∃ (B : Ann g) (C : C(Rim.Annulus,Cylinder)), B.target=univ ∧ IsOpenEmbedding C ∧
      (∀ q, B.symm q=S (C q)) ∧ (∀ q, ((C q).2:ℝ)∈Ioo (1/3:ℝ) (2/3)) ∧
      Bank.core C=Subtype.val '' connectedComponent x := by
  let p := inclusion S D x
  have eqn : toSurface D '' connectedComponent p = S '' (Subtype.val '' connectedComponent x) := by
    rw [←component_image S D emb x,image_image,image_image]
    rfl
  have inside : toSurface D '' connectedComponent p ⊆ S '' middle := by
    rw [eqn]
    rintro _ ⟨_,⟨z,_,rfl⟩,rfl⟩
    exact ⟨z.val,thin z,rfl⟩
  obtain ⟨B,full,small,_,trace,_⟩ := component_annulus D p _ (midOpen S E O) inside
  let b : C(Rim.Annulus,surface g) := ⟨B.symm,(contMDiffOn_univ.mp (full ▸ B.contMDiffOn_invFun)).continuous⟩
  have has q : b q∈S '' middle := small (B.map_target (full ▸ mem_univ q))
  have incl : range b ⊆ range S := by
    rintro _ ⟨q,rfl⟩
    obtain ⟨u,_,hu⟩:=has q
    exact ⟨u,hu⟩
  let C := coordinatesOf (S) (E) b incl
  have spec q : S (C q)=B.symm q := coordinatesOf_spec _ _ _ _ q
  have img : range C=(S) ⁻¹' B.source := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩
      change S (C q)∈B.source
      rw [spec]; exact B.map_target (full ▸ mem_univ q)
    · intro h
      refine ⟨B (S z),(E).injective ?_⟩
      exact (spec _).trans (B.left_inv h)
  have embC : IsEmbedding C := by
    apply (E).of_comp_iff.mp
    have hi : (S) ∘ C=b := funext spec
    exact hi ▸ (B.symm.toOpenPartialHomeomorph.isOpenEmbedding full).isEmbedding
  refine ⟨B,C,full,⟨embC,img ▸ B.open_source.preimage (S).continuous⟩,fun q => (spec q).symm,?_,?_⟩
  · intro q
    obtain ⟨u,hu,eqn⟩:=has q
    have k : u=C q := E.injective (eqn.trans (spec q).symm)
    exact k ▸ hu
  · apply (E).injective.image_injective
    calc S '' Bank.core C = range (fun z : Circle => B.symm (z,0)) := by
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

include E O in
/-- The actual smooth annulus with signs chosen so the north path enters
at -d and the south path leaves at +d. Angular orientation can be chosen
afterwards without altering the two endpoints at angle one. -/
private theorem realize (D : Data g) (thin : ∀ z : zero S D, (z.val.2:ℝ)∈Ioo (1/3:ℝ) (2/3))
    (emb : IsOpenEmbedding (inclusion S D)) (x : zero S D)
    (separates : ¬JoinedIn (Subtype.val '' connectedComponent x)ᶜ north south) (d : ℝ) (hd : 0<d) :
    ∃ (B : Ann g) (C : C(Rim.Annulus,Cylinder)), B.target=univ ∧ IsOpenEmbedding C ∧
      (∀ q, B.symm q=S (C q)) ∧ (∀ q, ((C q).2:ℝ)∈Ioo (1/3:ℝ) (2/3)) ∧
      Bank.core C=Subtype.val '' connectedComponent x ∧
      JoinedIn (Bank.openBand C d)ᶜ north (C (1,-d)) ∧ JoinedIn (Bank.openBand C d)ᶜ (C (1,d)) south := by
  obtain ⟨B,C,full,openC,spec,middle,core⟩ := in_strip S E O D thin emb x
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

include E O in
/-- Any closed topological strip on this smooth surface whose middle is
open contains a smoothly parametrized, signed annular chart. -/
theorem realization (d : ℝ) (hd : 0<d) : Nonempty (Realization S d) := by
  obtain ⟨D,thin,op,x,blocks⟩ := select S E O
  obtain ⟨B,C,full,openC,physical,middle,img,enter,leave⟩ := realize S E O D (fun z => thin z.property) op x blocks d hd
  let k := circleAt C
  have embk : IsEmbedding k := openC.isEmbedding.comp (isEmbedding_prodMkLeft (0:ℝ))
  have noEnds (v : unitInterval) (hv : v=0 ∨ v=1) (z : Circle) : (z,v)∉range k := by
    rintro ⟨w,hw⟩
    have h := middle (w,0)
    change k w=(z,v) at hw; change ((k w).2:ℝ)∈Ioo (1/3:ℝ) (2/3) at h
    rw [hw] at h; rcases hv with rfl|rfl <;> norm_num at h
  have sep : ¬JoinedIn (range k)ᶜ north south := by change ¬JoinedIn (Bank.core C)ᶜ north south; rwa [img]
  obtain ⟨b,⟨hom⟩⟩ := CircleSlope.of_homology (angular.comp k)
    (primitive k embk (noEnds 1 (Or.inr rfl)) (noEnds 0 (Or.inl rfl)) sep)
  let α := CircleSlope.reparam b
  let T := α.prodCongr (Diffeomorph.refl 𝓘(ℝ,ℝ) ℝ ∞)
  let B' := B.trans T.symm.toPartialDiffeomorph
  let C' : C(Rim.Annulus,Cylinder) := C.comp ⟨T,T.continuous⟩
  have bands : mid d C'=Bank.openBand C d := by
    ext z; constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨T q,⟨mem_univ _,hq.2⟩,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨T.symm q,⟨mem_univ _,hq.2⟩,congrArg C (T.apply_symm_apply q)⟩
  have atOne (u : ℝ) : C' (1,u)=C (1,u) := congrArg C (Prod.ext (CircleSlope.reparam_one b) rfl)
  refine ⟨⟨B',eq_univ_of_forall (fun q => ⟨mem_univ _,full ▸ mem_univ _⟩),C',
    fun q => physical (T q),fun q => middle (T q),hom,?_,?_⟩⟩
  · rw [bands,atOne]; exact enter
  · rw [bands,atOne]; exact leave

theorem odd (r : ℕ) (d : ℝ) (hd : 0<d) :
    Nonempty (Realization (FirstOddStrip.annulus r) d) :=
  realization _ (FirstOddStrip.embedding r) (FirstOddStrip.open_middle r) d hd

end EmbeddedSurfaces.Geometry.SmoothStrip
#print axioms EmbeddedSurfaces.Geometry.SmoothStrip.realization
#print axioms EmbeddedSurfaces.Geometry.SmoothStrip.odd
