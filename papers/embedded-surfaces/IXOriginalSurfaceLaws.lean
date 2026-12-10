import IXModelSymmetry

/-! Ordinary hypotheses imply the literal unmarked cut, unmarked slit
and one-boundary slit-extension interfaces, including arbitrary topological
open annuli in a closed oriented surface. -/
noncomputable section
open Set Function Topology Manifold
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace EmbeddedSurfaces.Geometry.PhaseIX.Bordered
open SurfaceBanks SurfaceSlit Rim Rim.History Rim.History.ArcMarked Seed Seed.PageBoundary PhaseVIII
open private local_from_region from IXBordered
open private body_boundary from VIIIBoundaryClassification
open private Characters.improve from IXSlitGenus
namespace AnnularBody
variable {S : ClosedOriented 2} (j : C(Annulus,S.carrier)) (emb : IsOpenEmbedding j) (d : ℝ) (hd : 0<d)
private abbrev Ray := CutSurface.Ray
local notation "R" => (d+1)
local notation "cut" => AnnularCut.Compact.body j d

private def liftRay (b : Bool) (r : Ray) : ℝ := if b then R+r.val else -(R+r.val)
private theorem liftRay_emb (b : Bool) : IsEmbedding (liftRay d b) := by
  have h := (Homeomorph.addLeft R).isEmbedding.comp (IsEmbedding.subtypeVal (p:=fun x : ℝ=>x∈Ici 0))
  cases b
  · exact (Homeomorph.neg ℝ).isEmbedding.comp h
  · exact h

include emb in
private theorem location (z : Circle) (u : ℝ) : j (z,u)∈cut ↔ u∉Ioo (-R) R := by
  change j (z,u)∉j '' (univ ×ˢ Ioo (-R) R) ↔ _
  constructor
  · exact fun hn hu=>hn ⟨(z,u),⟨mem_univ _,hu⟩,rfl⟩
  · rintro hu ⟨p,hp,eqn⟩
    obtain rfl := emb.injective eqn
    exact hu hp.2

include emb in
private theorem bank_in (b : Bool) (p : Circle×Ray) : j (p.1,liftRay d b p.2)∈cut := by
  rw [location j emb d]
  have hu := p.2.property
  change 0≤p.2.val at hu
  cases b <;> simp only [liftRay,Bool.false_eq_true,ite_false,ite_true,mem_Ioo] <;> rintro ⟨lo,hi⟩ <;> linarith

private def collar (b : Bool) : C(Circle×Ray,cut) :=
  ⟨fun p => ⟨j (p.1,liftRay d b p.2),bank_in j emb d b p⟩,
    (j.continuous.comp (continuous_fst.prodMk ((liftRay_emb d b).continuous.comp continuous_snd))).subtype_mk _⟩

private def half (b : Bool) : Set Annulus := if b then {p | 0<p.2} else {p|p.2<0}
include hd in
private theorem collar_range (b : Bool) : range (collar j emb d b) = Subtype.val ⁻¹' (j '' half b) := by
  ext x
  have pos : 0<R := by linarith [hd]
  constructor
  · rintro ⟨⟨z,y⟩,rfl⟩
    refine ⟨(z,liftRay d b y),?_,rfl⟩
    have nonneg:=y.property
    change 0≤y.val at nonneg
    cases b
    · exact neg_lt_zero.mpr (add_pos_of_pos_of_nonneg pos nonneg)
    · exact add_pos_of_pos_of_nonneg pos nonneg
  · rintro ⟨⟨z,t⟩,ht,eqn⟩
    have outside := (location j emb d z t).mp (eqn ▸ x.property)
    cases b
    · change t<0 at ht
      have side : t≤ -R := le_of_not_gt (fun hn=>outside ⟨hn,ht.trans pos⟩)
      exact ⟨(z,⟨-t-R,by change 0≤ -t-R;linarith⟩),Subtype.ext ((congrArg (fun u=>j (z,u)) (show liftRay d false ⟨-t-R,by change 0≤ -t-R;linarith⟩=t by simp [liftRay])).trans eqn)⟩
    · change 0<t at ht
      have side : R≤t := le_of_not_gt (fun hn=>outside ⟨(neg_lt_zero.mpr pos).trans ht,hn⟩)
      exact ⟨(z,⟨t-R,by change 0≤t-R;linarith⟩),Subtype.ext ((congrArg (fun u=>j (z,u)) (show liftRay d true ⟨t-R,by change 0≤t-R;linarith⟩=t by simp [liftRay])).trans eqn)⟩

include hd in
private theorem collar_open (b : Bool) : IsOpenEmbedding (collar j emb d b) := by
  have he : IsEmbedding (collar j emb d b) :=
    (emb.isEmbedding.comp ((IsEmbedding.id (X:=Circle)).prodMap (liftRay_emb d b))).codRestrict _ _
  constructor
  · exact he
  · rw [collar_range j emb d hd]
    apply continuous_subtype_val.isOpen_preimage
    apply emb.isOpenMap
    cases b
    · exact isOpen_lt continuous_snd continuous_const
    · exact isOpen_lt continuous_const continuous_snd

include hd in
private theorem interior_eq : interior cut = (AnnularCut.removed j R)ᶜ := by
  change interior (j '' (univ ×ˢ Ioo (-R) R))ᶜ = _
  rw [interior_compl]
  apply congrArg compl
  have pos : -R<R := by linarith [hd]
  change closure (j '' (univ ×ˢ Ioo (-R) R)) = j '' (univ ×ˢ Icc (-R) R)
  apply Subset.antisymm
  · apply closure_minimal (image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
    exact ((isCompact_univ.prod isCompact_Icc).image j.continuous).isClosed
  · have eqn : closure ((univ : Set Circle) ×ˢ Ioo (-R) R)=univ ×ˢ Icc (-R) R := by
      rw [closure_prod_eq,closure_univ,closure_Ioo pos.ne]
    rw [←eqn]
    exact image_closure_subset_closure_image j.continuous

include hd in
private theorem boundary_chart (b : Bool) (z : Circle) :
    ∃ c : OpenPartialHomeomorph cut (Euclid 1 × Ray), bankCircle j emb d b z∈c.source ∧
      c (bankCircle j emb d b z)=((chartAt (Euclid 1) z) z,⟨0,show (0:ℝ)≤0 by norm_num⟩) := by
  let zero : Ray := ⟨0,show (0:ℝ)≤0 by norm_num⟩
  let _ : Nonempty (Circle×Ray) := ⟨(z,zero)⟩
  let e := (collar_open j emb d hd b).toOpenPartialHomeomorph (collar j emb d b)
  let f := (chartAt (Euclid 1) z).prod (OpenPartialHomeomorph.refl Ray)
  have he : (z,zero)∈e.source := mem_univ _
  have bankE : bankCircle j emb d b z=e (z,zero) := by
    apply Subtype.ext; change j (z,ArcMarkedBanks.height d b)=j (z,liftRay d b zero)
    cases b <;> simp [zero,ArcMarkedBanks.height,liftRay]; ring_nf
  have mark : e.symm (bankCircle j emb d b z)=(z,zero) := bankE ▸ e.left_inv he
  refine ⟨e.symm.trans f,⟨bankE ▸ e.map_source he,?_⟩,?_⟩
  · change e.symm (bankCircle j emb d b z)∈f.source
    rw [mark]
    exact ⟨mem_chart_source ..,mem_univ _⟩
  · change f (e.symm (bankCircle j emb d b z))=_
    rw [mark];rfl


include hd in
/-- The compact body of a nonseparating annular cut has its literal two
circles as boundary and carries the inherited orientation on its interior. -/
theorem surface (conn : IsPathConnected (range (AnnularCut.core j))ᶜ) (ori : FundamentalClassTheorem) :
    Surface (bankCircle j emb d) := by
  let f : C(cut,S.carrier):=⟨Subtype.val,continuous_subtype_val⟩
  have reg (x : cut) : x∉edge (bankCircle j emb d) ↔ f x∈interior (range f) := by
    change _ ↔ x.val∈interior (range ((↑):cut→S.carrier))
    rw [Subtype.range_coe,interior_eq j d hd]
    change ¬ _ ↔ ¬ _
    apply not_congr
    rw [←body_boundary j emb d hd x]
    constructor
    · rintro (h|h); exact ⟨false,h⟩; exact ⟨true,h⟩
    · rintro ⟨b,h⟩; cases b; exact Or.inl h; exact Or.inr h
  have loc:=local_from_region (S:=S) f IsEmbedding.subtypeVal _ reg ori
  let _ := isPathConnected_iff_pathConnectedSpace.mp (AnnularCut.thick_connected j emb d hd.le conn)
  let ret := AnnularCut.Compact.retract j emb d hd.le
  have onto : Surjective ret := fun x=>⟨AnnularCut.Compact.inclusion j d x,AnnularCut.Compact.retract_fixed j emb d hd.le x⟩
  refine ⟨isCompact_iff_compactSpace.mp (AnnularCut.Compact.compact j emb d),inferInstance,
    onto.pathConnectedSpace ret.continuous,bank_embedded j emb d,?_,loc.1,?_,loc.2⟩
  · apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,eqn⟩
    have e:=congrArg Prod.snd (emb.injective (congrArg Subtype.val eqn))
    change d+1= -d-1 at e; linarith
  · intro b z
    obtain ⟨c,cs,cv⟩:=boundary_chart j emb d hd b z
    exact ⟨c,cs,congrArg (fun a:Euclid 1×Ray=>a.2.val) cv⟩

end AnnularBody

theorem unparametrized (S : ClosedOriented 2) (normal : NormalForms) (ori : FundamentalClassTheorem)
    (circles : PageRegion.JordanBicollars) : Unparametrized S := by
  intro j emb d hd conn
  exact identify (classify_two normal) _ (AnnularBody.surface j emb d hd conn ori) (page ori circles)

/-- Either orientation on the sole boundary of a compact slit extends. -/
theorem slit_extension (ori : FundamentalClassTheorem) (circles : PageRegion.JordanBicollars)
    (boundary : BoundaryTheorem) : SlitExtension := by
  intro r J apart f
  obtain ⟨ord,⟨c⟩⟩:=Atlas.ordinary ori circles r J apart
  exact Characters.improve boundary ord c (Homeomorph.refl _) (by simp) f

open private Characters.single Characters.all_boundary Characters.equal_rank from IXSlitGenus

/-- For two arbitrary proper strips joining distinct banks of one page,
the two slit surfaces are homeomorphic as compact pairs. No prescribed
homeomorphism of their boundary circles is needed. -/
theorem slit_pairs (normal : NormalForms) (ori : FundamentalClassTheorem)
    (circles : PageRegion.JordanBicollars) : UnmarkedSlits := by
  intro r J K dj dk
  let pg:=CutSurface.model_page r
  let :=pg.1; let :=pg.2.1; let :=pg.2.2.1
  let E:=(Reflection.bankParam r).symm
  have dj':=Atlas.distinct r J dj
  have dk':=Atlas.distinct r K dk
  obtain ⟨oj,⟨rJ⟩⟩:=Atlas.ordinary ori circles r J dj
  obtain ⟨ok,⟨rK⟩⟩:=Atlas.ordinary ori circles r K dk
  obtain ⟨M,cases,ranks⟩:=normal
  obtain ⟨m,j,hj⟩:=cases J.cut J.boundary oj 1 (by decide) (Characters.single rJ)
  obtain ⟨n,k,hk⟩:=cases K.cut K.boundary ok 1 (by decide) (Characters.single rK)
  let a:= (SlitRetraction.slit J).trans j.toHomotopyEquiv
  let b:= (SlitRetraction.slit K).trans k.toHomotopyEquiv
  obtain ⟨f⟩:=ranks 1 (by decide) m (a (Characters.base J))
  obtain ⟨g⟩:=ranks 1 (by decide) n (b (Characters.base K))
  have eqr:=Characters.equal_rank E dj' dk' ((RimIncidence.loopEquiv a (Characters.base J)).trans f)
    ((RimIncidence.loopEquiv b (Characters.base K)).trans g)
  have eqmn : m=n := by omega
  subst n
  have side : j '' J.boundary = k '' K.boundary := by
    rw [←Characters.all_boundary rJ,←Characters.all_boundary rK,hj 0,hk 0]
  refine ⟨j.trans k.symm,fun x=>?_⟩
  calc
    x∈J.boundary ↔ j x∈j '' J.boundary := j.injective.mem_set_image.symm
    _ ↔ j x∈k '' K.boundary := by rw [side]
    _ ↔ k.symm (j x)∈K.boundary := by
      rw [←k.injective.mem_set_image,k.apply_symm_apply]

end EmbeddedSurfaces.Geometry.PhaseIX.Bordered
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.AnnularBody.surface
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.unparametrized
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.slit_extension

#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.slit_pairs
