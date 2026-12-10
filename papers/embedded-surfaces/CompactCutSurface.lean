import ArcMarkedHomeomorphism
import EmbeddedSurfaces.Geometry.SeedBoundaryCircles

/-! Ordinary surface topology for the actual compact annular cut. Its
frontier consists of its two parametrized banks. Near each bank the
cut admits half-plane coordinates, and it inherits plane coordinates
at all other points. -/
noncomputable section
open Set Function Topology Manifold
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
namespace CutSurface
variable {S : ClosedOriented 2} (A : Site S)
local notation "R" => (A.cutoff.d+1)
local notation "cut" => compactCut A
abbrev Ray := ↥(Ici (0:ℝ))

theorem compact_hausdorff : CompactSpace cut ∧ T2Space cut :=
  ⟨isCompact_iff_compactSpace.mp (AnnularCut.Compact.compact A.cylinder A.cylinder_open A.cutoff.d),inferInstance⟩

theorem connected (core : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ) : PathConnectedSpace cut := by
  let j:=A.cylinder
  let _ := isPathConnected_iff_pathConnectedSpace.mp (AnnularCut.thick_connected j A.cylinder_open A.cutoff.d A.cutoff.hd.le core)
  let r := AnnularCut.Compact.retract j A.cylinder_open A.cutoff.d A.cutoff.hd.le
  have sur : Surjective r := fun x=>⟨AnnularCut.Compact.inclusion j A.cutoff.d x,AnnularCut.Compact.retract_fixed j A.cylinder_open A.cutoff.d A.cutoff.hd.le x⟩
  exact sur.pathConnectedSpace r.continuous

private def liftRay (b : Bool) (r : Ray) : ℝ := if b then R+r.val else -(R+r.val)
private theorem liftRay_emb (b : Bool) : IsEmbedding (liftRay A b) := by
  have h := (Homeomorph.addLeft R).isEmbedding.comp (IsEmbedding.subtypeVal (p:=fun x : ℝ=>x∈Ici 0))
  cases b
  · exact (Homeomorph.neg ℝ).isEmbedding.comp h
  · exact h

private theorem location (z : Circle) (u : ℝ) : A.cylinder (z,u)∈cut ↔ u∉Ioo (-R) R := by
  change A.cylinder (z,u)∉A.cylinder '' (univ ×ˢ Ioo (-R) R) ↔ _
  constructor
  · exact fun hn hu=>hn ⟨(z,u),⟨mem_univ _,hu⟩,rfl⟩
  · rintro hu ⟨p,hp,eqn⟩
    obtain rfl := A.cylinder_open.injective eqn
    exact hu hp.2

private theorem bank_in (b : Bool) (p : Circle×Ray) : A.cylinder (p.1,liftRay A b p.2)∈cut := by
  rw [location]
  have hu := p.2.property
  change 0≤p.2.val at hu
  cases b <;> simp only [liftRay,Bool.false_eq_true,ite_false,ite_true,mem_Ioo] <;> rintro ⟨lo,hi⟩ <;> linarith

def collar (b : Bool) : C(Circle×Ray,cut) :=
  ⟨fun p => ⟨A.cylinder (p.1,liftRay A b p.2),bank_in A b p⟩,
    (A.cylinder.continuous.comp (continuous_fst.prodMk ((liftRay_emb A b).continuous.comp continuous_snd))).subtype_mk _⟩

def bankCircle (b : Bool) : C(Circle,cut) :=
  (collar A b).comp ((ContinuousMap.id Circle).prodMk (.const _ ⟨0,show (0:ℝ)≤0 by norm_num⟩))

theorem bank_value (b : Bool) (z : Circle) : (bankCircle A b z).val=A.cylinder (z,ArcMarkedBanks.height A.cutoff.d b) := by
  change A.cylinder (z,liftRay A b ⟨0,show (0:ℝ)≤0 by norm_num⟩)=_
  cases b <;> simp [liftRay,ArcMarkedBanks.height,neg_add] <;> congr 2 <;> ring

private def half (b : Bool) : Set Annulus := if b then {p | 0<p.2} else {p|p.2<0}
private theorem collar_range (b : Bool) : range (collar A b) = Subtype.val ⁻¹' (A.cylinder '' half b) := by
  ext x
  have pos : 0<R := by linarith [A.cutoff.hd]
  constructor
  · rintro ⟨⟨z,y⟩,rfl⟩
    refine ⟨(z,liftRay A b y),?_,rfl⟩
    have nonneg:=y.property
    change 0≤y.val at nonneg
    cases b <;> simp [half,liftRay] <;> linarith
  · rintro ⟨⟨z,t⟩,ht,eqn⟩
    have outside := (location A z t).mp (eqn ▸ x.property)
    cases b
    · change t<0 at ht
      have side : t≤ -R := le_of_not_gt (fun hn=>outside ⟨hn,ht.trans pos⟩)
      exact ⟨(z,⟨-t-R,by change 0≤ -t-R;linarith⟩),Subtype.ext ((congrArg (fun u=>A.cylinder (z,u)) (show liftRay A false ⟨-t-R,by change 0≤ -t-R;linarith⟩=t by simp [liftRay] <;> ring)).trans eqn)⟩
    · change 0<t at ht
      have side : R≤t := le_of_not_gt (fun hn=>outside ⟨(neg_lt_zero.mpr pos).trans ht,hn⟩)
      exact ⟨(z,⟨t-R,by change 0≤t-R;linarith⟩),Subtype.ext ((congrArg (fun u=>A.cylinder (z,u)) (show liftRay A true ⟨t-R,by change 0≤t-R;linarith⟩=t by simp [liftRay])).trans eqn)⟩

theorem collar_open (b : Bool) : IsOpenEmbedding (collar A b) := by
  have he : IsEmbedding (collar A b) :=
    (A.cylinder_open.isEmbedding.comp ((IsEmbedding.id (X:=Circle)).prodMap (liftRay_emb A b))).codRestrict _ _
  constructor
  · exact he
  · rw [collar_range]
    apply continuous_subtype_val.isOpen_preimage
    apply A.cylinder_open.isOpenMap
    cases b
    · exact isOpen_lt continuous_snd continuous_const
    · exact isOpen_lt continuous_const continuous_snd

theorem bank_embedded (b : Bool) : IsEmbedding (bankCircle A b) :=
  (collar_open A b).isEmbedding.comp (isEmbedding_prodMkLeft (⟨0,show (0:ℝ)≤0 by norm_num⟩ : Ray))

theorem banks_disjoint : Disjoint (range (bankCircle A false)) (range (bankCircle A true)) := by
  apply disjoint_left.mpr
  rintro x ⟨z,rfl⟩ ⟨w,eqn⟩
  have u := congrArg Prod.snd (A.cylinder_open.injective (((bank_value A true w).symm.trans (congrArg Subtype.val eqn)).trans (bank_value A false z)))
  change A.cutoff.d+1= -A.cutoff.d-1 at u
  linarith [A.cutoff.hd]

theorem interior_eq : interior cut = (AnnularCut.removed A.cylinder R)ᶜ := by
  change interior (A.cylinder '' (univ ×ˢ Ioo (-R) R))ᶜ = _
  rw [interior_compl]
  apply congrArg compl
  have pos : -R<R := by linarith [A.cutoff.hd]
  change closure (A.cylinder '' (univ ×ˢ Ioo (-R) R)) = A.cylinder '' (univ ×ˢ Icc (-R) R)
  apply Subset.antisymm
  · apply closure_minimal (image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
    exact ((isCompact_univ.prod isCompact_Icc).image A.cylinder.continuous).isClosed
  · have eqn : closure ((univ : Set Circle) ×ˢ Ioo (-R) R)=univ ×ˢ Icc (-R) R := by
      rw [closure_prod_eq,closure_univ,closure_Ioo pos.ne]
    rw [←eqn]
    exact image_closure_subset_closure_image A.cylinder.continuous

theorem frontier_eq : frontier cut = (Subtype.val '' range (bankCircle A false)) ∪
    (Subtype.val '' range (bankCircle A true)) := by
  rw [frontier, (AnnularCut.Compact.closed A.cylinder A.cylinder_open A.cutoff.d).closure_eq,interior_eq]
  ext y
  constructor
  · rintro ⟨hy,out⟩
    obtain ⟨⟨z,t⟩,ht,rfl⟩ := not_not.mp out
    have outside := (location A z t).mp hy
    by_cases l : t= -R
    · left; exact ⟨_,⟨z,rfl⟩,by rw [bank_value,l];congr 2;unfold ArcMarkedBanks.height;simp;ring⟩
    · right
      have eqn : t=R := le_antisymm ht.2.2 (le_of_not_gt (fun h=>outside ⟨lt_of_le_of_ne ht.2.1 (Ne.symm l),h⟩))
      exact ⟨_,⟨z,rfl⟩,by rw [bank_value,eqn];rfl⟩
  · rintro (⟨_,⟨z,rfl⟩,rfl⟩|⟨_,⟨z,rfl⟩,rfl⟩)
    all_goals
      refine ⟨(bankCircle A _ z).property,fun hn=>hn ?_⟩
      rw [bank_value]
    · exact ⟨_,⟨mem_univ _,by change -R≤ -A.cutoff.d-1 ∧ -A.cutoff.d-1≤R;constructor <;> linarith [A.cutoff.hd]⟩,rfl⟩
    · exact ⟨_,⟨mem_univ _,by change -R≤R ∧ R≤R;constructor <;> linarith [A.cutoff.hd]⟩,rfl⟩


/-- A chart onto an open subset of the two-dimensional half-plane. The
point on the parametrized boundary is sent to height zero. -/
theorem boundary_chart (b : Bool) (z : Circle) :
    ∃ c : OpenPartialHomeomorph cut (Euclid 1 × Ray), bankCircle A b z∈c.source ∧
      c (bankCircle A b z)=((chartAt (Euclid 1) z) z,⟨0,show (0:ℝ)≤0 by norm_num⟩) := by
  let zero : Ray := ⟨0,show (0:ℝ)≤0 by norm_num⟩
  let _ : Nonempty (Circle×Ray) := ⟨(z,zero)⟩
  let e := (collar_open A b).toOpenPartialHomeomorph (collar A b)
  let f := (chartAt (Euclid 1) z).prod (OpenPartialHomeomorph.refl Ray)
  have he : (z,zero)∈e.source := mem_univ _
  have bankE : bankCircle A b z=e (z,zero) := rfl
  have mark : e.symm (bankCircle A b z)=(z,zero) := bankE ▸ e.left_inv he
  refine ⟨e.symm.trans f,⟨bankE ▸ e.map_source he,?_⟩,?_⟩
  · change e.symm (bankCircle A b z)∈f.source
    rw [mark]
    exact ⟨mem_chart_source ..,mem_univ _⟩
  · change f (e.symm (bankCircle A b z))=_
    rw [mark];rfl

/-- Away from the two banks one can use the original two-dimensional
surface chart, restricted to the open interior of the compact cut. -/
theorem interior_chart (x : cut) (inside : x.val∈interior cut) :
    ∃ c : OpenPartialHomeomorph cut (Euclid 2), x∈c.source ∧ c x=(chartAt (Euclid 2) x.val) x.val := by
  let U := interior cut
  let q : U := ⟨x.val,inside⟩
  let _ : Nonempty U := ⟨q⟩
  let inc := Set.inclusion (interior_subset (s:=cut))
  have hi : IsOpenEmbedding inc :=
    IsOpenEmbedding.inclusion interior_subset (isOpen_interior.preimage continuous_subtype_val)
  let e := hi.toOpenPartialHomeomorph inc
  let w := isOpen_interior.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph ((↑) : U→S.carrier)
  let f := chartAt (Euclid 2) x.val
  have h₀ : q∈e.source := mem_univ _
  have er : e q=x := Subtype.ext rfl
  have eh : e.symm x=q := er ▸ e.left_inv h₀
  refine ⟨e.symm.trans (w.trans f),⟨er ▸ e.map_source h₀,?_⟩,?_⟩
  · change e.symm x∈(w.trans f).source
    rw [eh]; exact ⟨mem_univ _,mem_chart_source ..⟩
  · change f (w (e.symm x))=_
    rw [eh]; rfl

/-- Every point of the cut has one of these charts. At every non-interior
point the bank and its circle parameter are unique. -/
theorem bank_or_interior (x : cut) : x.val∈interior cut ∨
    ∃! p : Bool×Circle,bankCircle A p.1 p.2=x := by
  by_cases h : x.val∈interior cut
  · exact Or.inl h
  right
  have hx : x.val∈frontier cut := ⟨subset_closure x.property,h⟩
  rw [frontier_eq] at hx
  have unique {b c : Bool} {z w : Circle} (e : bankCircle A b z=bankCircle A c w) :
      (b,z)=(c,w) := by
    cases b <;> cases c
    · exact Prod.ext rfl ((bank_embedded A false).injective e)
    · exact ((Set.disjoint_left.mp (banks_disjoint A)) (mem_range_self z) (e.symm ▸ mem_range_self w)).elim
    · exact ((Set.disjoint_left.mp (banks_disjoint A)) (mem_range_self w) (e ▸ mem_range_self z)).elim
    · exact Prod.ext rfl ((bank_embedded A true).injective e)
  rcases hx with ⟨y,⟨z,rfl⟩,hy⟩|⟨y,⟨z,rfl⟩,hy⟩
  · exact ⟨(false,z),Subtype.ext hy,fun v hv=>unique (hv.trans (Subtype.ext hy).symm)⟩
  · exact ⟨(true,z),Subtype.ext hy,fun v hv=>unique (hv.trans (Subtype.ext hy).symm)⟩


/-- The actual compact cut supports a single ordinary topological atlas
over the half-plane, with its inherited second-countable topology. -/
theorem cut_atlas : SecondCountableTopology cut ∧ Nonempty (ChartedSpace (Euclid 1 × Ray) cut) := by
  classical
  have place (x : cut) : ∃ c : OpenPartialHomeomorph cut (Euclid 1 × Ray),x∈c.source := by
    rcases bank_or_interior A x with interior|⟨⟨b,z⟩,eqn,_⟩
    · obtain ⟨c,hc,_⟩:=interior_chart A x interior
      let L : Euclid 2 ≃L[ℝ] Euclid 1 × ℝ := ContinuousLinearEquiv.ofFinrankEq
        (by simp [Euclid,Module.finrank_prod])
      let e := L.toHomeomorph.trans ((Homeomorph.refl (Euclid 1)).prodCongr Real.expOrderIso.toHomeomorph)
      let j := Set.inclusion (Set.Ioi_subset_Ici_self (a:=(0:ℝ)))
      have hj : IsOpenEmbedding j := IsOpenEmbedding.inclusion _ (isOpen_Ioi.preimage continuous_subtype_val)
      let _ : Nonempty (Euclid 1 × (Ioi (0:ℝ))) := ⟨(0,⟨1,by norm_num⟩)⟩
      let k := (IsOpenEmbedding.id (X:=Euclid 1)).prodMap hj
      let f := k.toOpenPartialHomeomorph (Prod.map id j)
      refine ⟨(c.trans e.toOpenPartialHomeomorph).trans f,⟨⟨hc,mem_univ _⟩,mem_univ _⟩⟩
    · obtain ⟨c,hit,_⟩:=boundary_chart A b z
      exact ⟨c,eqn ▸ hit⟩
  choose c hit using place
  exact ⟨inferInstance,⟨{atlas:=range c,chartAt:=c,mem_chart_source:=hit,chart_mem_atlas:=mem_range_self}⟩⟩

/-- Already available topological data of the standard compact comparison
page. Its marked polygonal perimeter has exactly two circle components. -/
theorem model_page (r : ℕ) : CompactSpace (Seed.ProductMarking.Page (2*r+1)) ∧
    T2Space (Seed.ProductMarking.Page (2*r+1)) ∧ PathConnectedSpace (Seed.ProductMarking.Page (2*r+1)) ∧
    Nonempty (Seed.PageBoundary.perimeter (2*r+1) ≃ₜ Fin 2 × Circle) := by
  let _ : CompactSpace Seed.HeightBall.Square := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Seed.Plane) 1)
  let _ : PathConnectedSpace Seed.HeightBall.Square := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0:Seed.Plane) 1).isPathConnected (Metric.nonempty_closedBall.mpr zero_le_one))
  let e : Seed.CircuitIndex.Color (2*r+1) ≃ Fin 2 := finCongr (by omega)
  exact ⟨inferInstance,Seed.PerimeterArcs.page_t2 _,inferInstance,
    ⟨(Seed.BoundaryCircles.equivalence _ (by omega)).trans
      ((Homeomorph.ofDiscrete e).prodCongr (AddCircle.homeomorphCircle one_ne_zero))⟩⟩

end CutSurface
end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CutSurface.compact_hausdorff
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CutSurface.connected
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CutSurface.collar_open
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CutSurface.bank_embedded
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CutSurface.frontier_eq
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CutSurface.bank_or_interior
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CutSurface.boundary_chart
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CutSurface.interior_chart

#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CutSurface.cut_atlas
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CutSurface.model_page
