import SeparatingComponent
/-! A single circle separating the ends of a closed annulus has primitive
angular class. Extension to a small neighborhood gives a proof without
Schoenflies or a classification of complementary domains. -/
noncomputable section
open Set Function Topology CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace EmbeddedSurfaces.Geometry.AnnulusSeparator
open MarkedAnnulusPaths
private theorem end_path (z : Circle) (t : unitInterval) {K : Set Cylinder}
    (away : ∀ a, (a,t)∉K) : JoinedIn Kᶜ ((1:Circle),t) (z,t) := by
  let p := PathConnectedSpace.somePath (1:Circle) z
  exact ⟨p.prod (Path.refl t),fun s => away (p s)⟩

/-- Every open neighborhood of one end-separating closed set alone
carries the full angular homology of the annulus. -/
theorem separating_neighborhood {K W : Set Cylinder} (cl : IsClosed K)
    (top : ∀ z : Circle, (z,(1:unitInterval))∉K) (bot : ∀ z : Circle, (z,(0:unitInterval))∉K)
    (sep : ¬JoinedIn Kᶜ north south) (op : IsOpen W) (inc : K⊆W) :
    Surjective (push 1 (angular.comp (ContinuousMap.subtypeVal W))) := by
  letI : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace Circle := ChartedSpace.locallyPathConnectedSpace (Euclid 1) Circle
  let A := pathComponentIn Kᶜ north
  let B := Kᶜ ∩ Aᶜ
  have oA : IsOpen A := cl.isOpen_compl.pathComponentIn north
  have oB : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have oo := cl.isOpen_compl.pathComponentIn x
    apply Filter.mem_of_superset (oo.mem_nhds (show x∈pathComponentIn Kᶜ x from JoinedIn.refl hx.1))
    intro y hy
    exact ⟨hy.mem.2,fun ay => hx.2 (ay.trans hy.symm)⟩
  let U := W ∪ A
  let V := W ∪ B
  have cov : U ∪ V = univ := by
    apply eq_univ_of_forall; intro x
    by_cases h:x∈K
    · exact Or.inl (Or.inl (inc h))
    · by_cases j:x∈A
      · exact Or.inl (Or.inr j)
      · exact Or.inr (Or.inr ⟨h,j⟩)
  have eqn : U ∩ V=W := by
    ext x
    exact ⟨fun ⟨ha,hb⟩ => ha.elim id (fun a => hb.elim id (fun b => (b.2 a).elim)),fun h => ⟨Or.inl h,Or.inl h⟩⟩
  have h := band_surjective (U:=U) (V:=V) (op.union oA) (op.union oB) cov
    (fun z => Or.inr (end_path z 1 top))
    (fun z => Or.inr ⟨bot z,fun h => sep (h.trans (end_path z 0 bot).symm)⟩) 1
  rwa [eqn] at h

/-- A circle-valued map on a closed subset extends over a neighborhood. -/
theorem extend_circle {X : Type} [TopologicalSpace X] [NormalSpace X] {Z : Set X}
    (closed : IsClosed Z) (e : C(Z,Circle)) :
    ∃ W : Set X, IsOpen W ∧ ∃ inc : Z⊆W, ∃ E : C(W,Circle), ∀ z : Z, E ⟨z.val,inc z.property⟩=e z := by
  letI : TietzeExtension ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  let F : C(Z,ℂ) := ⟨fun x => (e x : ℂ),continuous_subtype_val.comp e.continuous⟩
  obtain ⟨G,eqn⟩ := F.exists_restrict_eq closed
  have agree (z : Z) : G z.val=(e z:ℂ) := DFunLike.congr_fun eqn z
  let W := G ⁻¹' {0}ᶜ
  have inc : Z⊆W := fun x hx => by change G x ≠0; rw [agree ⟨x,hx⟩]; exact Circle.coe_ne_zero _
  let E : C(W,Circle) := {
    toFun := fun x => ⟨‖G x.val‖⁻¹ • G x.val,by
      change dist (‖G x.val‖⁻¹ • G x.val) 0=1
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property)]⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact ((G.continuous.comp continuous_subtype_val).norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul (G.continuous.comp continuous_subtype_val) }
  refine ⟨W,isOpen_compl_singleton.preimage G.continuous,inc,E,fun z => Subtype.ext ?_⟩
  change ‖G z.val‖⁻¹ • G z.val=(e z:ℂ)
  simp [agree]

/-- The map from the embedded separating circle to the marking circle has
surjective integral first homology, for either orientation of the core. -/
theorem primitive (c : C(Circle,Cylinder)) (emb : IsEmbedding c)
    (top : ∀ z : Circle, (z,(1:unitInterval))∉range c) (bot : ∀ z : Circle, (z,(0:unitInterval))∉range c)
    (sep : ¬JoinedIn (range c)ᶜ north south) : Surjective (Seed.hOne (angular.comp c)) := by
  let h := emb.toHomeomorph
  have closed := (isCompact_range c.continuous).isClosed
  obtain ⟨W,op,inc,L,agree⟩ := extend_circle closed (h.symm : C(_, _))
  let e := (angular.comp c).comp L
  let a := angular.comp (ContinuousMap.subtypeVal W)
  let ratio : C(W,Circle) := a / e
  let P := {x : W | ((ratio x):ℂ) ∈ Complex.slitPlane}
  have openP : IsOpen P := Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp ratio.continuous)
  let V := Subtype.val '' P
  have openV : IsOpen V := op.isOpenMap_subtype_val _ openP
  have sub : range c⊆V := by
    intro x hx
    refine ⟨⟨x,inc hx⟩,?_,rfl⟩
    have eqn := congrArg Subtype.val (h.apply_symm_apply (⟨x,hx⟩ : range c))
    change c (h.symm ⟨x,hx⟩)=x at eqn
    change ((angular x / angular (c (L ⟨x,inc hx⟩)) : Circle):ℂ) ∈ Complex.slitPlane
    have equal : c (L ⟨x,inc hx⟩)=x := (congrArg c (agree ⟨x,hx⟩)).trans eqn
    rw [equal]; simp
  have vis : V⊆W := fun _ ⟨y,_,e⟩ => e ▸ y.property
  let I := ContinuousMap.inclusion vis
  let R := ratio.comp I
  have slit (x : V) : ((R x):ℂ)∈Complex.slitPlane := by
    obtain ⟨y,hy,eqn⟩ := x.property
    change I x∈P
    exact (show y=I x from Subtype.ext eqn) ▸ hy
  let arg : C(V,ℝ) := ⟨fun x => ((R x):ℂ).arg,
    Complex.continuousOn_arg.comp_continuous (continuous_subtype_val.comp R.continuous) slit⟩
  let H : (e.comp I).Homotopy (a.comp I) := {
    toFun := fun p => Circle.exp (p.1.val * arg p.2) * e (I p.2)
    continuous_toFun := by fun_prop
    map_zero_left := by intro x; simp
    map_one_left := by
      intro x; change Circle.exp ((1:ℝ)*((R x):ℂ).arg) * e (I x)=a (I x)
      rw [one_mul,Circle.exp_arg]; exact div_mul_cancel .. }
  have eqn := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f:=TopCat.ofHom (e.comp I)) (g:=TopCat.ofHom (a.comp I)) H (ModuleCat.of ℤ ℤ) 1
  intro v
  obtain ⟨w,hw⟩ := separating_neighborhood closed top bot sep openV sub v
  refine ⟨Seed.hOne (L.comp I) w,?_⟩
  rw [← Seed.hOne_comp]
  exact (ConcreteCategory.congr_hom eqn w).trans hw

end EmbeddedSurfaces.Geometry.AnnulusSeparator
#print axioms EmbeddedSurfaces.Geometry.AnnulusSeparator.primitive
