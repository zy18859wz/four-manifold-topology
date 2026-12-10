import AnnularSeparation

/-! A single compact component of the actual regular separator separates
the two marked ends. This does not use the Jordan curve theorem. -/
noncomputable section
open Set Function Topology
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace EmbeddedSurfaces.Geometry.AnnulusSeparator
open MarkedAnnulusPaths Seed
attribute [local irreducible] ProductMarking.actual
abbrev north : Cylinder := (1,1)
abbrev south : Cylinder := (1,0)

/-- Removing finitely many disjoint closed obstacles leaves an end-to-end
path if each obstacle individually leaves such a path. -/
theorem avoid_union {ι : Type} (K : ι → Set Cylinder) (cl : ∀ i, IsClosed (K i))
    (disj : Pairwise (Disjoint on K)) (away : ∀ i (z : Circle), (z,(1:unitInterval)) ∉ K i)
    (s : Finset ι) (paths : ∀ i∈s, JoinedIn (K i)ᶜ north south) :
    JoinedIn (⋃ i ∈ s, K i)ᶜ north south := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have path : Path north south := ⟨⟨fun t => (1,unitInterval.symm t), continuous_const.prodMk unitInterval.continuous_symm⟩,by simp [north],by simp [south]⟩
    simpa using (show Joined north south from ⟨path⟩)
  | @insert i s hi ih =>
    let L := ⋃ j ∈ s, K j
    have closedL : IsClosed L := s.finite_toSet.isClosed_biUnion (fun j _ => cl j)
    have dis : Disjoint (K i) L := by
      rw [Set.disjoint_left]
      intro z hz hL
      obtain ⟨j,hj⟩ := mem_iUnion.mp hL
      obtain ⟨js,hzj⟩ := mem_iUnion.mp hj
      exact Set.disjoint_left.mp (disj (i:=i) (j:=j) (fun eq => hi (eq.symm ▸ js))) hz hzj
    have cov : (K i)ᶜ ∪ Lᶜ=univ := by rw [←compl_inter,dis.inter_eq,compl_empty]
    have p := paths i (Finset.mem_insert_self ..)
    have q := ih (fun j js => paths j (Finset.mem_insert_of_mem js))
    have h := joined_inter (cl i).isOpen_compl closedL.isOpen_compl cov (away i)
      ⟨north,p.mem.1,q.mem.1⟩ ⟨south,p.mem.2,q.mem.2⟩ p.joined_subtype q.joined_subtype
    have res := (joinedIn_iff_joined (F:=(K i)ᶜ ∩ Lᶜ) ⟨p.mem.1,q.mem.1⟩ ⟨p.mem.2,q.mem.2⟩).mpr h
    simpa [L,compl_union] using res

/-- Some component of a compact, locally connected closed separator by
itself obstructs every path between the two ends. -/
theorem separating_component {Z : Set Cylinder} (cl : IsClosed Z) [LocallyConnectedSpace Z]
    (top : ∀ z : Circle, (z,(1:unitInterval))∉Z)
    (blocks : ¬JoinedIn Zᶜ north south) :
    ∃ x : Z, ¬JoinedIn (Subtype.val '' connectedComponent x)ᶜ north south := by
  classical
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp cl.isCompact
  letI : Finite (ConnectedComponents Z) := finite_of_compact_of_discrete
  letI := Fintype.ofFinite (ConnectedComponents Z)
  let K := fun i : ConnectedComponents Z => (Subtype.val : Z → Cylinder) '' (ConnectedComponents.mk ⁻¹' {i})
  have closedK (i) : IsClosed (K i) :=
    ((isClosed_singleton.preimage ConnectedComponents.continuous_coe).isCompact.image continuous_subtype_val).isClosed
  have dis : Pairwise (Disjoint on K) := by
    intro i j ne
    change Disjoint (K i) (K j)
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have eqn : y=x := Subtype.ext e
    exact ne ((show ConnectedComponents.mk x=i from hx).symm.trans ((congrArg ConnectedComponents.mk eqn.symm).trans hy))
  have rep (x : Z) : K (ConnectedComponents.mk x) = Subtype.val '' connectedComponent x := by
    apply congrArg (Set.image Subtype.val); ext y
    exact ConnectedComponents.coe_eq_coe'
  by_contra! all
  have h := avoid_union K closedK dis (fun i z ⟨x,_,e⟩ => top z (e ▸ x.property)) Finset.univ
    (fun i _ => by obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i; rw [rep]; exact all x)
  apply blocks
  have u : (⋃ i ∈ (Finset.univ : Finset (ConnectedComponents Z)), K i)=Z := by
    ext z
    simp only [Finset.mem_univ, iUnion_true,mem_iUnion]
    exact ⟨fun ⟨_,x,_,e⟩ => e ▸ x.property,fun hz => ⟨ConnectedComponents.mk (⟨z,hz⟩:Z),⟨z,hz⟩,rfl,rfl⟩⟩
  rwa [u] at h

theorem marked_separates (g : ℕ) (hg : 0<g) :
    ∃ D : SmoothLevel.Data g, ∀ (i : CircuitIndex.Color g) (θ : Circle ≃ₜ BoundaryCircles.Clock),
      (∀ z : stripZero hg i θ D, (z.val.2:ℝ)∈Ioo (1/3:ℝ) (2/3)) ∧
      IsOpenEmbedding (intoCurve hg i θ D) ∧
      ∃ x : stripZero hg i θ D,
        ¬JoinedIn (Subtype.val '' connectedComponent x)ᶜ north south := by
  obtain ⟨f,hf,reg,_,_,near,neg,pos,_⟩ := SmoothLevel.separator g (ε:=(1/12:ℝ)) (by norm_num) (by norm_num)
  let D : SmoothLevel.Data g := ⟨f,hf,reg⟩
  refine ⟨D,?_⟩
  intro i θ
  let β := stripMap hg i θ
  let F : C(Cylinder,ℝ) := ⟨fun z => f (β z).val,hf.continuous.comp (continuous_subtype_val.comp β.continuous)⟩
  have ht (z : Cylinder) : (PageBoundary.surfaceEquiv g (β z)).val.2=z.2 :=
    congrArg Prod.snd ((ProductMarking.actual g).apply_symm_apply ((VerticalAnnuli.boundary g hg (i,θ z.1)).val,z.2))
  have thin (z : stripZero hg i θ D) : (z.val.2:ℝ)∈Ioo (1/3:ℝ) (2/3) := by
    have k := (abs_lt.mp (near (β z.val) z.property).1)
    change -(1/12:ℝ)<((PageBoundary.surfaceEquiv g (β z.val)).val.2:ℝ)-1/2 ∧ ((PageBoundary.surfaceEquiv g (β z.val)).val.2:ℝ)-1/2<1/12 at k
    rw [ht] at k
    constructor <;> linarith
  have emb := intoCurve_open hg i θ D thin
  letI : LocallyPathConnectedSpace D.Curve := ChartedSpace.locallyPathConnectedSpace ℝ D.Curve
  letI : LocallyPathConnectedSpace (stripZero hg i θ D) := emb.locallyPathConnectedSpace
  refine ⟨thin,emb,separating_component (isClosed_singleton.preimage F.continuous)
    (fun z => (pos _ (ht (z,1))).ne') ?_⟩
  rintro ⟨p,hp⟩
  let P : C(unitInterval,ℝ) := F.comp p.toContinuousMap
  have hn : P 1<0 := by change F (p 1)<0; rw [p.target]; exact neg _ (ht south)
  have hp' : 0<P 0 := by change 0<F (p 0); rw [p.source]; exact pos _ (ht north)
  obtain ⟨t,h⟩ := intermediate_value_univ (1:unitInterval) 0 P.continuous ⟨hn.le,hp'.le⟩
  exact hp t h

end EmbeddedSurfaces.Geometry.AnnulusSeparator
#print axioms EmbeddedSurfaces.Geometry.AnnulusSeparator.marked_separates
