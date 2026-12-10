import IXSilverProjective

/-! Volume of a quotient from local sheets. Partition a countable cover of
the quotient into Borel pieces and lift each piece in a single sheet. -/
noncomputable section
open Set Function Topology MeasureTheory
open scoped Pointwise ENNReal
namespace EmbeddedSurfaces.Geometry.KnotChoice.QuotientVolume

/-- The quotient measure agrees with the upstairs measure on every Borel
subset of a sheet on which the quotient map is one-to-one. -/
def LocalVolume {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    (p : X → Y) (μ : Measure X) (ν : Measure Y) : Prop :=
  ∀ U : Set X, IsOpen U → InjOn p U → ∀ B : Set X, MeasurableSet B → B ⊆ U → ν (p '' B)=μ B

theorem region {G X Y : Type} [Group G] [MulAction G X] [IsCancelSMul G X]
    [TopologicalSpace X] [Nonempty X] [SecondCountableTopology X]
    [TopologicalSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {p : X → Y} (cov : IsQuotientCoveringMap p G) {μ : Measure X} {ν : Measure Y}
    (loc : LocalVolume p μ ν) : ∃ s : Set X, IsFundamentalDomain G s μ ∧ ν univ=μ s := by
  classical
  have lh:=cov.isCoveringMap.isLocalHomeomorph
  choose e atPoint eqn using lh
  obtain ⟨f,all⟩:=isLindelof_univ.indexed_countable_subcover (fun x=> (e x).source)
    (fun x=>(e x).open_source) (fun x _=>mem_iUnion.mpr ⟨x,atPoint x⟩)
  let U (n : ℕ): Set X := (e (f n)).source
  let V (n : ℕ): Set Y := p '' U n
  have openU (n : ℕ) : IsOpen (U n) := (e _).open_source
  have openV (n : ℕ) : IsOpen (V n) := cov.isCoveringMap.isLocalHomeomorph.isOpenMap _ (openU n)
  have inj (n : ℕ) : InjOn p (U n) := eqn (f n) ▸ (e (f n)).injOn
  have exhaustive : ⋃ n,V n = univ := eq_univ_iff_forall.mpr (fun y=>by
    obtain ⟨x,rfl⟩:=cov.surjective y
    obtain ⟨n,hn⟩:=mem_iUnion.mp (all (mem_univ x))
    exact mem_iUnion.mpr ⟨n,x,hn,rfl⟩)
  let D:=disjointed V
  let B (n : ℕ): Set X:=U n ∩ p ⁻¹' D n
  have mB (n : ℕ) : MeasurableSet (B n) :=
    (openU n).measurableSet.inter ((MeasurableSet.disjointed (fun i=>(openV i).measurableSet) n).preimage cov.continuous.measurable)
  have onto (n : ℕ) : p '' B n = D n := by
    ext y
    constructor
    · rintro ⟨x,h,rfl⟩; exact h.2
    · intro h
      obtain ⟨x,hx,rfl⟩:=disjointed_subset V n h
      exact ⟨x,⟨hx,h⟩,rfl⟩
  have part : ⋃ n,D n=univ := iUnion_disjointed.trans exhaustive
  have dj : Pairwise (Disjoint on D) := disjoint_disjointed V
  have djB : Pairwise (Disjoint on B) := by
    intro i j h
    exact disjoint_left.mpr fun _ hi hj=>disjoint_left.mp (dj h) hi.2 hj.2
  let s:=⋃ n,B n
  have select (x : X) : ∃ y∈s,p y=p x := by
    obtain ⟨n,hn⟩:=mem_iUnion.mp (part ▸ mem_univ (p x))
    obtain ⟨y,hy,eq⟩:=(onto n).symm ▸ hn
    exact ⟨y,mem_iUnion.mpr ⟨n,hy⟩,eq⟩
  have unique : InjOn p s := by
    intro x hx y hy eq
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp hy
    have same : i=j := by
      by_contra h
      exact disjoint_left.mp (dj h) hi.2 (eq.symm ▸ hj.2)
    subst j
    exact inj i hi.1 hj.1 eq
  refine ⟨s,⟨(MeasurableSet.iUnion mB).nullMeasurableSet,?_,?_⟩,?_⟩
  · apply Filter.Eventually.of_forall
    intro x
    obtain ⟨y,hy,equal⟩:=select x
    obtain ⟨g,hg⟩:=cov.apply_eq_iff_mem_orbit.mp equal
    exact ⟨g,by simpa only [hg] using (show y∈s from hy)⟩
  · intro a b ne
    apply Disjoint.aedisjoint
    apply disjoint_left.mpr
    rintro x ⟨y,hy,eq⟩ ⟨z,hz,eq'⟩
    have h:=congrArg p (eq.trans eq'.symm)
    rw [cov.map_smul,cov.map_smul] at h
    obtain rfl:=unique hy hz h
    exact ne (IsCancelSMul.right_cancel a b y (eq.trans eq'.symm))
  · change ν univ=μ (⋃ n,B n)
    rw [←part, measure_iUnion dj (MeasurableSet.disjointed (fun n=>(openV n).measurableSet)),measure_iUnion djB mB]
    exact tsum_congr fun n=>(onto n) ▸ loc _ (openU n) (inj n) _ (mB n) inter_subset_left

end EmbeddedSurfaces.Geometry.KnotChoice.QuotientVolume
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.QuotientVolume.region
