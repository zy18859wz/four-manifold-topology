import IXMapping

/-! Restrict the Dehn twist intersection formula to essential simple closed
curves. Contractible circles are moved into a coordinate disk disjoint from
the second curve by the ordinary isotopy classification of contractible circles. -/
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.PhaseIX.Surface
open Labels SurfaceIntersection SurfaceGenerators PhaseVIII Seed Seed.FillTransport Seed.EnlargedFaces
variable {S : ClosedOriented 2}

private theorem essential_smul' (f : MappingClass S) {a : CurveClass S} (ess : Essential S a) :
    Essential S (f • a) := by
  obtain ⟨k,rfl⟩:=QuotientGroup.mk'_surjective (isotopicToOne (positive S)) f
  intro v c h
  apply ess (v.map k⁻¹) _ (h.comp_right (⟨k.val.symm,k.val.symm.continuous⟩ : C(S.carrier,S.carrier)))
  rw [ParamCurve.cls_map,c]
  change ((QuotientGroup.mk' _ k)⁻¹) • ((QuotientGroup.mk' _ k) • a)=a
  exact inv_smul_smul _ _

theorem essential_smul (f : MappingClass S) (a : CurveClass S) : Essential S (f • a) ↔ Essential S a :=
  ⟨fun h=> by simpa using essential_smul' f⁻¹ h,essential_smul' f⟩

/-- Every nonempty open set of the surface contains a nullhomotopic
embedded circle. The parametrization factors through the actual plane chart. -/
theorem local_null_circle {U : Set S.carrier} (op : IsOpen U) (nonempty : U.Nonempty) :
    ∃ a : ParamCurve S, a.curve.Nullhomotopic ∧ range a.curve ⊆ U := by
  obtain ⟨x,hx⟩:=nonempty
  let c:=(chartAt (Euclid 2) x).restr U
  have src : c.source=(chartAt (Euclid 2) x).source ∩ U := by simp [c,op.interior_eq]
  have xs : x∈c.source:=src ▸ ⟨mem_chart_source _ x,hx⟩
  obtain ⟨r,positive,subset⟩:=Metric.isOpen_iff.mp c.open_target (c x) (c.map_source xs)
  let b:=OpenPartialHomeomorph.univBall (c x) r
  have bs : b.source=univ := OpenPartialHomeomorph.univBall_source _ _
  have lands (y : Euclid 2) : b y∈c.target := subset (show b y∈Metric.ball (c x) r from
    OpenPartialHomeomorph.univBall_target (c x) positive ▸ b.map_source (bs.symm ▸ mem_univ y))
  let h:=b.trans c.symm
  have full : h.source=univ := by
    rw [OpenPartialHomeomorph.trans_source]
    exact eq_univ_of_forall fun y=>⟨(bs.symm ▸ mem_univ y : y∈b.source),lands y⟩
  let L : ℂ≃L[ℝ]Euclid 2:=ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  let F : C(ℂ,S.carrier) := ⟨h ∘ L,(h.isOpenEmbedding full).continuous.comp L.continuous⟩
  let ι : C(Circle,ℂ) := ⟨Subtype.val,continuous_subtype_val⟩
  refine ⟨⟨F.comp ι,((h.isOpenEmbedding full).isEmbedding.comp L.toHomeomorph.isEmbedding).comp IsEmbedding.subtypeVal⟩,
    ((id_nullhomotopic ℂ).comp_left ι).comp_right F,?_⟩
  rintro _ ⟨z,rfl⟩
  exact (show c.symm (b (L (z:ℂ)))∈(chartAt (Euclid 2) x).source∩U from
    src ▸ c.map_target (lands _)).2

/-- The elementary disk case of surface isotopy, expressed on unoriented
images. All nullhomotopic embedded circles represent one ambient isotopy class. -/
def DiskClass (S : ClosedOriented 2) : Prop :=
  ∀ a b : ParamCurve S,a.curve.Nullhomotopic → b.curve.Nullhomotopic → a.cls=b.cls

/-- A nullhomotopic simple circle can be placed disjointly from any prescribed
class. General position gives an open set missing a representative, and
the embedded boundary of a coordinate disk inside it has the required class. -/
theorem disk_disjoint (disk : DiskClass S) (gen : GeneralPosition S) {a : CurveClass S}
    (iness : ¬ Essential S a) (b : CurveClass S) : MeetIn S a b 0 := by
  classical
  obtain ⟨α,hα,null⟩ : ∃ α : ParamCurve S, α.cls=a ∧ α.curve.Nullhomotopic := by
    by_contra! ht
    exact iness (fun c hc=>ht c hc)
  obtain ⟨_,s,t,_,ht,_,finite,_⟩:=gen b b
  obtain ⟨f,hf,r⟩:=s.property
  have nonempty : t.valᶜ.Nonempty := by
    by_contra! h
    have all : t.val=univ := by simpa using congrArg compl h
    rw [all,inter_univ,←r] at finite
    let : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
    have : Infinite Circle := Infinite.of_injective _ RimIncidence.angleEquiv.injective
    exact infinite_range_of_injective hf.injective finite
  obtain ⟨t',ht',tRange⟩:=t.property
  have op : IsOpen t.valᶜ := tRange ▸ (isCompact_range t'.continuous).isClosed.isOpen_compl
  obtain ⟨v,hv,off⟩:=local_null_circle op nonempty
  have empty : v.image.val ∩ t.val =∅ := eq_empty_iff_forall_notMem.mpr (fun x p=>off p.1 p.2)
  exact ⟨v.image,t,(disk v α hv null).trans hα,ht,empty ▸ finite_empty,by rw [empty,ncard_empty]⟩

theorem essential_of_meetOnce (disk : DiskClass S) (gen : GeneralPosition S)
    {a b : CurveClass S} (h : MeetOnce S a b) : Essential S a ∧ Essential S b := by
  constructor
  · by_contra n; exact h.2 (disk_disjoint disk gen n b)
  · by_contra n; exact h.2 (FillChain.Isotopy.symmetric (disk_disjoint disk gen n a))

/-- Values outside the essential classes are irrelevant to these classical
twist statements. The extension defined below chooses the identity there. -/
structure EssentialDehn (S : ClosedOriented 2) where
  twist : CurveClass S → MappingClass S
  fixes (a) : Essential S a → twist a • a=a
  natural (f : MappingClass S) (a) : Essential S a → twist (f • a)=f*twist a*f⁻¹
  power {a b : CurveClass S} : Essential S a → Essential S b → ∀ {k : ℕ}, TransverseMin S a b k →
    ∀ n : ℕ, TransverseMin S b (twist a ^ n • b) (n*k^2)

private noncomputable def extended (D : EssentialDehn S) (a : CurveClass S) : MappingClass S := by
  classical exact if Essential S a then D.twist a else 1

def EssentialDehn.all (D : EssentialDehn S) (disk : DiskClass S) (gp : GeneralPosition S) : DehnLaws S where
  twist := extended D
  fixes a := by classical by_cases ea : Essential S a <;> simp [extended,ea,D.fixes]
  natural f a := by classical by_cases ea : Essential S a <;> simp [extended,essential_smul,ea,D.natural]
  power {a b k} hk n := by
    classical
    have zero {s t : CurveClass S} (h : MeetIn S s t 0) : TransverseMin S s t 0 :=
      ⟨(disjoint_iff _ _).mp h,fun _ _=>Nat.zero_le _⟩
    by_cases ea : Essential S a
    · by_cases eb : Essential S b
      · simpa [extended,ea] using D.power ea eb hk n
      · have eqn:=hk.2 0 ((disjoint_iff _ _).mp (FillChain.Isotopy.symmetric (disk_disjoint disk gp eb a)))
        obtain rfl : k=0 := Nat.eq_zero_of_le_zero eqn
        simpa using zero (disk_disjoint disk gp eb (extended D a ^ n • b))
    · have eqn:=hk.2 0 ((disjoint_iff _ _).mp (disk_disjoint disk gp ea b))
      obtain rfl : k=0 := Nat.eq_zero_of_le_zero eqn
      by_cases eb : Essential S b
      · obtain ⟨j,hj⟩:=minimum gp b b
        simpa [extended,ea] using D.power eb eb hj 0
      · simpa [extended,ea] using zero (disk_disjoint disk gp eb b)

structure EssentialLaws (g : ℕ) (hg : 3≤g) where
  topological : ImageTransitive (parameter g hg)
  smooth : SmoothImages g hg
  generalPosition : GeneralPosition (parameter g hg)
  disks : DiskClass (parameter g hg)
  dehn : EssentialDehn (parameter g hg)
  graph : IntersectionGraphConnected (parameter g hg)
  generate : FiniteGeneration (dehn.all disks generalPosition)
  smoothing : SmoothClasses (parameter g hg)
  centerless : Subgroup.center (MappingClass (parameter g hg))=⊥
  baer : SurfaceHomotopy.Baer (parameter g hg)

def EssentialLaws.laws {g : ℕ} {hg : 3≤g} (T : EssentialLaws g hg) : Laws g hg :=
  ⟨T.topological,T.smooth,T.generalPosition,T.dehn.all T.disks T.generalPosition,T.graph,T.generate,
    T.smoothing,T.centerless,T.baer⟩

end EmbeddedSurfaces.Geometry.PhaseIX.Surface
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Surface.local_null_circle
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Surface.disk_disjoint
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Surface.essential_of_meetOnce
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Surface.EssentialDehn.all
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Surface.EssentialLaws.laws
