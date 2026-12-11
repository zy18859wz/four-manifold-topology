import SurfaceConcordance.FamilyAmbient
import SurfaceConcordance.DualMinimum
import SurfaceConcordance.ImageProducts

/-! The exact image minimum starting with geometric band data and one
transverse lifted dual. No comparison track, count, vector or correction
is supplied. The support restrictions concern only the original bands. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold CircleCount SmoothInterior
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
section
variable {S X K : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace K]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 2) K] [ChartedSpace (Euc 4) X]
    [T2Space S] {f : C(S,X)} (B : ℕ+ → Patch f)
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (d : C(K,X)) (miss : ∀ n, Disjoint (range d) (range (B n).P))

omit [ChartedSpace (Euc 2) K] in
include miss in
theorem unchanged_near_dual (L : Finset ℕ+) (x : S) (h : member B L disj sm ef x ∈ range d) :
    member B L disj sm ef =ᶠ[𝓝 x] f := by
  have outside : x ∉ support B L L := by
    intro hx
    obtain ⟨i,_,y,_,rfl⟩ := mem_iUnion₂.mp hx
    exact Set.disjoint_left.mp (miss i) h
      ((draw_in B disj L L i _ 0).mpr (mem_range_self _))
  exact Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨_, (support_compact B L L).isClosed.isOpen_compl.mem_nhds outside,
      fun _ hx => stationary B L L hx 0⟩

include miss in
theorem member_dual (L : Finset ℕ+) (uniq : (range f ∩ range d).Subsingleton)
    (reg : ∀ z : S × K, f z.1 = d z.2 →
      NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (f ∘ Prod.fst) (d ∘ Prod.snd) z) :
    (range (member B L disj sm ef) ∩ range d).Subsingleton ∧
    (∀ z : S × K, member B L disj sm ef z.1 = d z.2 →
      NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (member B L disj sm ef ∘ Prod.fst)
        (d ∘ Prod.snd) z) := by
  constructor
  · have sub : range (member B L disj sm ef) ∩ range d ⊆ range f ∩ range d := by
      rintro _ ⟨⟨x,rfl⟩,hd⟩
      exact ⟨⟨x,(unchanged_near_dual B disj sm ef d miss L x hd).eq_of_nhds.symm⟩,hd⟩
    exact fun _ hx _ hy => uniq (sub hx) (sub hy)
  · intro z h
    have near := unchanged_near_dual B disj sm ef d miss L z.1 ⟨z.2,h.symm⟩
    have e : (member B L disj sm ef ∘ Prod.fst) =ᶠ[𝓝 z] f ∘ Prod.fst :=
      near.comp_tendsto continuous_fst.continuousAt
    unfold NormalSurjective
    rw [e.mfderiv_eq (I:=(𝓡 2).prod (𝓡 2)) (I':=𝓡 4)]
    exact reg z (near.eq_of_nhds.symm.trans h)
end

variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z]
    {HW HZ : Type*} [TopologicalSpace HW] [TopologicalSpace HZ]
    (J : ModelWithCorners ℝ (Euc 4) HW) (JZ : ModelWithCorners ℝ (Euc 4) HZ)
    [ChartedSpace HW W] [IsManifold J ∞ W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
    [ChartedSpace HZ Z] [IsManifold JZ ∞ Z] [T2Space Z] [SecondCountableTopology Z] [ConnectedSpace Z]
    {z : Z} {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    [∀ i, T2Space (P i)] {p : ∀ i, P i}
    {S K M : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    [TopologicalSpace K] [ChartedSpace (Euc 2) K] [IsManifold (𝓡 2) ∞ K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M]

include JZ in
/-- Every pair in the same family. The only prescribed intersections
and transversality here are those of the initial surface with the dual. -/
theorem minimum_with_dual
    (asph : HasContractibleCover Z) (os : OrientedAtlas 2 S) (o : InteriorOrientation J W)
    (f : C(S,space J W)) (ef : InteriorEmbedding J f) (v : S)
    {Old : Subgroup (FundamentalGroup W (f v).val)}
    (dec : Sum.Decomposition W (f v).val Z z P p Old)
    {g : ℕ} (hg : 1 ≤ g) (genus : HasSurfaceGenus v g)
    (pi : Function.Injective (surfaceHom ((inclusion J W).comp f) v (Path.refl (f v).val)))
    (inside : surfaceImage ((inclusion J W).comp f) v (Path.refl (f v).val) ≤ Old)
    (C : SubgroupCover (f v).val (surfaceImage ((inclusion J W).comp f) v (Path.refl (f v).val)))
    (d : C(K,space J W)) (ed : InteriorEmbedding J d)
    (liftD : C(K,C.Total)) (projD : (C.projection : C.Total → W) ∘ liftD = (inclusion J W).comp d)
    (y : K) (atBase : f v = d y) (point : C.point = liftD y)
    (uniq : (range f ∩ range d).Subsingleton)
    (reg : letI := euclidean J W
           ∀ z : S × K, f z.1 = d z.2 →
             NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (f ∘ Prod.fst) (d ∘ Prod.snd) z)
    (e : ℕ+ → C(M × ℝ,space J W)) (b : ℕ+ → Cylinder → M) (O : ℕ+ → Set (space J W))
    (t : ℕ+ → FundamentalGroup W (f v).val)
    (core : ∀ n, IsCore (e n) (b n) (inclusion J W) f v (Path.refl (f v).val) (t n))
    (nontriv : ∀ n, t n ∉ surfaceImage ((inclusion J W).comp f) v (Path.refl (f v).val))
    (old : ∀ n, t n ∈ Old)
    (distinct : Function.Injective fun n =>
      label (surfaceImage ((inclusion J W).comp f) v (Path.refl (f v).val)) (t n))
    (om : OrientedAtlas 3 M) (prod : letI := euclidean J W; ∀ n, Product (e n))
    (bands : ∀ n, NeatBand (b n) (trace (e n) f))
    (collar : letI := euclidean J W; ∀ n, MiddleCollar (e n) f (b n))
    (op : ∀ n, IsOpen (O n)) (sub : ∀ n, locus (e n) (b n) ⊆ O n)
    (apart : Pairwise fun j k => Disjoint (O j) (O k)) (avoid : ∀ n, Disjoint (range d) (O n)) :
    letI := euclidean J W
    letI := manifold J W
    ∃ F : Finset ℕ+ → C(S,space J W), F ∅ = f ∧
      (∀ L, InteriorEmbedding J (F L)) ∧
      ∀ L R, (∃ A : Track (F L) (F R), Generic A ∧
        (∀ z, (A.map z).2 = z.2) ∧
        (∀ r, IsImmersion (𝓡 2) (𝓡 4) ∞ (fun x => (A.map (x,r)).1)) ∧
        totalCrossings A = ((L ∆ R).card : ℕ∞)) ∧
        interiorMinimum J (F L) (F R) = ((L ∆ R).card : ℕ∞) ∧
        IsLeast (imageCounts (F L) (F R)) ((L ∆ R).card : ℕ∞) ∧
        (L ≠ R → ∀ φ : S ≃ₜ S,
          (∀ A : Track (F L) ((F R).comp (homeoMap φ)), ¬ Function.Injective A.map) ∧
          (∀ A : Track (zeroSection (E:=ℝ) (F L))
            (zeroSection (E:=ℝ) ((F R).comp (homeoMap φ))), ¬ Function.Injective A.map) ∧
          (∀ A : Track (zeroSection (E:=AddCircle (1:ℝ)) (F L))
            (zeroSection (E:=AddCircle (1:ℝ)) ((F R).comp (homeoMap φ))), ¬ Function.Injective A.map)) := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  let i := inclusion J W
  let a := Path.refl (f v).val
  have baseAvoid (n) : Disjoint (f '' {v}) (O n) := by
    apply (avoid n).mono_left
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨y,atBase.symm.trans (congrArg f (show x = v from hx).symm)⟩
  obtain ⟨B,dis,sm,D,adapt,hd,empty,emb,all⟩ :=
    coherent_family ef i (openEmbedding J W).injective e b O v a C t core nontriv
      om prod bands collar op sub apart distinct {v} baseAvoid
  have miss (n) : Disjoint (range d) (range (B n).P) := by
    apply (avoid n).mono_right
    rintro _ ⟨x,rfl⟩
    exact (adapt n).small x
  have away (n) : v ∉ (B n).active := by
    intro hv
    exact Set.disjoint_left.mp (miss n) (show f v ∈ range d from ⟨y,atBase.symm⟩)
      (inP B (by obtain ⟨x,_,h⟩ := hv; exact ⟨x,h⟩))
  have oldD : ∀ n α, label (surfaceImage (i.comp f) v a) α = (D n).val → α ∈ Old := by
    intro n α eq
    obtain ⟨u,hu,r,hr,rfl⟩ := DoubleCoset.eq.mp (eq.trans (hd n)).symm
    exact Old.mul_mem (Old.mul_mem (inside hu) (old n)) (inside hr)
  refine ⟨fun L => member B L dis sm ef,empty,emb,fun L R => ?_⟩
  obtain ⟨gn,level,imm,_,_,cnt,_,val⟩ := all L R
  let h := image_member B dis L sm ef i v away
  let bL := constant_access B dis L sm ef i v away
  let CL := remarked C h
  have inj : Function.Injective (surfaceHom (i.comp (member B L dis sm ef)) v bL) := by
    rw [← hom_member B dis L sm ef i v away]
    exact pi
  have subL : surfaceImage (i.comp (member B L dis sm ef)) v bL ≤ Old := h ▸ inside
  obtain ⟨m,mk,term⟩ := family_marked B dis L R sm ef i v away C
  have mv := ambient_sum J B dis L R sm ef v away C D val
  have metL : ∃ s t, CL.preferred (i.comp (member B L dis sm ef)) v bL s = liftD t :=
    ⟨v,y,(congrArg (fun q : C(S,C.Total) => q v)
      (preferred_member B dis L sm ef i v away C).symm).trans
        ((preferred_member_point B dis L sm ef i v away C).trans point)⟩
  have metR : ∃ s t, m.terminal s = liftD t :=
    ⟨v,y,(congrArg (fun q : C(S,C.Total) => q v) term).trans
      ((preferred_member_point B dis R sm ef i v away C).trans point)⟩
  have dl := member_dual B dis sm ef d miss L uniq reg
  have dr := member_dual B dis sm ef d miss R uniq reg
  have mn := dual_minimum J JZ asph dec os o (f v).property CL (emb L) (emb R) m hg genus
    inj subL (transportCoordinates h D) (transport_old h D Old oldD) L R (track B L R dis sm ef)
    mk mv d ed liftD projD dl.1 dr.1 metL metR dl.2 gn cnt
  refine ⟨⟨track B L R dis sm ef,gn,level,imm,cnt⟩,mn.1,mn.2,?_⟩
  exact dual_nonconcordance J JZ asph dec os o (f v).property CL (emb L) (emb R) m hg genus
    inj subL (transportCoordinates h D) (transport_old h D Old oldD) L R (track B L R dis sm ef)
    mk mv d ed liftD projD dl.1 dr.1 metL metR dl.2
end SurfaceConcordance.Band.Family
