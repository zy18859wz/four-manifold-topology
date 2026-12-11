import SurfaceConcordance.FamilyGlue

/-! Immersivity for the simultaneous move, and transversality at every
switched patch. Both directions of a switch are allowed. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold CircleCount
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}
    (B : ℕ+ → Patch f)
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (L R : Finset ℕ+)
    [T2Space S] [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)

/-- Only two open source germs matter for the normal derivative. -/
private theorem local_reg (i : ℕ+) (x : UnitAddCircle)
    {g h : C(S,X)} (T : Track g h) (gt : Generic T)
    (eq : T.map ((B i).point x) = T.map ((B i).point (x+half)))
    (onpatch : ∀ z : S × I,z.1 ∈ range (B i).j → (draw B L R z,z.2) = T.map z) :
    NormalSurjective pairModel (cyl 4)
      ((fun z => (draw B L R z,z.2)) ∘ Prod.fst)
      ((fun z => (draw B L R z,z.2)) ∘ Prod.snd)
      ((B i).point x,(B i).point (x+half)) := by
  let p := ((B i).point x,(B i).point (x+half))
  have ne : p.1 ≠ p.2 := fun h => ((B i).on_pair x).1 (congrArg Prod.fst h)
  have n (y : UnitAddCircle) : range (B i).j ∈ 𝓝 ((B i).point y).1 :=
    (B i).op.isOpen_range.mem_nhds (mem_range_self (y,0))
  have a : ((fun z => (draw B L R z,z.2)) ∘ Prod.fst) =ᶠ[𝓝 p] T.map ∘ Prod.fst := by
    filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds (n x)]
      with z hz using onpatch z.1 hz
  have b : ((fun z => (draw B L R z,z.2)) ∘ Prod.snd) =ᶠ[𝓝 p] T.map ∘ Prod.snd := by
    filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds (n (x+half))]
      with z hz using onpatch z.2 hz
  unfold NormalSurjective
  erw [a.mfderiv_eq (I:=pairModel) (I':=cyl 4),b.mfderiv_eq (I:=pairModel) (I':=cyl 4)]
  exact gt.2 ⟨p,ne,eq⟩

include disj sm ef in
theorem diagonal_regular (i : ℕ+) (hi : i ∈ L ∆ R) (x : UnitAddCircle) :
    NormalSurjective pairModel (cyl 4)
      ((fun z => (draw B L R z,z.2)) ∘ Prod.fst)
      ((fun z => (draw B L R z,z.2)) ∘ Prod.snd)
      ((B i).point x,(B i).point (x+half)) := by
  let T := (B i).track ((B i).smooth (sm i) ef.contMDiff).continuous
  have gt : Generic T := (B i).generic (sm i) ef
  have eq : T.map ((B i).point x) = T.map ((B i).point (x+half)) :=
    Prod.ext ((B i).on_pair x).2 rfl
  rcases Finset.mem_symmDiff.mp hi with ⟨l,nr⟩ | ⟨r,nl⟩
  · apply local_reg B L R i x T.reversed gt.reversed
    · have p (y) : Track.flipTime S ((B i).point y) = (B i).point y :=
        Prod.ext rfl middle_flip
      change Track.flipTime X (T.map (Track.flipTime S ((B i).point x))) =
        Track.flipTime X (T.map (Track.flipTime S ((B i).point (x+half))))
      rw [p,p,eq]
    · rintro ⟨u,t⟩ hu
      rw [local_draw B disj L R i hu]
      exact Prod.ext (by simp only [time,l,nr,↓reduceIte]; rfl)
        (unitInterval.symm_symm t).symm
  · apply local_reg B L R i x T gt eq
    rintro ⟨u,t⟩ hu
    rw [local_draw B disj L R i hu]
    simp only [time,r,nl,↓reduceIte]
    rfl

include disj sm ef in
theorem slice_rank (t : I) (x : S) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 4) (fun y => draw B L R (y,t)) x) := by
  by_cases ex : ∃ i,x ∈ range (B i).j
  · obtain ⟨i,h⟩ := ex
    have e : (fun y => draw B L R (y,t)) =ᶠ[𝓝 x]
        (fun y => (B i).move (y,time L R i t)) := by
      filter_upwards [(B i).op.isOpen_range.mem_nhds h] with y hy using local_draw B disj L R i hy t
    rw [e.mfderiv_eq (I:=𝓡 2) (I':=𝓡 4)]
    exact (B i).rank (sm i) ef _ _
  · have no : x ∉ support B L R := by
      intro h
      obtain ⟨i,_,y,_,ey⟩ := mem_iUnion₂.mp h
      exact ex ⟨i,y,ey⟩
    have e : (fun y => draw B L R (y,t)) =ᶠ[𝓝 x] f := by
      filter_upwards [(support_compact B L R).isClosed.isOpen_compl.mem_nhds no]
        with y hy using stationary B L R hy t
    rw [e.mfderiv_eq (I:=𝓡 2) (I':=𝓡 4)]
    exact ef.isImmersion.mfderiv_injective (by simp) _

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]

include disj sm ef in
theorem slice_immersion (t : I) :
    IsImmersion (𝓡 2) (𝓡 4) ∞ (fun x => draw B L R (x,t)) := by
  have ss : ContMDiff (𝓡 2) (𝓡 4) ∞ (fun y => draw B L R (y,t)) :=
    (smooth B disj L R sm ef).comp (contMDiff_id.prodMk contMDiff_const)
  apply IsImmersionOfComplement.isImmersion (F:=Euc 2)
  intro z
  exact External.interior_rank (𝓡 2) (𝓡 4) (Euc 2) (by simp [Euc]) _ z
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall ss) (slice_rank B disj L R sm ef t z)

end SurfaceConcordance.Band.Family
