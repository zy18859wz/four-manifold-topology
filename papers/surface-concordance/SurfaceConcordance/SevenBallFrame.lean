import SurfaceConcordance.SevenBallFactors

/-! A genuine smooth two-plane product neighborhood of the second factor, transported through a smooth exterior inclusion. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Set Filter Topology Geometric Manifold Exterior Sum.Glue
open scoped Manifold ContDiff
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold

open Metric OpenPartialHomeomorph

/-- A sphere chart with prescribed center and size, parametrized by all of ℝ². -/
theorem centered {K : Type} [TopologicalSpace K] [ChartedSpace (Euc 2) K]
    [IsManifold (𝓡 2) ∞ K] (a : K) {V : Set K} (op : IsOpen V) (ha : a ∈ V) :
    ∃ e : OpenPartialHomeomorph (Euc 2) K, e.source = univ ∧
      e 0 = a ∧ range e ⊆ V ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧
      ∀ x ∈ e.target, ContMDiffAt (𝓡 2) (𝓡 2) ∞ e.symm x := by
  let c := chartAt (Euc 2) a
  have ma : a ∈ c.source := mem_chart_source _ _
  have mem : c.target ∩ c.symm ⁻¹' V ∈ 𝓝 (c a) :=
    inter_mem (c.open_target.mem_nhds (c.map_source ma))
      ((c.continuousAt_symm (c.map_source ma)).preimage_mem_nhds
        (op.mem_nhds (by rwa [c.left_inv ma])))
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp mem
  let u := univBall (c a) r
  have src : u.source = univ := univBall_source _ _
  have tgt : u.target = ball (c a) r := univBall_target _ rp
  have su : ContDiff ℝ ∞ u := contDiff_univBall
  have si : ContDiffOn ℝ ∞ u.symm u.target := by rw [tgt]; exact contDiffOn_univBall_symm
  have ct (t : Euc 2) : u t ∈ c.target ∩ c.symm ⁻¹' V :=
    sub (by rw [← tgt]; exact u.map_source (by rw [src]; trivial))
  let e := u.trans c.symm
  have source : e.source = univ := eq_univ_of_forall fun t => ⟨show t ∈ u.source by rw [src]; trivial,(ct t).1⟩
  refine ⟨e,source,?_,?_,?_,?_⟩ <;> try rw [show (e : Euc 2 → K) = c.symm ∘ u from rfl]
  · change c.symm (u 0) = a
    rw [show u 0 = c a from univBall_apply_zero _ _,c.left_inv ma]
  · rintro _ ⟨t,rfl⟩
    exact (ct t).2
  · intro t
    exact ((contMDiffOn_chart_symm (I:=𝓡 2) (x:=a)).contMDiffAt
      (c.open_target.mem_nhds (ct t).1)).comp t (f:=u) (su.contMDiff _)
  · intro x hx
    rw [show (e.symm : K → Euc 2) = u.symm ∘ c from rfl]
    have px : x ∈ c.source := hx.1
    have qx : c x ∈ u.target := hx.2
    exact (si.contDiffAt (u.open_target.mem_nhds qx)).contMDiffAt.comp x (f:=c)
      ((contMDiffOn_chart (I:=𝓡 2) (x:=a)).contMDiffAt (c.open_source.mem_nhds px))

theorem sphere_frame_chart (a : Round) {V : Set Round} (op : IsOpen V) (ha : a ∈ V) :
    ∃ k : Round × Euc 2 → PairSpace, Function.Injective k ∧
      IsLocalDiffeomorph pairModel pairModel ∞ k ∧
      (∀ x, k (x,0) = (a,x)) ∧ ∀ z, (k z).1 ∈ V := by
  obtain ⟨e,src,cen,sub,sm,inv⟩ := centered a op ha
  let k := ((OpenPartialHomeomorph.refl Round).prod e).trans
    (Homeomorph.prodComm Round Round).toOpenPartialHomeomorph
  have sk : k.source = univ := eq_univ_of_forall fun z =>
    ⟨⟨mem_univ _,by rw [src]; trivial⟩,mem_univ _⟩
  let dk : PartialDiffeomorph pairModel pairModel (Round × Euc 2) PairSpace ∞ :=
    { toPartialEquiv := k.toPartialEquiv
      open_source := k.open_source
      open_target := k.open_target
      contMDiffOn_toFun := ((sm.comp contMDiff_snd).prodMk contMDiff_fst).contMDiffOn
      contMDiffOn_invFun := by
        intro z hz
        have pz : z.1 ∈ e.target := hz.2.2
        exact (contMDiffAt_snd.prodMk ((inv _ pz).comp z contMDiffAt_fst)).contMDiffWithinAt }
  refine ⟨k,(k.isOpenEmbedding sk).injective,?_,?_,fun z => sub (mem_range_self z.2)⟩
  · intro z
    exact ⟨dk,show z ∈ k.source by rw [sk]; trivial,fun _ _ => rfl⟩
  · intro x
    exact Prod.ext cen rfl

variable {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W]

/-- Full smooth product coordinates, with the entire second sphere as zero section. -/
def Framed (d : C(Round,W)) : Prop :=
  ∃ k : C(Round × Euc 2,W), IsOpenEmbedding k ∧
    IsLocalDiffeomorph pairModel (𝓡 4) ∞ k ∧ ∀ y, k (y,0) = d y

theorem factor_framed (j : PairSpace → W) (a : Round) (T : Disks 4 Unit PairSpace)
    (inj : InjOn j (range (T.e ()))ᶜ)
    (loc : ∀ p, p ∉ range (T.e ()) → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j p)
    (avoid : ∀ p ∈ range (T.e ()), p.1 ≠ a)
    (d : C(Round,W)) (hd : ∀ y, d y = j (a,y)) : Framed d := by
  let V := (Prod.fst '' range (T.e ()))ᶜ
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have op : IsOpen V :=
    ((isCompact_range (T.e ()).continuous).image continuous_fst).isClosed.isOpen_compl
  have ha : a ∈ V := by
    rintro ⟨p,hp,e⟩
    exact avoid p hp e
  obtain ⟨k,ik,hk,eq,near⟩ := sphere_frame_chart a op ha
  have av (z) : k z ∉ range (T.e ()) := fun h => near z ⟨k z,h,rfl⟩
  have sm : IsLocalDiffeomorph pairModel (𝓡 4) ∞ (j ∘ k) := by
    intro z
    have p : IsLocalDiffeomorphAt pairModel (𝓡 4) ∞ j (k z) :=
      (sphereEquiv.isLocalDiffeomorph (k z)).comp (K:=𝓡 4) (P:=W) (loc _ (av z))
    exact (hk z).comp (K:=𝓡 4) (P:=W) p
  have ie : Function.Injective (j ∘ k) := fun x y e => ik (inj (av x) (av y) e)
  exact ⟨⟨j ∘ k,sm.contMDiff.continuous⟩,
    sm.isLocalHomeomorph.isOpenEmbedding_of_injective ie,sm,
    fun y => (congrArg j (eq y)).trans (hd y).symm⟩

end SurfaceConcordance.GraphBuild.Stabilize
