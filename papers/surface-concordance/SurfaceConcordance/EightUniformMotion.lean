import SurfaceConcordance.EightUniformAtlas

/-! Move the projected trace off the original disk by an ambient isotopy
relative to the two actual endpoint images. Lift that same motion. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X]

theorem move_trace [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    (o : InteriorOrientation (𝓡 4) X) (s : Bool → C(S,space (𝓡 4) X))
    (es : ∀ i,InteriorEmbedding (𝓡 4) (s i))
    (b : C(Disk,space (𝓡 4) X)) (pos : PositiveInterior (𝓡 4) o b)
    (ds : Disjoint (range b) (⋃ i,range (s i)))
    (D : Disks 4 Unit X) (disk : ∀ x,D.e () x = (b x).val)
    (f : S × I → X) (hf : ContMDiff (cyl 2) (𝓡 4) ∞ f) :
    ∃ Φ : I → Diffeomorph (𝓡 4) (𝓡 4) X X ∞,
      Continuous (fun z : I × X => Φ z.1 z.2) ∧ (∀ x,Φ 0 x = x) ∧
      (∀ t i x, Φ t (s i x).val = (s i x).val) ∧
      ∀ z, Φ 1 (f z) ∉ range (D.e ()) := by
  let j := SmoothInterior.inclusion (𝓡 4) X
  let K := ⋃ i,range (s i)
  obtain ⟨op,conn⟩ := surface_complement (𝓡 4) (S:=fun _ : Bool => S) s es
  have ov : IsOpen (j '' Kᶜ) := (openEmbedding (𝓡 4) X).isOpenMap _ op
  obtain ⟨_,⟨y,hy,rfl⟩,off⟩ :=
    lower_dimensional_image (cyl 2) (n:=4) (by simp [Module.finrank_prod,Euc]) f
      (hf.mdifferentiable (by simp)) _ ov (conn.nonempty.image j)
  have oo : IsOpen (Kᶜ \ j ⁻¹' range f) :=
    op.sdiff ((isCompact_range hf.continuous).isClosed.preimage j.continuous)
  letI := euclidean (𝓡 4) X
  letI := manifold (𝓡 4) X
  obtain ⟨u,pu,_,sub⟩ := positive_ball o oo (x:=y) ⟨hy,off⟩
  obtain ⟨Φ,sm,init,move,V,_,_,incl,fix⟩ :=
    lemma_7_2 (𝓡 4) (S:=fun _ : Bool => S) s es o u b pu pos
      (disjoint_left.mpr fun _ h => (sub h).1) ds
  refine ⟨Φ,sm.continuous,init,fun t i x =>
    fix t _ (incl (.inl ⟨s i x,mem_iUnion.mpr ⟨i,x,rfl⟩,rfl⟩)),?_⟩
  rintro z ⟨a,h⟩
  exact (sub (mem_range_self a)).2 ⟨z,(Φ 1).injective
    (h.symm.trans ((disk a).trans (move a).symm))⟩

/-- Lift a motion starting at the identity. The time-one map is injective
by uniqueness of path lifts read from the terminal point. -/
theorem lift_motion {p : C(E,X)} (hp : IsCoveringMap p)
    (Φ : I → Diffeomorph (𝓡 4) (𝓡 4) X X ∞)
    (cont : Continuous (fun z : I × X => Φ z.1 z.2)) (ini : ∀ x, Φ 0 x = x) :
    ∃ m : C(E,E), Function.Injective m ∧ (∀ e,p (m e) = Φ 1 (p e)) ∧
      ∀ e,(∀ t,Φ t (p e) = p e) → m e = e := by
  let H : C(I × E,X) :=
    ⟨fun z => Φ z.1 (p z.2),cont.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩
  have first (e : E) : H (0,e) = p ((ContinuousMap.id E) e) := ini _
  let L := hp.liftHomotopy H (ContinuousMap.id E) first
  have over (t e) : p (L (t,e)) = Φ t (p e) := congrFun (hp.liftHomotopy_lifts H _ first) (t,e)
  have start (e) : L (0,e) = e := hp.liftHomotopy_zero H _ first e
  let m : C(E,E) := ⟨fun e => L (1,e),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have cc (e : E) : Continuous (fun t => L (t,e)) :=
    L.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨m,?_,over 1,?_⟩
  · intro e u eq
    have pe := (Φ 1).injective ((over 1 e).symm.trans ((congrArg p eq).trans (over 1 u)))
    have same := hp.eq_of_comp_eq (cc e) (cc u)
      (funext fun t => (over t e).trans ((congrArg (Φ t) pe).trans (over t u).symm)) 1 eq
    exact (start e).symm.trans ((congrFun same 0).trans (start u))
  · intro e fix
    exact congrFun (hp.eq_of_comp_eq (cc e) continuous_const
      (funext fun t => (over t e).trans (fix t)) 0 (start e)) 1

end SurfaceConcordance.Sum.Glue.Six.History
