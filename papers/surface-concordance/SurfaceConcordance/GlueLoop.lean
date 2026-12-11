import SurfaceConcordance.GlueTransport
import SurfaceConcordance.RotationTrack

/-! Loop tracks on the actual ball exterior. The two induced trace identities
are simultaneous, so no arbitrary choice of a lift of a fundamental-group
element needs to be made when passing to a connected sum. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open SmoothInterior

variable {S X W : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace W] {g : C(S,X)}

theorem trace_rel {A B : Track g g} (h : RelEnds A B) (v : S) :
    endTrace v A = endTrace v B := by
  obtain ⟨T,c,rfl,rfl⟩ := h
  let a (r) := (T r).spaceHomotopy.evalAt v
  have h : (a 0).Homotopic (a 1) := by
    refine ⟨{ toFun := fun z => a z.1 z.2
              continuous_toFun := (c.comp (continuous_fst.prodMk
                (continuous_const.prodMk continuous_snd))).fst
              map_zero_left := fun _ => rfl
              map_one_left := fun _ => rfl
              prop' := ?_ }⟩
    intro r t ht
    rcases ht with rfl|ht
    · exact (a r).source.trans (a 0).source.symm
    · have h1 : t = 1 := ht
      subst t
      exact (a r).target.trans (a 0).target.symm
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h)

theorem trace_push (A : Track g g) (i : C(X,W)) (v : S) :
    endTrace v (A.intoAmbient i) = FundamentalGroup.map i (g v) (endTrace v A) := by
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk ((A.spaceHomotopy.evalAt v).map i.continuous) =
    (Path.Homotopic.Quotient.mk (A.spaceHomotopy.evalAt v)).map i
  rw [Path.Homotopic.Quotient.mk_map]

def inside (U : Set X) (g : C(S,X)) (h : range g ⊆ U) : C(S,U) :=
  ⟨fun x => ⟨g x,h (mem_range_self _)⟩,g.continuous.subtype_mk _⟩

def insideTrack (U : Set X) (h : range g ⊆ U) (A : Track g g)
    (ha : ∀ z,(A.map z).1 ∈ U) : Track (inside U g h) (inside U g h) where
  map := ⟨fun z => (⟨(A.map z).1,ha z⟩,(A.map z).2),
    (A.map.continuous.fst.subtype_mk _).prodMk A.map.continuous.snd⟩
  bottom := A.bottom.mono fun _ h z =>
    Prod.ext (Subtype.ext (congrArg Prod.fst (h z))) (by have k := congrArg Prod.snd (h z); exact k)
  top := A.top.mono fun _ h z =>
    Prod.ext (Subtype.ext (congrArg Prod.fst (h z))) (by have k := congrArg Prod.snd (h z); exact k)
  interior := A.interior

theorem inside_trace (U : Set X) (h : range g ⊆ U) (A : Track g g)
    (ha : ∀ z,(A.map z).1 ∈ U) (v : S) :
    FundamentalGroup.map (Sum.inclusion U) (inside U g h v) (endTrace v (insideTrack U h A ha)) =
      endTrace v A := by
  rw [← trace_push]
  rfl

/-- The embedded loop genuinely lives in the exterior. Its original
trace and every injective pushforward are controlled by that same loop. -/
theorem loop_from_relative (U : Set X) (h : range g ⊆ U)
    (A B : Track g g) (hb : Function.Injective B.map) (r : RelEnds B A)
    (off : ∀ z,(B.map z).1 ∈ U) (i : C(U,W)) (hi : Function.Injective i) :
    ∃ T : Track (inside U g h) (inside U g h),
      Function.Injective T.map ∧ Function.Injective (T.intoAmbient i).map ∧
      (∀ v, FundamentalGroup.map (Sum.inclusion U) (inside U g h v) (endTrace v T) =
        endTrace v A) ∧
      ∀ v,endTrace v (T.intoAmbient i) =
        FundamentalGroup.map i (inside U g h v) (endTrace v T) := by
  let T := insideTrack U h B off
  have ht : Function.Injective T.map := by
    intro z w e
    exact hb (congrArg (fun y : U × I => (y.1.val,y.2)) e)
  exact ⟨T,ht,fun _ _ e => ht ((intoAmbient_eq_iff i hi T _ _).mp e),
    fun v => (inside_trace U h B off v).trans (trace_rel r v),trace_push T i⟩

variable {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ (Euc 4) H)
    [ChartedSpace H X] [IsManifold J ∞ X]
    {K : Set (space J X)} {e₀ e₁ : C(UnitDisk 4,space J X)}
    {Φ : I → Diffeomorph J J X X ∞}

def exterior (e : C(UnitDisk 4,space J X)) :=
  (range ((SmoothInterior.inclusion J X).comp e))ᶜ

theorem Moves.loop_exterior (m : Moves J K e₀ e₁ Φ)
    (A : Track g g) (ha : Function.Injective A.map)
    (hg : range g ⊆ (SmoothInterior.inclusion J X) '' K)
    (h : range g ⊆ exterior J e₀)
    (off : ∀ z,(A.map z).1 ∈ exterior J e₁)
    (i : C(exterior J e₀,W)) (hi : Function.Injective i) :
    ∃ T : Track (inside _ g h) (inside _ g h),
      Function.Injective T.map ∧ Function.Injective (T.intoAmbient i).map ∧
      (∀ v, FundamentalGroup.map (Sum.inclusion (exterior J e₀)) (inside _ g h v)
        (endTrace v T) = endTrace v A) ∧
      ∀ v,endTrace v (T.intoAmbient i) =
        FundamentalGroup.map i (inside _ g h v) (endTrace v T) := by
  refine loop_from_relative _ h A (m.pull A J hg hg) ?_ (m.pull_rel A J hg hg)
    (m.pull_avoids A J hg hg off) i hi
  intro z w e
  exact ha ((post_eq A (Φ 1).symm.toHomeomorph
    (fun z => m.inverse_fixed J _ (hg (mem_range_self z)))
    (fun z => m.inverse_fixed J _ (hg (mem_range_self z))) z w).mp e)


section
variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X]
    {E D M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace D] [TopologicalSpace M] [CompactSpace M]
    (P : ModelWithCorners ℝ E D) [ChartedSpace D M] [IsManifold P 1 M]

/-- One movement suffices for every continuous loop inside a common
lower-dimensional smooth image. No smooth dependence on the loop parameter
is needed. In particular the whole orbit of a surface under a circle works. -/
theorem avoid_carrier (dim : Module.finrank ℝ E < 4)
    (a : M → X) (da : MDifferentiable P (𝓡 4) a)
    (o : InteriorOrientation (𝓡 4) X) (b : C(UnitDisk 4,space (𝓡 4) X))
    (pos : PositiveInterior (𝓡 4) o b)
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    (s : C(S,space (𝓡 4) X)) (es : InteriorEmbedding (𝓡 4) s)
    (ds : Disjoint (range b) (range s)) :
    ∃ b' Φ,Moves (𝓡 4) (range s) b b' Φ ∧ range a ⊆ exterior (𝓡 4) b' := by
  let j := SmoothInterior.inclusion (𝓡 4) X
  let F (_ : Unit) := s
  have ff : (⋃ i,range (F i)) = range s := Subset.antisymm
    (iUnion_subset fun _ => Subset.rfl) (fun _ h => mem_iUnion.mpr ⟨(),h⟩)
  obtain ⟨op,c⟩ := surface_complement (𝓡 4) (S:=fun _ : Unit => S) F (fun _ => es)
  rw [ff] at op c
  have ov := (openEmbedding (𝓡 4) X).isOpenMap _ op
  obtain ⟨x,⟨y,hy,rfl⟩,off⟩ :=
    lower_dimensional_image P dim a da _ ov (c.nonempty.image j)
  have oo : IsOpen ((range s)ᶜ \ j ⁻¹' range a) :=
    op.sdiff ((isCompact_range da.continuous).isClosed.preimage j.continuous)
  letI := euclidean (𝓡 4) X
  letI := manifold (𝓡 4) X
  letI : ChartedSpace (Euc 4) ((𝓡 4).interior X) := euclidean (𝓡 4) X
  letI : IsManifold (𝓡 4) ∞ ((𝓡 4).interior X) := manifold (𝓡 4) X
  obtain ⟨b',p',_,sub⟩ := positive_ball o oo (x:=y) ⟨hy,off⟩
  have mv := lemma_7_2 (𝓡 4) (S:=fun _ : Unit => S) F (fun _ => es) o b b' pos p'
  rw [ff] at mv
  obtain ⟨Φ,m⟩ := mv ds (disjoint_left.mpr fun _ h => (sub h).1)
  refine ⟨b',Φ,m,?_⟩
  rintro x hx ⟨u,rfl⟩
  exact (sub (mem_range_self u)).2 hx
end


section
variable {N Q : Type*} [TopologicalSpace N] [TopologicalSpace Q]
  [AddCommGroup Q] [IsTopologicalAddGroup Q]

def orbit (g : C(S,N × Q)) (z : S × Q) := ((g z.1).1,z.2)

/-- The rotation construction can be made inside the whole circle orbit
regardless of the regularity of the chosen representative of the loop. -/
theorem rotation_carrier (g : C(S,N × Q)) (gi : Function.Injective g) (v : S)
    (a : FundamentalGroup Q (g v).2) :
    ∃ A : Track g g,Function.Injective A.map ∧
      (∀ z,(A.map z).1 ∈ range (orbit g)) ∧
      endTrace v A = FundamentalGroup.map (orbitInProduct (g v)) (g v).2 a := by
  let M := range (fun x => (g x).1)
  let b : C(S,M × Q) := ⟨fun x => (⟨(g x).1,mem_range_self x⟩,(g x).2),
    (g.continuous.fst.subtype_mk _).prodMk g.continuous.snd⟩
  let j : C(M × Q,N × Q) := ⟨fun z => (z.1.val,z.2),
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩
  have bj : Function.Injective b := fun x y e => gi (congrArg j e)
  have ji : Function.Injective j := fun x y e =>
    Prod.ext (Subtype.ext (congrArg Prod.fst e)) (by have k := congrArg Prod.snd e; exact k)
  obtain ⟨B,hb,eq⟩ := product_rotations j b bj v a
  let T : Track g g := B.intoAmbient j
  refine ⟨T,fun _ _ e => hb ((intoAmbient_eq_iff j ji B _ _).mp e),?_,?_⟩
  · intro z
    obtain ⟨y,hy⟩ := (B.map z).1.1.property
    exact ⟨(y,(B.map z).1.2),Prod.ext hy rfl⟩
  · refine eq.trans ?_
    obtain ⟨l,hl⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    apply CategoryTheory.End.ext
    change (a.toPath.map (orbitInProduct (b v))).map j = a.toPath.map (orbitInProduct (g v))
    rw [← hl,← Path.Homotopic.Quotient.mk_map,← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map]
    rfl

variable [T2Space (N × Q)] [SecondCountableTopology (N × Q)] [ConnectedSpace (N × Q)]
    [ChartedSpace (Euc 4) (N × Q)] [IsManifold (𝓡 4) ∞ (N × Q)]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace (Euc 1) Q] [IsManifold (𝓡 1) ∞ Q] [CompactSpace Q]

/-- For a smooth surface with differentiable full circle orbit, every
rotation class survives in the actual open exterior of the original
prescribed disk. The trace is compared under both inclusions. -/
theorem rotations_exterior
    (o : InteriorOrientation (𝓡 4) (N × Q))
    (b : C(UnitDisk 4,space (𝓡 4) (N × Q))) (pos : PositiveInterior (𝓡 4) o b)
    (s : C(S,space (𝓡 4) (N × Q))) (es : InteriorEmbedding (𝓡 4) s)
    (ds : Disjoint (range b) (range s))
    (g : C(S,N × Q)) (eg : g = (SmoothInterior.inclusion (𝓡 4) (N × Q)).comp s)
    (da : MDifferentiable ((𝓡 2).prod (𝓡 1)) (𝓡 4) (orbit g))
    (h : range g ⊆ exterior (𝓡 4) b)
    (i : C(exterior (𝓡 4) b,W)) (hi : Function.Injective i)
    (v : S) (a : FundamentalGroup Q (g v).2) :
    ∃ T : Track (inside _ g h) (inside _ g h),
      Function.Injective T.map ∧ Function.Injective (T.intoAmbient i).map ∧
      FundamentalGroup.map (Sum.inclusion (exterior (𝓡 4) b)) (inside _ g h v)
        (endTrace v T) = FundamentalGroup.map (orbitInProduct (g v)) (g v).2 a ∧
      endTrace v (T.intoAmbient i) = FundamentalGroup.map i (inside _ g h v) (endTrace v T) := by
  have gi : Function.Injective g := by
    letI := euclidean (𝓡 4) (N × Q)
    letI := manifold (𝓡 4) (N × Q)
    letI : ChartedSpace (Euc 4) ((𝓡 4).interior (N × Q)) := euclidean (𝓡 4) (N × Q)
    letI : IsManifold (𝓡 4) ∞ ((𝓡 4).interior (N × Q)) := manifold (𝓡 4) (N × Q)
    rw [eg]
    exact Subtype.val_injective.comp es.isEmbedding.injective
  have hg : range g ⊆ (SmoothInterior.inclusion (𝓡 4) (N × Q)) '' range s := by
    rintro _ ⟨x,rfl⟩
    exact ⟨s x,mem_range_self _,(DFunLike.congr_fun eg x).symm⟩
  obtain ⟨b',Φ,m,off⟩ := avoid_carrier ((𝓡 2).prod (𝓡 1))
    (by simp [Module.finrank_prod,Euc]) (orbit g) da o b pos s es ds
  obtain ⟨A,ha,ca,eq⟩ := rotation_carrier g gi v a
  obtain ⟨T,ht,ht',orig,push⟩ :=
    m.loop_exterior (𝓡 4) A ha hg h (fun z => off (ca z)) i hi
  exact ⟨T,ht,ht',(orig v).trans eq,push v⟩

end
end SurfaceConcordance.Sum.Glue
