import VIIIHyperbolicGeometryCover
import VIIIPeripheralComparison

/-! A horotorus sufficiently far into a noncompact finite-volume end lies in
every product neighborhood of the knot. Its two lattice directions remain
independent because it is a slice of the genuine cusp subgroup cover. -/
noncomputable section
open Set Function Topology CategoryTheory OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
open Rim Rim.OrientedCap Rim.OrientedCap.TorusLevels RimIncidence Rim.RoofStep

/-- The upper-half-space thick–thin theorem in the form used here. One
rank-two parabolic end in each noncompact quotient suffices. In its
subgroup cover, horizontal tori escape every compact set downstairs. -/
def CuspEnds : Prop :=
  ∀ (G : Type) [Group G] (A : Lattice G), ¬CompactSpace (Orbit A.rho) →
    ∃ (H : Subgroup G) (c : Torus × ℝ ≃ₜ Orbit (A.rho.comp H.subtype)),
      ∀ C : Set (Orbit A.rho), IsCompact C → ∃ t : ℝ,
        ∀ x : Torus, A.intermediate H (c (x,t)) ∉ C

theorem Model.noncompact {K : ClassicalKnot} (M : Model K) : ¬CompactSpace (Orbit M.lattice.rho) := by
  intro h
  letI:=h
  haveI : CompactSpace (OpenComplement K.val) := M.exterior.compactSpace
  letI : ConnectedSpace (StandardSphere 3) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by
      rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
      norm_num) _ (by norm_num : (0:ℝ)≤1))
  let S := range K.val
  have closed : IsClosed S := (isCompact_range K.property.isEmbedding.continuous).isClosed
  have coclosed : IsClosed Sᶜ := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (OpenComplement K.val))).isClosed
  rcases isClopen_iff.mp (show IsClopen S from ⟨closed,isClosed_compl_iff.mp coclosed⟩) with empty|whole
  · let u : StandardSphere 1:=⟨EuclideanSpace.single (0:Fin 2) (1:ℝ),by simp⟩
    exact ((show S.Nonempty from ⟨K.val u,u,rfl⟩).ne_empty) empty
  · apply M.base.2
    change M.base.val ∈ S
    rw [whole]
    exact mem_univ _

private theorem slice_injective (t : ℝ) (p : Torus) :
    Injective (onLoops ((ContinuousMap.id Torus).prodMk (.const Torus t)) p) := by
  let f := (ContinuousMap.id Torus).prodMk (.const Torus t)
  let g : C(Torus × ℝ,Torus) := .fst
  intro x y h
  have k:=congrArg (onLoops g (f p)) h
  change onLoops g (f p) (onLoops f p x)=onLoops g (f p) (onLoops f p y) at k
  rw [←onLoops_comp,←onLoops_comp] at k
  exact (loopEquiv (Homeomorph.refl Torus).toHomotopyEquiv p).injective k

private theorem covering_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (hh : IsCoveringMap f) (p : X) : Injective (onLoops f p) := by
  intro a b h
  apply MulOpposite.unop_injective
  apply End.ext
  apply hh.injective_path_homotopic_map p p
  exact congrArg (fun l => (MulOpposite.unop l).asHom) h

private theorem compose_injective {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : X)
    (a : Injective (onLoops f x)) (b : Injective (onLoops g (f x))) :
    Injective (onLoops (g.comp f) x) := by
  intro t u h
  exact a (b (by simpa only [onLoops_comp] using h))

/-- A genuine injective torus map in the given product neighborhood of
the knot, with no agreement with a preferred cusp or tubular marking. -/
theorem deep_torus (cusp : CuspEnds) (inv : InteriorOpenness) {K : ClassicalKnot}
    (M : Model K) (D : Tube K) :
    ∃ f : C(Torus,OpenComplement K.val), Injective (onLoops f (1,1)) ∧ ∀x,(f x).val∈range D.map := by
  obtain ⟨U,op,cores,sub⟩:=D.open_core inv
  let outside : C((Uᶜ : Set (StandardSphere 3)),OpenComplement K.val) :=
    ⟨fun x=>⟨x.val,fun h=>x.2 (cores h)⟩,continuous_subtype_val.subtype_mk _⟩
  letI : CompactSpace (Uᶜ : Set (StandardSphere 3)) := isCompact_iff_compactSpace.mp op.isClosed_compl.isCompact
  let toOrbit := (⟨M.exterior.symm,M.exterior.symm.continuous⟩ : C(OpenComplement K.val,Orbit M.lattice.rho)).comp outside
  obtain ⟨H,c,far⟩:=cusp _ M.lattice M.noncompact
  obtain ⟨t,avoids⟩:=far (range toOrbit) (isCompact_range toOrbit.continuous)
  let level : C(Torus,Orbit (M.lattice.rho.comp H.subtype)) :=
    (⟨c,c.continuous⟩ : C(Torus × ℝ,Orbit (M.lattice.rho.comp H.subtype))).comp ((ContinuousMap.id _).prodMk (.const _ t))
  let proj : C(Orbit (M.lattice.rho.comp H.subtype),Orbit M.lattice.rho) :=
    ⟨M.lattice.intermediate H,(M.lattice.covering H).continuous⟩
  let f := (⟨M.exterior,M.exterior.continuous⟩ : C(Orbit M.lattice.rho,OpenComplement K.val)).comp (proj.comp level)
  refine ⟨f,compose_injective _ _ _ (compose_injective _ _ _ ?_ ?_) ?_,?_⟩
  · exact compose_injective _ _ _ (slice_injective t _) (loopEquiv c.toHomotopyEquiv _).injective
  · exact covering_injective proj (M.lattice.covering H) _
  · exact (loopEquiv M.exterior.toHomotopyEquiv _).injective
  · intro x
    apply sub
    by_contra h
    exact avoids x ⟨⟨(f x).val,h⟩,M.exterior.symm_apply_apply _⟩

theorem peripheral (cusp : CuspEnds) (inv : InteriorOpenness) {K : ClassicalKnot}
    (h : Hyperbolic K) : IncompressiblePeriphery K := by
  intro d hd core t ht
  let D : Tube K:=⟨d,hd,core⟩
  have same : t=D.boundary := by
    apply ContinuousMap.ext
    intro w
    apply Subtype.ext
    exact (ht w.1 w.2).trans (D.boundary_apply w).symm
  rw [same]
  obtain ⟨f,faith,small⟩:=deep_torus cusp inv h.some D
  obtain ⟨m,⟨hom⟩⟩:=angular_factor D f small
  have comp:=homotopy_injective hom (1,1) faith
  have inj := torus_factor (1,1) (m (1,1)) (onLoops m _) (onLoops D.boundary _)
    (by intro a b hab; apply comp; simpa only [onLoops_comp,MonoidHom.comp_apply] using hab)
  let p := PathConnectedSpace.somePath (m (1,1)) ((1:Circle),(1:Circle))
  intro x y eqn
  apply (rebase p).injective
  apply inj
  rw [rebase_naturality,rebase_naturality,eqn]

end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Model.noncompact
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.deep_torus
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.peripheral
