import SurfaceConcordance.SevenBallCollapse
import SurfaceConcordance.SevenTubeLoops
import SurfaceConcordance.SevenRotateSplit
import SurfaceConcordance.SevenCarry

/-! The fundamental group of the actual metric sphere product, and the old-factor isomorphism for gluing simply connected summands. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Set Filter Topology Geometric Manifold Exterior Sum.Glue
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold

open SurfaceConcordance.Sum

theorem round_simple : SimplyConnectedSpace Round := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨round_connected,?_⟩
  intro x p
  have ne := ne_neg_of_mem_unit_sphere ℝ x
  obtain ⟨q,h,off⟩ := External.path_avoid_point (n:=2) (by decide) x x (-x) ne ne p
  let K : Set Round := {-x}ᶜ
  letI : ContractibleSpace K := Exterior.punctured (-x)
  let z : K := ⟨x,ne⟩
  let a : Path z z := ⟨⟨fun t => ⟨q t,off t⟩,q.continuous.subtype_mk _⟩,
    Subtype.ext q.source,Subtype.ext q.target⟩
  exact h.trans ((SimplyConnectedSpace.paths_homotopic a (Path.refl z)).map (Sum.inclusion K))

theorem pair_trivial (p : PairSpace) : Subsingleton (FundamentalGroup PairSpace p) := by
  letI := round_simple
  exact ⟨fun _ _ => (Separation.Rotate.projectBoth_bij p).injective (Subsingleton.elim _ _)⟩

theorem old_bijective {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] [T2Space Z]
    {k : ℕ} {P : Fin k → Type} [∀ i,TopologicalSpace (P i)] [∀ i,T2Space (P i)]
    {p : ∀ i,P i} {z : Z} {w : W} {K : Subgroup (FundamentalGroup W w)}
    (M : Decomposition W w Z z P p K) (triv : ∀ i, Subsingleton (FundamentalGroup (P i) (p i))) :
    Function.Bijective M.fillOld.into := by
  have side (i : Fin k) (a : FundamentalGroup (M.side i).U (M.side i).v) :
      (M.side i).hom a = 1 := by
    have e : a = 1 := (M.fillSide i).fillEquiv.injective ((triv i).elim _ _)
    rw [e,map_one]
  obtain ⟨r,left,_⟩ := M.retraction
  have eq : M.old.hom.comp r = MonoidHom.id (FundamentalGroup W w) := by
    apply (M.universal _ M.old.hom (fun i => (M.side i).hom)).unique
    · exact ⟨fun x => congrArg M.old.hom (left x),fun i a => by rw [side,map_one]⟩
    · exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  refine ⟨M.fillOld.into_injective M.inj_old,fun y => ⟨M.fillOld.fillEquiv (r y),?_⟩⟩
  rw [M.fillOld.into_apply]
  exact DFunLike.congr_fun eq y

end SurfaceConcordance.GraphBuild.Stabilize
