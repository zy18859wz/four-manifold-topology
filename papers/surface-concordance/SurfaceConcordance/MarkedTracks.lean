import SurfaceConcordance.SubgroupCover
import SurfaceConcordance.Tracks
import SurfaceConcordance.SpatialCount

/-! Corrected Definition 2.9. Construct the spatial lift of a track with arbitrary
clock by covering homotopy lifting applied in source time. For a family with fixed
end maps the terminal lift is constant in the family parameter. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SurfaceConcordance
open Filter Topology
variable {S E X : Type*} [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace X]
namespace Track
variable {f g : C(S,X)} (A : Track f g)
def spaceHomotopy : f.Homotopy g where
  toFun z := (A.map (z.2,z.1)).1
  continuous_toFun := continuous_fst.comp (A.map.continuous.comp continuous_swap)
  map_zero_left z := congrArg Prod.fst (A.bottom.self_of_nhds z)
  map_one_left z := congrArg Prod.fst (A.top.self_of_nhds z)

variable (p : C(E,X)) (hp : IsCoveringMap (p : E → X)) (F : C(S,E))
  (hf : (p : E → X) ∘ F = f)

def liftFrom : C(S × I,E) :=
  (hp.liftHomotopy A.spaceHomotopy.toContinuousMap F (fun z => (A.spaceHomotopy.apply_zero z).trans
    (congrFun hf z).symm)).comp .prodSwap

theorem liftFrom_projects (u : S × I) : p (A.liftFrom p hp F hf u) = (A.map u).1 :=
  congrFun (hp.liftHomotopy_lifts A.spaceHomotopy.toContinuousMap F (fun z => (A.spaceHomotopy.apply_zero z).trans (congrFun hf z).symm)) (u.2,u.1)
theorem liftFrom_start (z : S) : A.liftFrom p hp F hf (z,0) = F z :=
  hp.liftHomotopy_zero A.spaceHomotopy.toContinuousMap F (fun w => (A.spaceHomotopy.apply_zero w).trans (congrFun hf w).symm) z

theorem liftFrom_unique (L : C(S × I,E)) (h : ∀ u, p (L u) = (A.map u).1)
    (h0 : ∀ z, L (z,0) = F z) : L = A.liftFrom p hp F hf := by
  have key := (hp.eq_liftHomotopy_iff' (H := A.spaceHomotopy.toContinuousMap) (f := F)
    (fun z => (A.spaceHomotopy.apply_zero z).trans (congrFun hf z).symm) (L.comp .prodSwap)).mpr
    ⟨funext (fun z => h (z.2,z.1)),h0⟩
  exact ContinuousMap.ext (fun u => DFunLike.congr_fun key (u.2,u.1))

def terminalLift : C(S,E) := (A.liftFrom p hp F hf).comp ((ContinuousMap.id S).prodMk (.const S 1))
theorem terminalLift_projects : (p : E → X) ∘ A.terminalLift p hp F hf = g :=
  funext (fun z => (A.liftFrom_projects p hp F hf (z,1)).trans
    (congrArg Prod.fst (A.top.self_of_nhds z)))

theorem homotopic_terminalLift : F.Homotopic (A.terminalLift p hp F hf) :=
  ⟨{ toContinuousMap := (A.liftFrom p hp F hf).comp .prodSwap
     map_zero_left := A.liftFrom_start p hp F hf
     map_one_left := fun _ => rfl }⟩

/-- Any jointly continuous family of tracks with the same ends fixes the terminal
lift. This does not need uniform collars or connectedness of the surface. -/
theorem terminalLift_family (T : I → Track f g)
    (cont : Continuous fun a : I × (S × I) => (T a.1).map a.2)
    (r s : I) : (T r).terminalLift p hp F hf = (T s).terminalLift p hp F hf := by
  let H : C(I × (I × S),X) := ⟨fun a => ((T a.2.1).map (a.2.2,a.1)).1,
    continuous_fst.comp (cont.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))⟩
  let F' : C(I × S,E) := F.comp .snd
  have h0 (u : I × S) : H (0,u) = p (F' u) :=
    (congrArg Prod.fst ((T u.1).bottom.self_of_nhds u.2)).trans (congrFun hf u.2).symm
  let D := hp.liftHomotopy H F' h0
  have eq (u : I) : (D.comp ⟨fun a : S × I => (a.2,u,a.1),
      continuous_snd.prodMk (continuous_const.prodMk continuous_fst)⟩) =
      (T u).liftFrom p hp F hf :=
    (T u).liftFrom_unique p hp F hf _ (fun a => congrFun (hp.liftHomotopy_lifts H F' h0) _)
      (fun z => hp.liftHomotopy_zero H F' h0 _)
  apply ContinuousMap.ext
  intro z
  have hD (u : I) : p (D (1,u,z)) = g z :=
    (congrFun (hp.liftHomotopy_lifts H F' h0) _).trans
      (congrArg Prod.fst ((T u).top.self_of_nhds z))
  exact (DFunLike.congr_fun (eq r) (z,1)).symm.trans
    ((hp.const_of_comp (D.continuous.comp (continuous_const.prodMk
      (continuous_id.prodMk continuous_const))) (fun a b => (hD a).trans (hD b).symm) r s).trans
      (DFunLike.congr_fun (eq s) (z,1)))

end Track

variable [PathConnectedSpace S] [LocallyPathConnectedSpace S] (f g : C(S,X))
  (v : S) {x : X} (basePath : Path x (f v)) (C : SubgroupCover x (surfaceImage f v basePath))

/-- Corrected marking for endpoints. Only the terminal lift is chosen freely. -/
structure EndMark where
  terminal : C(S,C.Total)
  projects : (C.projection : C.Total → X) ∘ terminal = g
  homotopic : (C.preferred f v basePath).Homotopic terminal

namespace EndMark
variable {f g v basePath C}
def IsMarked (m : EndMark f g v basePath C) (A : Track f g) : Prop :=
  A.terminalLift C.projection C.covering (C.preferred f v basePath)
    (C.preferred_spec f v basePath).2.1 = m.terminal

theorem isMarked_iff (m : EndMark f g v basePath C) (A : Track f g) :
    m.IsMarked A ↔ ∃ L : C(S × I,C.Total), (∀ u, C.projection (L u) = (A.map u).1) ∧
      (∀ z, L (z,0) = C.preferred f v basePath z) ∧ (∀ z, L (z,1) = m.terminal z) := by
  let F := C.preferred f v basePath
  let hf := (C.preferred_spec f v basePath).2.1
  constructor
  · intro h
    exact ⟨A.liftFrom _ C.covering F hf,A.liftFrom_projects _ C.covering F hf,A.liftFrom_start _ C.covering F hf,
      fun z => DFunLike.congr_fun h z⟩
  · rintro ⟨L,h,h0,h1⟩
    have eq := A.liftFrom_unique _ C.covering F hf L h h0
    exact ContinuousMap.ext fun z => (DFunLike.congr_fun eq (z,1)).symm.trans (h1 z)

theorem isMarked_family (m : EndMark f g v basePath C) (T : I → Track f g)
    (cont : Continuous fun a : I × (S × I) => (T a.1).map a.2) (r s : I) :
    m.IsMarked (T r) ↔ m.IsMarked (T s) := by
  unfold IsMarked
  rw [Track.terminalLift_family _ _ _ _ T cont r s]
end EndMark
end SurfaceConcordance
