module

public import Brunnian.AppendixTube.GlueFill

/-!
# From an exterior rose map to functions on the sphere

The extension agrees with the given map throughout the exterior and
with the specified complex-linear model on the inner half of every
tube. It has exactly the link components as its coordinate zero sets,
and at most one coordinate differs from 1 anywhere on the sphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube.Tubes
open Set Function Topology Appendix Bouquet EdgeCover Polar

variable {n m : ℕ} {L : Link n m} (T : Tubes L)

theorem on_component (i j : Fin m) (p : S n × ℂ) :
    T.map i p ∈ L.component j ↔ j = i ∧ p.2 = 0 := by
  constructor
  · rintro ⟨u,e⟩
    rw [← T.core] at e
    exact ⟨(T.joint e).1,congrArg Prod.snd (T.joint e).2.symm⟩
  · rintro ⟨rfl,h⟩
    exact ⟨p.1,(T.core j _).symm.trans (congrArg (T.map j) (Prod.ext rfl h.symm))⟩

variable (g : C(T.X,Rose m))
    (h : ∀ i, (g.comp (T.face i)).Homotopic ((Wedge.loop () i).comp ContinuousMap.snd))

include h in
theorem functions_exact :
    ∃ F : Fin m → C(S (n+2),ℂ),
      (∀ i x, F i x = 0 ↔ x ∈ L.component i) ∧
      (∀ x i j, F i x ≠ 1 → F j x ≠ 1 → i = j) ∧
      (∀ i u w, ‖w‖ ≤ (1/2 : ℝ) → F i (T.map i (u,w)) = 2*w) ∧
      ∀ (x : T.X) i, F i x.val = ((g x).val.2 i).val := by
  let H (i : Fin m) := Classical.choice (h i)
  obtain ⟨k,a,b⟩ := T.strip_glue ((values m).comp g) (fun i => filling (H i))
    (fun i u c => fill_rim (H i) u c)
  have out (x : T.X) : k x.val = values m (g x) := a x
  have disk (i p) : k (T.strip i p) = fill (H i) p := b i p
  refine ⟨fun i => ⟨fun y => k y i,(continuous_apply i).comp k.continuous⟩,?_,?_,?_,?_⟩
  · intro j y
    change k y j = 0 ↔ _
    rcases T.strip_cover y with e|⟨i,p,rfl⟩
    · have v : k y = values m (g ⟨y,e⟩) := out ⟨y,e⟩
      rw [v]
      exact iff_of_false (values_ne _ _)
        (fun w => T.exterior_sub e (mem_iUnion.mpr ⟨j,w⟩))
    rw [disk,fill_zero]
    exact (T.on_component i j (p.1,p.2.val)).symm
  · intro y
    change Sparse (k y)
    rcases T.strip_cover y with e|⟨i,p,rfl⟩
    · have v : k y = values m (g ⟨y,e⟩) := out ⟨y,e⟩
      rw [v]
      exact values_sparse _
    rw [disk]
    exact fill_sparse _ _
  · intro i u w hw
    let z : Disk := ⟨w,mem_closedBall_zero_iff.mpr (hw.trans (by norm_num))⟩
    change k (T.strip i (u,z)) i = 2*w
    rw [disk,fill_small _ _ hw,branch_self]
  · intro x i
    exact congrFun (out x) i

include h in
theorem functions :
    ∃ F : Fin m → C(S (n+2),ℂ),
      (∀ i x, F i x = 0 ↔ x ∈ L.component i) ∧
      (∀ x i j, F i x ≠ 1 → F j x ≠ 1 → i = j) ∧
      ∀ i u w, ‖w‖ ≤ (1/2 : ℝ) → F i (T.map i (u,w)) = 2*w := by
  obtain ⟨F,a,b,c,_⟩ := T.functions_exact g h
  exact ⟨F,a,b,c⟩

end Brunnian.AppendixTube.Tubes
