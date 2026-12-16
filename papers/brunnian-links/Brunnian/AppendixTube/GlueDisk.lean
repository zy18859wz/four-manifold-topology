module

public import Brunnian.AppendixTube.Boundary

/-!
# Gluing on the compact exterior and the closed tubes

Maps agreeing on the common faces descend to the sphere. The proof
uses a finite union of compact images for each closed inverse image.
No collar or extension hypothesis on the target is needed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology Appendix

abbrev Disk := ↥(Metric.closedBall (0:ℂ) 1)

@[simp] theorem disk_le (z : Disk) : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property

def onRim (c : Circle) : Disk :=
  ⟨c.val,mem_closedBall_zero_iff.mpr (Circle.norm_coe c).le⟩

namespace Tubes
variable {n m : ℕ} {L : Link n m} (T : Tubes L) {Z : Type}

def strip (i : Fin m) (p : S n × Disk) : S (n+2) :=
  T.map i (p.1,p.2.val)

theorem strip_continuous (i : Fin m) : Continuous (T.strip i) :=
  (T.op i).continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val)

theorem strip_cover (y : S (n+2)) : y ∈ T.exterior ∨ ∃ i p, T.strip i p = y := by
  by_cases h : y ∈ ⋃ i, T.tube i
  · obtain ⟨i,⟨u,w⟩,a,rfl⟩ := mem_iUnion.mp h
    exact Or.inr ⟨i,(u,⟨w,Metric.ball_subset_closedBall a.2⟩),rfl⟩
  exact Or.inl h

theorem strip_joint {i j : Fin m} {p q : S n × Disk} (h : T.strip i p = T.strip j q) :
    i = j ∧ p = q := by
  obtain ⟨e,a⟩ := T.joint h
  exact ⟨e,Prod.ext (congrArg (fun z : S n × ℂ => z.1) a)
    (Subtype.ext (congrArg (fun z : S n × ℂ => z.2) a))⟩

theorem strip_values (f : T.X → Z) (q : Fin m → S n × Disk → Z)
    (h : ∀ i u c, q i (u,onRim c) = f (T.face i (u,c))) (y : S (n+2)) :
    ∃ z, (∀ x : T.X, x.val = y → z = f x) ∧
      ∀ i p, T.strip i p = y → z = q i p := by
  by_cases a : y ∈ T.exterior
  · refine ⟨f ⟨y,a⟩,fun x e => congrArg f (Subtype.ext e.symm),?_⟩
    rintro i ⟨u,w⟩ rfl
    have r : ‖w.val‖ = 1 := le_antisymm (disk_le w)
      ((T.in_exterior i (u,w.val)).mp a)
    exact (h i u ⟨w.val,mem_sphere_zero_iff_norm.mpr r⟩).symm
  obtain ⟨i,p,rfl⟩ := (T.strip_cover y).resolve_left a
  refine ⟨q i p,fun x e => (a (e ▸ x.property)).elim,?_⟩
  intro j p' e
  obtain ⟨rfl,rfl⟩ := T.strip_joint e
  rfl

variable [TopologicalSpace Z]

theorem strip_glue (f : C(T.X,Z)) (q : Fin m → C(S n × Disk,Z))
    (h : ∀ i u c, q i (u,onRim c) = f (T.face i (u,c))) :
    ∃ k : C(S (n+2),Z), (∀ x : T.X, k x.val = f x) ∧
      ∀ i p, k (T.strip i p) = q i p := by
  choose k hk using T.strip_values f (fun i => q i) h
  have a (x : T.X) : k x.val = f x := (hk _).1 x rfl
  have r (i p) : k (T.strip i p) = q i p := (hk _).2 i p rfl
  refine ⟨⟨k,continuous_iff_isClosed.mpr ?_⟩,a,r⟩
  intro U hu
  have e : k ⁻¹' U = Subtype.val '' (f ⁻¹' U) ∪ ⋃ i, T.strip i '' ((q i) ⁻¹' U) := by
    ext y
    constructor
    · intro hy
      rcases T.strip_cover y with m | ⟨i,p,rfl⟩
      · exact Or.inl ⟨⟨y,m⟩,by rw [mem_preimage,← a]; exact hy,rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨i,p,by rw [mem_preimage,← r]; exact hy,rfl⟩)
    · rintro (⟨x,hx,rfl⟩|w)
      · rw [mem_preimage,a]
        exact hx
      obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp w
      rw [mem_preimage,r]
      exact hp
  rw [e]
  exact ((hu.preimage f.continuous).isCompact.image continuous_subtype_val).isClosed.union
    (isClosed_iUnion_of_finite fun i =>
      ((hu.preimage (q i).continuous).isCompact.image (T.strip_continuous i)).isClosed)

end Tubes
end Brunnian.AppendixTube
