import SurfaceConcordance.SumFactors
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The group calculation for gluing a tubular neighbourhood back to
the exterior. No group of the boundary, tube or surface is assumed abelian. -/
noncomputable section
namespace SurfaceConcordance.Exterior
open Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u


section
variable {T E N X : Type u} [Group T] [Group E] [Group N] [Group X]
  (p : T →* E) (q : T →* N) (i : E →* X) (j : N →* X)

/-- The universal property of the pushout of the two indicated maps. -/
def Amalgam : Prop :=
  (∀ t,i (p t) = j (q t)) ∧
  ∀ (G : Type u) [Group G] (r : E →* G) (s : N →* G),
    (∀ t,r (p t) = s (q t)) →
    ∃! f : X →* G, (∀ a,f (i a) = r a) ∧ ∀ b,f (j b) = s b

variable (vk : Amalgam p q i j) (onto : Function.Surjective q)
include vk onto

theorem descend {G : Type u} [Group G] (r : E →* G) (kill : q.ker ≤ (r.comp p).ker) :
    ∃ f : X →* G, ∀ x, f (i x) = r x := by
  let s := q.liftOfSurjective onto ⟨r.comp p,kill⟩
  have comm (t : T) : r (p t) = s (q t) :=
    (q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv onto)
      ⟨r.comp p,kill⟩ t).symm
  obtain ⟨f,h,_⟩ := (vk.2 G r s comm).exists
  exact ⟨f,h⟩

theorem left_surjective : Function.Surjective i := by
  have hk : q.ker ≤ (i.rangeRestrict.comp p).ker := by
    intro t ht
    apply Subtype.ext
    exact (vk.1 t).trans ((congrArg j (show q t = 1 from ht)).trans (map_one j))
  obtain ⟨f,hf⟩ := descend p q i j vk onto i.rangeRestrict hk
  let g := i.range.subtype.comp f
  have left (a) : g (i a) = i a := congrArg Subtype.val (hf a)
  have right (b) : g (j b) = j b := by
    obtain ⟨t,rfl⟩ := onto b
    rw [← vk.1]
    exact left _
  have eq : g = MonoidHom.id X :=
    (vk.2 X i j vk.1).unique ⟨left,right⟩ ⟨fun _ => rfl,fun _ => rfl⟩
  intro x
  have hx : g x ∈ i.range := (f x).property
  rwa [eq] at hx

theorem left_kernel :
    i.ker = Subgroup.normalClosure (p '' (q.ker : Set T)) := by
  let H := Subgroup.normalClosure (p '' (q.ker : Set T))
  apply le_antisymm
  · have hk : q.ker ≤ ((QuotientGroup.mk' H).comp p).ker := by
      intro t ht
      exact (QuotientGroup.eq_one_iff (N:=H) (p t)).mpr
        (Subgroup.subset_normalClosure ⟨t,ht,rfl⟩)
    obtain ⟨f,hf⟩ := descend p q i j vk onto (QuotientGroup.mk' H) hk
    intro x hx
    apply (QuotientGroup.eq_one_iff (N:=H) x).mp
    exact (hf x).symm.trans ((congrArg f (show i x = 1 from hx)).trans (map_one f))
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨t,ht,rfl⟩
    exact (vk.1 t).trans ((congrArg j (show q t = 1 from ht)).trans (map_one j))

theorem left_bijective (kill : q.ker ≤ p.ker) : Function.Bijective i := by
  obtain ⟨f,hf⟩ := descend p q i j vk onto (MonoidHom.id E) kill
  exact ⟨Function.LeftInverse.injective (g:=f) hf,left_surjective p q i j vk onto⟩

end
end SurfaceConcordance.Exterior

