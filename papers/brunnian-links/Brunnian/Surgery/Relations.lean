module

public import Brunnian.Essential.Hall
public import Brunnian.Geometry.Excision

/-!
# Presentations from a sequence of attachments

The universal property is kept until the last step. The successive relations
are read on one common domain. In particular a change of the path to any
one attaching region need not be coordinated with changes at other regions.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set Subgroup

variable {ι : Type} {A B C D : Type} [Group A] [Group B] [Group C] [Group D]

structure Relations (q : A →* B) (x : ι → A) : Prop where
  onto : Surjective q
  kills : ∀ i, q (x i) = 1
  factor : ∀ {G : Type} [Group G] (f : A →* G), (∀ i, f (x i) = 1) →
    ∃ g : B →* G, ∀ a, g (q a) = f a

namespace Relations
variable {q : A →* B} {x : ι → A}

theorem kernel (h : Relations q x) : q.ker = normalClosure (range x) := by
  refine le_antisymm ?_ (normalClosure_le_normal ?_)
  · let L := normalClosure (range x)
    let p := QuotientGroup.mk' L
    have hp : ∀ i, p (x i) = 1 := fun i =>
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (mem_range_self i))
    obtain ⟨g,hg⟩ := h.factor p hp
    intro a ha
    change a ∈ L
    apply (QuotientGroup.eq_one_iff _).mp
    change p a = 1
    rw [← hg,MonoidHom.mem_ker.mp ha,map_one]
  · rintro _ ⟨i,rfl⟩
    exact MonoidHom.mem_ker.mpr (h.kills i)

theorem empty [IsEmpty ι] (b : Bijective q) : Relations q x := by
  let e := MulEquiv.ofBijective q b
  exact ⟨b.2,isEmptyElim,fun f _ =>
    ⟨f.comp e.symm.toMonoidHom,fun a => congrArg f (e.symm_apply_apply a)⟩⟩

theorem rebase (h : Relations q x) {r : A →* C} (e : B ≃* C)
    (he : ∀ a, r a = e (q a)) : Relations r x := by
  refine ⟨?_,fun i => by rw [he,h.kills,map_one],?_⟩
  · exact (funext he : (r : A → C) = e ∘ q).symm ▸ e.surjective.comp h.onto
  · intro G _ f hf
    obtain ⟨g,hg⟩ := h.factor f hf
    exact ⟨g.comp e.symm.toMonoidHom,fun a => by
      rw [he,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply,hg]⟩

theorem finish {r : B →* C} (t : ι)
    (h : Relations q (fun i : {i // i ≠ t} => x i.val))
    (k : Relations r (fun _ : Unit => q (x t))) :
    Relations (r.comp q) x := by
  refine ⟨k.onto.comp h.onto,?_,?_⟩
  · intro i
    by_cases hi : i = t
    · subst i
      exact k.kills ()
    · rw [MonoidHom.comp_apply,h.kills ⟨i,hi⟩,map_one]
  · intro G _ f hf
    obtain ⟨g,hg⟩ := h.factor f (fun i => hf i.val)
    obtain ⟨l,hl⟩ := k.factor g (fun _ => (hg _).trans (hf _))
    exact ⟨l,fun a => (hl _).trans (hg a)⟩

theorem conjugate_one {a : A} (h : Relations q (fun _ : Unit => a)) (w : A) :
    Relations q (fun _ : Unit => w * a * w⁻¹) := by
  refine ⟨h.onto,fun _ => by rw [map_mul,map_mul,h.kills (),map_inv,mul_one,mul_inv_cancel],
    fun f hf => h.factor f (fun _ => ?_)⟩
  have e := hf ()
  rw [map_mul,map_mul,map_inv,mul_inv_eq_one] at e
  exact mul_left_cancel (e.trans (mul_one _).symm)

end Relations

namespace PiPushout

variable {i : D →* A} {l : D →* B} {a : A →* C} {b : B →* C}

theorem onto_of_trivial (P : PiPushout i l a b) (h : Subsingleton A) : Surjective b := by
  have hb (d : D) : b (l d) = 1 := by rw [← P.comm,h.elim (i d) 1,map_one]
  obtain ⟨g,_,hg⟩ := P.lift (1 : A →* b.range) b.rangeRestrict
    (fun d => Subtype.ext (hb d).symm)
  have he : b.range.subtype.comp g = MonoidHom.id C := by
    apply P.unique
    · intro z
      rw [h.elim z 1,map_one,map_one,map_one]
    · intro z
      rw [MonoidHom.comp_apply,hg]
      rfl
  intro z
  have hz := DFunLike.congr_fun he z
  exact (show (g z).val = z from hz) ▸ (g z).property

/-- In a pushout with one simply connected side and an infinite cyclic
interface the map from the other side imposes exactly one relation. -/
theorem one_relation (P : PiPushout i l a b) (h : Subsingleton A) (e : Zed ≃* D) :
    Relations b (fun _ : Unit => l (e zGen)) := by
  refine ⟨P.onto_of_trivial h,fun _ => ?_,?_⟩
  · rw [← P.comm,h.elim (i _) 1,map_one]
  · intro G _ f hf
    have H : f.comp l = 1 := cyclic_ext e (hf ())
    have he (z : D) : (1 : A →* G) (i z) = f (l z) := (DFunLike.congr_fun H z).symm
    obtain ⟨k,_,hk⟩ := P.lift _ _ he
    exact ⟨k,hk⟩

end PiPushout
end Brunnian
