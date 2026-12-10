import Mathlib.GroupTheory.PushoutI

/-! # An embedding criterion for group pushouts

This is the subgroup normal-form criterion of §5.3 of Niu v2, generalized
to a family of vertex groups sharing a single edge group. The only
intersection condition needed is reflection of membership in the edge
image by each of the vertical vertex maps.
-/

namespace EmbeddedSurfaces.Amalgam
open Monoid Monoid.PushoutI

variable {ι : Type*} {U G : ι → Type*} {C H : Type*}
  [∀ i, Group (U i)] [∀ i, Group (G i)] [Group C] [Group H]
  (small : ∀ i, C →* U i) (large : ∀ i, H →* G i)
  (δ : C →* H) (f : ∀ i, U i →* G i)
  (comm : ∀ i, (f i).comp (small i) = (large i).comp δ)

/-- The induced homomorphism of amalgams, formed by the universal property. -/
def induced : PushoutI small →* PushoutI large :=
  PushoutI.lift (fun i => (of (φ := large) i).comp (f i)) ((base large).comp δ) (by
    intro i
    rw [MonoidHom.comp_assoc, comm, ← MonoidHom.comp_assoc, of_comp_eq_base])

@[simp] theorem induced_of (i : ι) (a : U i) :
    induced small large δ f comm (of i a) = of i (f i a) := lift_of _ _ _ _

@[simp] theorem induced_base (c : C) :
    induced small large δ f comm (base small c) = base large (δ c) := lift_base _ _ _ _

variable (hf : ∀ i, Function.Injective (f i))

private def mappedWord (w : CoprodI.Word U) : CoprodI.Word G where
  toList := w.toList.map fun a => ⟨a.1, f a.1 a.2⟩
  ne_one := by
    rintro _ h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact fun he => w.ne_one a ha (hf _ (he.trans (map_one _).symm))
  chain_ne := (List.isChain_map _).mpr w.chain_ne

private theorem mappedWord_prod (w : CoprodI.Word U) :
    induced small large δ f comm (ofCoprodI w.prod) =
      ofCoprodI (φ := large) (mappedWord f hf w).prod := by
  simp [mappedWord, CoprodI.Word.prod, map_list_prod, List.map_map, Function.comp_def]

private theorem normalized_reduced {d : NormalWord.Transversal small} (w : NormalWord d) :
    Reduced small w.toWord := by
  rintro a ha hr
  have h₁ := (d.compl a.1).equiv_snd_eq_self_of_mem_of_one_mem
    (one_mem _) (w.normalized a.1 a.2 ha)
  have h₂ := (d.compl a.1).equiv_snd_eq_one_of_mem_of_one_mem (d.one_mem _) hr
  exact w.ne_one a ha (congrArg Subtype.val (h₁.symm.trans h₂))

include hf in
/-- Injective edge maps and injective vertical maps with the edge
intersection property induce an injection between the pushouts. -/
theorem induced_injective
    (hs : ∀ i, Function.Injective (small i)) (hl : ∀ i, Function.Injective (large i))
    (hδ : Function.Injective δ)
    (reflects : ∀ i x, f i x ∈ (large i).range → x ∈ (small i).range) :
    Function.Injective (induced small large δ f comm) := by
  classical
  obtain ⟨d⟩ := NormalWord.transversal_nonempty small hs
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  let w : NormalWord d := NormalWord.equiv x
  have hw : w.prod = x := (NormalWord.equiv (d := d)).symm_apply_apply x
  rw [← hw, NormalWord.prod, map_mul, induced_base, mappedWord_prod _ _ _ _ _ hf] at hx
  have hred : Reduced large (mappedWord f hf w.toWord) := by
    intro a ha hmem
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
    exact normalized_reduced small w a ha' (reflects _ _ hmem)
  have hempty := hred.eq_empty_of_mem_range hl
    (show ofCoprodI (mappedWord f hf w.toWord).prod ∈ (base large).range from
      ⟨(δ w.head)⁻¹, by rw [map_inv]; exact (inv_eq_of_mul_eq_one_right hx)⟩)
  have hwempty : w.toWord = CoprodI.Word.empty := by
    apply CoprodI.Word.ext
    have he := congrArg CoprodI.Word.toList hempty
    simpa [mappedWord] using he
  have hhead : δ w.head = 1 := by
    apply base_injective hl
    simpa [hempty] using hx
  have h₁ := hδ (hhead.trans δ.map_one.symm)
  rw [← hw, NormalWord.prod, hwempty, h₁]
  simp

end EmbeddedSurfaces.Amalgam
