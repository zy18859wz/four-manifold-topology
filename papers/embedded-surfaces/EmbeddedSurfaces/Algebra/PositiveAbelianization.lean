import EmbeddedSurfaces.Algebra.SurgeryDiagrams

/-! The prescribed character computes abelianization on the two surgery
groups when it does so on their marked factors. -/
namespace EmbeddedSurfaces.PositiveAbelianization
open Alexander Group.Abelianization
universe u v
variable {G K H : Type*} [Group G] [Group K] [Group H]

/-- Each group element has the same abelianization as the indicated power
of the positive meridian, with exponent evaluated by the actual character. -/
def Generated (a : Marking G) : Prop :=
  ∀ x, of (powers a (a.character x)) = of x

/-- The actual positive character gives the isomorphism to the integers. -/
def equiv {a : Marking G} (h : Generated a) : Group.Abelianization G ≃* Multiplicative ℤ where
  toFun := lift a.character
  invFun := fun n => of (powers a n)
  left_inv x := by obtain ⟨x,rfl⟩ := surjective_of G x; exact h x
  right_inv := character_powers a
  map_mul' := map_mul _

theorem equiv_of {a : Marking G} (h : Generated a) (x : G) :
    equiv h (of x) = a.character x := rfl

theorem ker_character {a : Marking G} (h : Generated a) : a.character.ker = commutator G := by
  rw [← ker_of]
  ext x
  change equiv h (of x) = 1 ↔ of x = 1
  exact map_eq_one_iff (equiv h) (equiv h).injective

/-- A positive marked abelianization isomorphism necessarily agrees with
the prescribed character on every group element. -/
theorem of_equiv (a : Marking G) (e : Group.Abelianization G ≃* Multiplicative ℤ)
    (hp : e (of a.meridian) = Multiplicative.ofAdd 1) : Generated a := by
  intro x
  have hz : of (powers a (e (of x))) = of x := by
    apply e.injective
    rw [powers_apply,map_zpow,map_zpow,hp]
    exact (MonoidHom.apply_mint _ (MonoidHom.id _) _).symm
  have hχ := congrArg (lift a.character) hz
  simp only [lift_apply_of,character_powers] at hχ
  exact hχ ▸ hz

theorem of_character_injective (a : Marking G) (hi : Function.Injective a.character) : Generated a :=
  fun x => congrArg of (hi (character_powers a (a.character x)))

private theorem image_eq {a : Marking G} {c : Marking H} (f : G →* H)
    (hμ : f a.meridian = c.meridian) (hχ : ∀ x, c.character (f x) = a.character x)
    (ha : Generated a) (x : G) : of (powers c (c.character (f x))) = of (f x) := by
  have h := congrArg (Group.Abelianization.map f) (ha x)
  simpa only [map_of,powers_apply,map_zpow,hμ,hχ] using h

/-- The two marked factor inclusions generate the entire group. Hence
cyclic abelianization with positive generator passes across the diagram. -/
theorem diagram {a : Marking G} {b : Marking K} {c : Marking H} (D : Diagram a b c)
    (ha : Generated a) (hb : Generated b) : Generated c := by
  let S := (of.comp ((powers c).comp c.character)).eqLocus (of : H →* Group.Abelianization H)
  have h : D.i.range ⊔ D.j.range ≤ S := by
    apply sup_le
    · rintro _ ⟨x,rfl⟩
      exact image_eq D.i D.i_meridian (fun x => (D.p_character _).symm.trans
        (congrArg a.character (D.pi_id x))) ha x
    · rintro _ ⟨x,rfl⟩
      exact image_eq D.j D.j_meridian (fun x => (D.q_character _).symm.trans
        (congrArg b.character (D.qj_id x))) hb x
  rw [D.generate] at h
  exact fun x => h (Subgroup.mem_top x)

theorem disk {G K : Type u} [Group G] [Group K] {a : Marking G} {b : Marking K}
    (ha : Generated a) (hb : Generated b) : Generated (Disk.marking a b) :=
  diagram (Disk.diagram a b) ha hb

theorem rim {G K : Type u} [Group G] [Group K] {a : Marking G} {b : Marking K}
    (h : G) (hc : Commute a.meridian h) (hd : h ∈ commutator G)
    (ha : Generated a) (hb : Generated b) : Generated (Rim.marking a b h hc) :=
  diagram (Rim.diagram a b h hc (show h ∈ a.character.ker by rwa [ker_character ha])) ha hb

/-- A homomorphism to the integers with value +1 on the marked generator
is the prescribed integral character when that generator abelianizes the group. -/
theorem unique_character {a : Marking G} (ha : Generated a) (f : G →* Multiplicative ℤ)
    (hf : f a.meridian = Multiplicative.ofAdd 1) : f = a.character := by
  apply MonoidHom.ext
  intro x
  have he := congrArg (lift f) (ha x)
  simp only [lift_apply_of,powers_apply,map_zpow,hf] at he
  exact he.symm.trans (MonoidHom.apply_mint _ (MonoidHom.id _) _).symm

end EmbeddedSurfaces.PositiveAbelianization
