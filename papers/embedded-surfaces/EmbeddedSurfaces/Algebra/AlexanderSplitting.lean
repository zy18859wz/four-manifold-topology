import EmbeddedSurfaces.Algebra.AlexanderMap
import EmbeddedSurfaces.Algebra.AlexanderDiagram
import EmbeddedSurfaces.Algebra.CharacterKernel
import Mathlib.LinearAlgebra.Prod

/-! A group-theoretic proof of the Alexander splitting in §15.1. -/

noncomputable section
namespace EmbeddedSurfaces.Alexander.Diagram

variable {G K H : Type*} [Group G] [Group K] [Group H]
  {a : Marking G} {b : Marking K} {c : Marking H} (D : Diagram a b c)

theorem i_character (x : G) : c.character (D.i x) = a.character x := by
  rw [← D.p_character, D.pi_id]

theorem j_character (x : K) : c.character (D.j x) = b.character x := by
  rw [← D.q_character, D.qj_id]

private abbrev inclLeft := linearMap a c D.i D.i_character D.i_meridian
private abbrev inclRight := linearMap b c D.j D.j_character D.j_meridian

/-- Add the images of classes from the two factors. -/
def assemble : Carrier a × Carrier b →ₗ[LaurentPolynomial ℤ] Carrier c :=
  D.inclLeft.coprod D.inclRight

private theorem vertex_le (f : G →* H) (hc : ∀ x, c.character (f x) = a.character x)
    {U : Subgroup c.character.ker}
    (hU : ∀ x : a.character.ker, kernelMap a c f hc x ∈ U) :
    f.range ⊓ c.character.ker ≤ U.map c.character.ker.subtype := by
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  have k : x ∈ a.character.ker := (hc x).symm.trans hx
  exact ⟨_, hU ⟨x, k⟩, rfl⟩

theorem assemble_surjective : Function.Surjective D.assemble := by
  let V := LinearMap.range D.assemble
  let U : Subgroup c.character.ker :=
    { carrier := {x | ofKernel c x ∈ V}
      one_mem' := by simpa using V.zero_mem
      mul_mem' := fun hx hy => by simpa using V.add_mem hx hy
      inv_mem' := fun {x} hx => by
        have hi : ofKernel c x⁻¹ = -(ofKernel c x) := by
          exact congrArg Additive.ofMul (map_inv Group.Abelianization.of x)
        change ofKernel c x⁻¹ ∈ V
        rw [hi]
        exact V.neg_mem hx }
  have left (x : a.character.ker) : kernelMap a c D.i D.i_character x ∈ U := by
    change ofKernel c _ ∈ V
    exact ⟨(ofKernel a x, 0), by simp [assemble, LinearMap.coprod_apply, inclLeft]⟩
  have right (x : b.character.ker) : kernelMap b c D.j D.j_character x ∈ U := by
    change ofKernel c _ ∈ V
    exact ⟨(0, ofKernel b x), by simp [assemble, LinearMap.coprod_apply, inclRight]⟩
  have hN : c.character.ker ≤ U.map c.character.ker.subtype := by
    have hgen := kernel_generated c.character c.meridian c.positive D.i.range D.j.range
      ⟨_, D.i_meridian⟩ ⟨_, D.j_meridian⟩ D.generate
    exact hgen.ge.trans (sup_le (vertex_le D.i D.i_character left) (vertex_le D.j D.j_character right))
  intro z
  obtain ⟨x, rfl⟩ := ofKernel_surjective c z
  obtain ⟨y, hy, he⟩ := hN x.property
  have hxy : y = x := Subtype.ext he
  exact hxy ▸ hy

private abbrev projLeft := linearMap c a D.p D.p_character (D.i_meridian ▸ D.pi_id _)
private abbrev projRight := linearMap c b D.q D.q_character (D.j_meridian ▸ D.qj_id _)

private theorem projected (x : Carrier a) (y : Carrier b) :
    (D.projLeft (D.inclLeft x), D.projRight (D.inclRight y)) = (x, y) := by
  obtain ⟨u, rfl⟩ := ofKernel_surjective a x
  obtain ⟨v, rfl⟩ := ofKernel_surjective b y
  simp only [projLeft, projRight, inclLeft, inclRight, linearMap_ofKernel]
  exact Prod.ext (congrArg (ofKernel a) (Subtype.ext (D.pi_id _)))
    (congrArg (ofKernel b) (Subtype.ext (D.qj_id _)))

private theorem cross (x : Carrier a) (y : Carrier b) :
    D.projLeft (D.inclRight y) = 0 ∧ D.projRight (D.inclLeft x) = 0 := by
  obtain ⟨u, rfl⟩ := ofKernel_surjective a x
  obtain ⟨v, rfl⟩ := ofKernel_surjective b y
  simp only [projLeft, projRight, inclLeft, inclRight, linearMap_ofKernel]
  constructor
  · rw [← ofKernel_one a]
    apply congrArg
    apply Subtype.ext
    change D.p (D.j v.val) = 1
    rw [D.pj_cyclic, v.property]; simp
  · rw [← ofKernel_one b]
    apply congrArg
    apply Subtype.ext
    change D.q (D.i u.val) = 1
    rw [D.qi_cyclic, u.property]; simp

theorem assemble_injective : Function.Injective D.assemble := by
  apply Function.LeftInverse.injective (g := fun z => (D.projLeft z, D.projRight z))
  rintro ⟨x, y⟩
  obtain ⟨hl, hr⟩ := D.cross x y
  simpa [assemble, LinearMap.coprod_apply, hl, hr] using D.projected x y

/-- The retracted common-meridian diagram splits the full Laurent module. -/
def moduleEquiv : Carrier c ≃ₗ[LaurentPolynomial ℤ] (Carrier a × Carrier b) :=
  (LinearEquiv.ofBijective D.assemble ⟨D.assemble_injective, D.assemble_surjective⟩).symm

end EmbeddedSurfaces.Alexander.Diagram
