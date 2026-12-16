module

public import Brunnian.Units.Alexander
public import Brunnian.Topological.Circle
public import Brunnian.Essential.Hall
public import Brunnian.Partner.Models

/-!
# The meridian marking from unmarked Alexander duality

It suffices to have some nonzero integral character of the open
complement group. Van Kampen forces the boundary to generate the abelianized
group. Evaluating on the character then gives injectivity, with no
meridian prescribed in the homological input.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

section

variable {D A B X : Type} [Group D] [Group A] [Group B] [Group X]

/-- For a simply connected union the first factor is generated on
abelianization by the intersection. The other factor is arbitrary. -/
theorem PiPushout.abelianized_surjective {i : D →* A} {j : D →* B}
    {a : A →* X} {b : B →* X} (p : PiPushout i j a b) (hx : Subsingleton X) :
    Surjective (Group.Abelianization.of.comp i) := by
  let H := (Group.Abelianization.of.comp i).range
  let q := QuotientGroup.mk' H
  have h (z : D) :
      (q.comp Group.Abelianization.of) (i z) = (1 : B →* Group.Abelianization A ⧸ H) (j z) :=
    (QuotientGroup.eq_one_iff (N := H) (Group.Abelianization.of (i z))).mpr ⟨z,rfl⟩
  obtain ⟨φ,hφ,_⟩ := p.lift (q.comp Group.Abelianization.of) 1 h
  intro y
  obtain ⟨x,rfl⟩ := Group.Abelianization.surjective_of A y
  change Group.Abelianization.of x ∈ H
  apply (QuotientGroup.eq_one_iff _).mp
  exact (hφ x).symm.trans ((congrArg φ (hx.elim (a x) 1)).trans (map_one φ))

/-- A cyclic source surjecting onto a group with a nonzero integer
character cannot have nontrivial kernel. -/
theorem cyclic_injective_of_character (e : Zed ≃* D) {i : D →* A} (hi : Surjective i)
    (χ : A →* Zed) {a : A} (ha : χ a ≠ 1) : Injective i := by
  have hn : χ (i (e zGen)) ≠ 1 := by
    obtain ⟨x,rfl⟩ := hi a
    obtain ⟨k,rfl⟩ := cyclic_generated e x
    intro h
    rw [map_zpow,map_zpow,h,one_zpow] at ha
    exact ha rfl
  intro x y
  obtain ⟨k,rfl⟩ := cyclic_generated e x
  obtain ⟨n,rfl⟩ := cyclic_generated e y
  intro h
  have eq := congrArg χ h
  rw [map_zpow,map_zpow,map_zpow,map_zpow] at eq
  exact congrArg (fun t : ℤ => e zGen ^ t) (IsMulTorsionFree.zpow_right_injective hn eq)

end

namespace KnotUnits

/-- The elementary round model clauses require no geometric input. -/
theorem standard_round_inputs : RoundInputs := by
  obtain ⟨S,hs,cs⟩ := sphere_body (n := 4) (by decide) (by decide)
  exact ⟨⟨S,hs,cs⟩,standard_shapes.capMan,standard_shapes.capCpt,standard_shapes.capFace,
    standard_shapes.diskCpt,standard_shapes.diskFace,edge_disk 2⟩

/-- A weak consequence of Alexander duality and degree-one Hurewicz.
This concerns the literal open complement of an arbitrary smooth sphere.
No tube, marking, chosen meridian or boundary group occurs here. -/
def AlexanderCharacter : Prop :=
  ∀ {O : Four} {e : V → V}, IsEmb e (sphere 2) (sphere 4) →
    O.pts = sphere 4 \ e '' sphere 2 → ∃ χ : O.π →* Zed, ∃ x, χ x ≠ 1

theorem Tubed.character {M : Four} (K : Tubed M)
    (a : AlexanderCharacter) (c : M.Closed) (h : M.pts = sphere 4) :
    ∃ χ : K.ext.π →* Zed, ∃ x, χ x ≠ 1 := by
  obtain ⟨O,ho,_,⟨i⟩⟩ := K.open_equivalence (edge_cap sphere4_interior) c
  let e := K.tube ∘ Stereo.span
  have im : e '' sphere 2 = K.knot := by unfold e; rw [image_comp,Stereo.span_image]; rfl
  have emb : IsEmb e (sphere 2) (sphere 4) := by
    rw [← h]
    exact K.emb.comp (Partner.emb_target
      (Stereo.span_emb.on_image (sphere_disk_subset 2) Stereo.span_image).toIsEmb belt_subset_cap)
  rw [complement,h,← im] at ho
  obtain ⟨χ,x,hx⟩ := a emb ho
  exact ⟨χ.comp i.toMonoidHom,i.symm x,by simpa using hx⟩

/-- Reduction to unmarked Alexander duality. In addition to this input,
only simple connectivity of S², standard sphere and collar data, and
ordinary excision and van Kampen are required. The circle group is
computed via winding number in the standard models. -/
theorem MeridianDuality.of_character (h₂ : SimplyConnectedSpace ↥(sphere 2))
    (h₄ : SimplyConnectedSpace ↥(sphere 4)) (v : ExcisionInputs) (a : AlexanderCharacter) : MeridianDuality := by
  constructor
  · intro R hr
    obtain ⟨B,hB⟩ := model_seam
    obtain ⟨f,hf⟩ := hr.symm
    rw [← hB] at hf
    obtain ⟨D,hD⟩ := Partner.model_image hf
    exact ⟨D,hD,seam_group h₂ D (hD ▸ hr)⟩
  · intro M K h D hD i hi
    obtain ⟨S,hs,cs,sc⟩ := standard_sphere h₄
    have c : M.Closed := by
      unfold Body.Closed Body.Compact
      rw [h,← hs]
      exact cs
    let k := Emb.incl K.ext M K.exterior_subset
    have hk : MapsTo k.f K.ext.pts (int4 M.pts) := by
      rw [show int4 M.pts = M.pts from Body.int_eq_of_closed c]
      exact k.emb.maps
    obtain ⟨B,hB,_⟩ := v.cut k K.compact hk (hD ▸ D.isConnected)
    obtain ⟨_,_,_,_,p⟩ := v.vanKampen k K.compact hk hB i hD hi
    obtain ⟨j,_,bj⟩ := Emb.of_diffeomorphic M S (by rw [h,hs])
    have sm : Subsingleton M.π := ⟨fun x y => bj.1 (sc.elim (j.π x) (j.π y))⟩
    have surj := p.abelianized_surjective sm
    obtain ⟨e⟩ := seam_group h₂ D (by rw [hD]; exact K.boundary_model)
    obtain ⟨χ,x,hx⟩ := K.character a c h
    exact ⟨cyclic_injective_of_character e surj (Group.Abelianization.lift χ)
      (a := Group.Abelianization.of x) hx,surj⟩

end KnotUnits
end Brunnian
