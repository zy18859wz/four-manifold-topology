module

public import Brunnian.Satellite.Outside
public import Brunnian.Cyclic.Obstruction
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# The satellite group and its converse

The proof uses the group pushout and the outside calculation. Neither
direction uses topological unknotting or rigidity. The generator lives on
the actual inclusion of the prescribed exterior, not on an unspecified
embedding of a diffeomorphic copy.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits Subgroup

/-- The inclusion itself, with the sign of the generator and its basing. -/
def IncludedGenerator (A X : Four) (x : X.π) : Prop :=
  ∃ (a : Emb A X) (e : Zed ≃* A.π), a.f = id ∧ a.π (e zGen) = x

namespace IncludedGenerator
variable {A X Y : Four} {x : X.π}

theorem carries (h : IncludedGenerator A X x) (sub : A.pts ⊆ int4 X.pts) :
    Carries A X x := by
  obtain ⟨a,e,ha,he⟩ := h
  exact ⟨a,e,by rw [ha]; exact sub,he⟩

theorem range (h : IncludedGenerator A X x) :
    ∃ a : Emb A X, a.f = id ∧ a.π.range = zpowers x := by
  obtain ⟨a,e,ha,rfl⟩ := h
  refine ⟨a,ha,le_antisymm (cyclic_range_le e a.π _ (mem_zpowers _)) ?_⟩
  intro y hy
  obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hy
  exact ⟨e zGen ^ k,map_zpow _ _ _⟩

theorem map (h : IncludedGenerator A X x) (j : Emb X Y) (hj : j.f = id) :
    IncludedGenerator A Y (j.π x) := by
  obtain ⟨a,e,ha,rfl⟩ := h
  exact ⟨j.comp a,e,show j.f ∘ a.f = _ by rw [hj,ha,id_comp],rfl⟩

theorem restrict (h : IncludedGenerator A X x) (j : Emb Y X) (hj : j.f = id)
    (bj : Bijective j.π) (sub : A.pts ⊆ Y.pts) :
    IncludedGenerator A Y ((j.equiv bj).symm x) := by
  obtain ⟨a,e,ha,rfl⟩ := h
  let b := Emb.incl A Y sub
  have he : EqOn (j.comp b).f a.f A.pts := by
    change EqOn (j.f ∘ id) a.f _
    rw [hj,ha]
    exact fun _ _ => rfl
  obtain ⟨u,hu⟩ := ((j.comp b).induced.congr he).conjugate a.induced
  obtain ⟨z,rfl⟩ := bj.2 u
  refine ⟨⟨b.f,_,b.emb,b.induced.conj z⟩,e,rfl,?_⟩
  apply (j.equiv bj).injective
  rw [MulEquiv.apply_symm_apply]
  change j.π (z * b.π (e zGen) * z⁻¹) = _
  rw [map_mul,map_mul,map_inv,hu]
  rfl

end IncludedGenerator

namespace Satellite

variable {ι : Type} {M : Four} {K : Tubed M} {w : FreeGroup ι}
    {U D : LinkData ι} (S : Satellite K w U D)

include S

/-- The inclusion formula in the common basis, for every marked outside.
The identification is fixed on all words by the two actual outside embeddings. -/
theorem companion_group_common (P : AxisInputs) (cut : ExcisionInputs)
    (h : Nonempty (K.ext.π ≃* Zed)) (O : Outside S) :
    ∃ (k : Emb O.B D.X) (c : FreeGroup ι ≃* D.X.π),
      k.f = id ∧ Bijective k.π ∧
      (∀ x, c x = k.π ((O.i.equiv O.iso).symm (S.b x))) ∧
      MeridianBasis D.X D.u c ∧ IncludedGenerator K.ext D.X (c w) := by
  obtain ⟨R,j,hR,_,hj,bj⟩ := K.boundary_of_cyclic cut S.round h.some
  let a := Emb.incl K.ext D.X ((S.companion_inside P).trans inside_subset)
  have hO : O.B.pts = D.X.pts \ a.f '' int4 K.ext.pts := by
    change O.B.pts = D.X.pts \ id '' _
    rw [image_id,O.pts]
  obtain ⟨l,k,hl,hk,bk,comm⟩ := exterior_generator cut a K.compact
    (S.companion_inside P) hO j hR hj bj
  obtain ⟨z,g,hg⟩ := O.read_axis P hR l hl
  let t := (O.i.equiv O.iso).symm
  let c := S.b.trans (t.trans (k.equiv bk))
  have common (x) : c x = k.π ((O.i.equiv O.iso).symm (S.b x)) := rfl
  have mc : MeridianBasis D.X D.u c := by
    intro r
    exact ((O.meridians P r).map k).congr (by rw [hk]; exact fun _ _ => rfl)
  have he : l.π (z zGen) = t g * t (S.b w) * (t g)⁻¹ := by
    have h₁ : t (O.i.π (l.π (z zGen))) = l.π (z zGen) :=
      (O.i.equiv O.iso).symm_apply_apply _
    rw [hg,map_mul,map_mul,map_inv] at h₁
    exact h₁.symm
  let e := z.trans (j.equiv bj)
  let v := k.π (t g)
  have eq : a.π (e zGen) = v * c w * v⁻¹ := by
    change a.π (j.π (z zGen)) = _
    rw [comm,he,map_mul,map_mul,map_inv]
    rfl
  refine ⟨k,c,hk,bk,common,mc,⟨a.f,_,a.emb,a.induced.conj v⁻¹⟩,e,rfl,?_⟩
  change v⁻¹ * a.π (e zGen) * (v⁻¹)⁻¹ = _
  rw [eq]
  simp [mul_assoc]

/-- The formula for a choice of common outside. -/
theorem companion_group (P : AxisInputs) (op : SurgeryInputs) (cut : ExcisionInputs)
    (h : Nonempty (K.ext.π ≃* Zed)) :
    ∃ c : FreeGroup ι ≃* D.X.π, MeridianBasis D.X D.u c ∧ IncludedGenerator K.ext D.X (c w) := by
  obtain ⟨O⟩ := S.outside P op
  obtain ⟨_,c,_,_,_,mc,inc⟩ := S.companion_group_common P cut h O
  exact ⟨c,mc,inc⟩

/-- Proposition 3.2, reverse direction. No cyclic group hypothesis is used. -/
theorem cyclic_of_free (P : AxisInputs) (op : SurgeryInputs) (cut : ExcisionInputs)
    (ad : MeridianDuality) (hw : w ≠ 1) (h : IsFreeGroup D.X.π) :
    Nonempty (K.ext.π ≃* Zed) := by
  obtain ⟨O⟩ := S.outside P op
  obtain ⟨R,i,_,hR,hi,_⟩ := K.boundary_data ad S.round
  let a := Emb.incl K.ext D.X ((S.companion_inside P).trans inside_subset)
  let l := Emb.incl R O.B (hR.le.trans (O.seam_sub P))
  have ha : a.f '' K.ext.pts ⊆ int4 D.X.pts := by
    change id '' _ ⊆ _
    rw [image_id]
    exact S.companion_inside P
  have hB : O.B.pts = D.X.pts \ a.f '' int4 K.ext.pts := by
    change O.B.pts = D.X.pts \ id '' _
    rw [image_id,O.pts]
  have ia := cut.injective a ha K.compact hR hB i l hi rfl
    (K.boundary_injective ad S.round hR i hi) (O.seam_injective P hw hR l rfl)
  let _ := h
  obtain ⟨e⟩ := K.cyclic_of_injective_into_free ad S.round a.π ia
  exact ⟨e.symm⟩

theorem free_iff (P : AxisInputs) (op : SurgeryInputs) (cut : ExcisionInputs)
    (ad : MeridianDuality) (hw : w ≠ 1) :
    IsFreeGroup D.X.π ↔ Nonempty (K.ext.π ≃* Zed) := by
  refine ⟨S.cyclic_of_free P op cut ad hw,fun h => ?_⟩
  obtain ⟨c,_⟩ := S.companion_group P op cut h
  exact IsFreeGroup.ofMulEquiv c

end Satellite
end Brunnian
