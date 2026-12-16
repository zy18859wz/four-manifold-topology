module

public import Brunnian.Partner.OpenHandle

/-!
# The standard product circle

We retain its group element, both closed hemispheres in the S³ factor and
the agreement of their boundary parametrizations. The same map on the
whole open handle embeds the cylinder as the complement of a product circle.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Packing

namespace ProductSphere

variable {z w : V}

theorem on_core (hz : z ∈ sphere 1) :
    tube 1 z = pair 2 z (SphericalCharts.lift 3 1 0) := by
  have hl : left 2 z = z := Partner.selectPlane_eq hz.1
  have hr : right 2 z = 0 := by
    funext i
    unfold right
    split
    · exact hz.1 _ (by simp)
    · rfl
  rw [tube,change,hl,hr,id_eq]

theorem core (hz : z ∈ sphere 1) :
    ∃ y ∈ product13, tube 1 '' sphere 1 =
      {x ∈ product13 | ∀ j : Fin 10, 2 ≤ j.val → x j = y j} := by
  have h := Basis.into_region (closed_emb (a := 1) (by norm_num))
  refine ⟨tube 1 z,h.maps (Basis.core_subset hz),?_⟩
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨h.maps (Basis.core_subset hw),fun j hj => ?_⟩
    rw [on_core hw,on_core hz]
    simp [pair,not_lt.mpr hj]
  · rintro ⟨hx,e⟩
    have hl := (prod13.ge hx).1
    refine ⟨left 2 x,hl,?_⟩
    rw [on_core hl]
    funext j
    by_cases hj : j.val < 2
    · simp [pair,hj,left,Partner.selectPlane]
    · rw [e j (le_of_not_gt hj),on_core hz]
      simp [pair,hj]

theorem project_circle (h₃ : SimplyConnectedSpace ↥(sphere 3))
    {P : Four} (hP : P.pts = product13) {C : Body 1} (hC : C.pts = sphere 1) :
    ∃ p : P.π ≃* C.π, Induces P C (left 2) p.toMonoidHom :=
  projection (m := 2) (n := 4) (Y := sphere 3)
    (by decide) (fun _ h => (hC.le h).1) (fun _ h => h.1)
    (by rw [hP,hC,prod13]) h₃

end ProductSphere
open ProductSphere

theorem standard_product_model (h₃ : SimplyConnectedSpace ↥(sphere 3)) :
    Nonempty Basis.ProductModel := by
  obtain ⟨P,hP,hc⟩ := product_body
  obtain ⟨C,hC,⟨z⟩⟩ := standard_circle_group
  obtain ⟨p,hp⟩ := project_circle h₃ hP hC
  have ht := closed_emb (a := 1) (by norm_num)
  let i := Emb.ofMap C P (f := tube 1) (by
    rw [hC,hP]
    exact ht.restrict Basis.core_subset (fun _ h => inside_subset (ht.maps (Basis.core_subset h))))
  have e : EqOn (left 2 ∘ i.f) id C.pts := fun x hx =>
    (left_tube 1 x).trans (Partner.selectPlane_eq (hC.le hx).1)
  have b := ((hp.comp i.induced).congr e).bijective_of_diff (IsDiff.id _)
  have bi : Bijective i.π := (Bijective.of_comp_iff' p.bijective i.π).mp b
  exact ⟨⟨P,hP,hc,_,ht,core (hC.le C.base.property),z.trans (i.equiv bi),
    ⟨C,i,z,hC,rfl,rfl⟩,_,exterior,equator⟩⟩

theorem standard_product (h₃ : SimplyConnectedSpace ↥(sphere 3)) :
    ∃ (C J : Four) (j : Emb C J), C.pts = cylinder ∧ J.pts = product13 ∧
      J.Closed ∧ Bijective j.π := by
  obtain ⟨J,hJ,hc⟩ := product_body
  obtain ⟨C,hC⟩ := cylinder_body
  obtain ⟨D,hD⟩ := standard_circle
  obtain ⟨p,hp⟩ := project_circle h₃ hJ hD
  let i := Emb.ofMap C J (f := tube 1) (by rw [hC,hJ]; exact wide (by norm_num))
  have e : EqOn (left 2 ∘ i.f) (left 2) C.pts := fun x _ => left_tube 1 x
  let _ := plane_contractible 3
  have b := proj_iso (m := 2) (n := 3) (C := D) (D := C) (Y := plane 3)
    (by decide) (fun _ h => (hD.le h).1) Subset.rfl (by rw [hD,hC,prodCylinder])
    inferInstance ((hp.comp i.induced).congr e)
  exact ⟨C,J,i,hC,hJ,hc,(Bijective.of_comp_iff' p.bijective i.π).mp b⟩

end Brunnian
