module

public import Brunnian.Branched.Movement

/-!
# The lifting criterion with specified whiskers

The base point and whisker of the map to be lifted are independent of
those of the covering. We lift the connecting path first, and keep this
lift as the whisker of the lifted map. Thus the equation of induced
homomorphisms is exact.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open CategoryTheory Function Set FundamentalGroupoid

variable {A E Y : Type} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace Y]
    (p : C(E,Y)) (hp : IsCoveringMap p) [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    (a : C(A,Y)) (z : A) (u : E)
include hp

omit hp [PathConnectedSpace A] [LocallyPathConnectedSpace A] in
theorem compose_map (f : C(A,E)) (g : C(E,Y)) (w : FundamentalGroup A z) :
    FundamentalGroup.map g (f z) (FundamentalGroup.map f z w) =
      FundamentalGroup.map (g.comp f) z w :=
  End.ext (Path.Homotopic.Quotient.map_comp (p := w.asHom) (f := f) (g := g)).symm

theorem guided_lift (β : mk (p u) ≅ mk (a z))
    (hs : ∀ w, β.symm.conj (FundamentalGroup.map a z w) ∈ (FundamentalGroup.map p u).range) :
    ∃ (l : C(A,E)) (b : mk (l z) ≅ mk u), p.comp l = a ∧
      (∀ w, FundamentalGroup.map p u (b.conj (FundamentalGroup.map l z w)) =
        β.symm.conj (FundamentalGroup.map a z w)) ∧
      l z = (hp.monodromy β.hom ⟨u,rfl⟩).val := by
  let t := hp.monodromy β.hom (⟨u,rfl⟩ : p ⁻¹' {p u})
  have ht : p t.val = a z := t.property
  have hle : (FundamentalGroup.map a z).range ≤ (FundamentalGroup.mapOfEq p ht).range := by
    rintro _ ⟨w,rfl⟩
    apply (image_at p hp t _).mpr
    have hm := (pointed_image p hp u _).mp (hs w)
    have he := travel_conj p hp β (β.symm.conj (FundamentalGroup.map a z w)) ⟨u,rfl⟩
    rw [Iso.self_symm_conj,hm] at he
    exact he
  obtain ⟨l,⟨hl,hpl⟩,_⟩ := hp.existsUnique_continuousMap_lifts_of_range_le ht hle
  have he : p.comp l = a := ContinuousMap.ext (congrFun hpl)
  unfold t at hl
  subst a
  have hγ : hp.monodromy β.hom ⟨u,rfl⟩ = ⟨l z,rfl⟩ := Subtype.ext hl.symm
  obtain ⟨w,hw⟩ := (projected_paths p hp β.hom _ _).mp hγ
  let c : mk u ≅ mk (l z) := (Groupoid.isoEquivHom _ _).symm w
  have hc : (FundamentalGroupoid.map p).mapIso c = β :=
    Iso.ext (hw.trans (Path.Homotopic.Quotient.cast_rfl_rfl _))
  have hc' : (FundamentalGroupoid.map p).mapIso c.symm = β.symm := by
    rw [← hc]
    rfl
  refine ⟨l,c.symm,rfl,fun x => ?_,hl⟩
  apply End.ext
  change (FundamentalGroupoid.map p).map (c.symm.conj (FundamentalGroup.map l z x)).asHom = _
  rw [Functor.map_conj,hc']
  exact congrArg End.asHom (congrArg β.symm.conj (compose_map z l p x))

theorem based_lift {y : Y} (e : mk (p u) ≅ mk y) (c : mk (a z) ≅ mk y)
    {ψ : FundamentalGroup E u →* FundamentalGroup Y y}
    {φ : FundamentalGroup A z →* FundamentalGroup Y y}
    (hψ : ∀ w, e.conj (FundamentalGroup.map p u w) = ψ w)
    (hφ : ∀ w, c.conj (FundamentalGroup.map a z w) = φ w)
    (hr : φ.range ≤ ψ.range) :
    ∃ (l : C(A,E)) (b : mk (l z) ≅ mk u), p.comp l = a ∧
      (∀ w, ψ (b.conj (FundamentalGroup.map l z w)) = φ w) ∧
      l z = (hp.monodromy (e ≪≫ c.symm).hom ⟨u,rfl⟩).val := by
  let β := e ≪≫ c.symm
  have he (w) : e.conj (β.symm.conj (FundamentalGroup.map a z w)) = φ w := by
    change e.conj ((c ≪≫ e.symm).conj (FundamentalGroup.map a z w)) = _
    rw [Iso.trans_conj,Iso.self_symm_conj,hφ]
  have hs (w) : β.symm.conj (FundamentalGroup.map a z w) ∈ (FundamentalGroup.map p u).range := by
    obtain ⟨t,ht⟩ := hr (show φ w ∈ φ.range from ⟨w,rfl⟩)
    exact ⟨t,e.conj.injective ((hψ t).trans (ht.trans (he w).symm))⟩
  obtain ⟨l,b,hl,hb,ht⟩ := guided_lift p hp a z u β hs
  exact ⟨l,b,hl,fun w => (hψ _).symm.trans ((congrArg e.conj (hb w)).trans (he w)),ht⟩

end Brunnian.Branched

namespace Brunnian
open CategoryTheory Function Set Branched

variable {n : ℕ} {X Y : Four} {A : Body n} {f : V → V} {φ : A.π →* Y.π}

/-- Lift a based map along an arbitrary connected smooth cover. -/
theorem Cover.lift_induced (p : Cover X Y) (hf : Induces A Y f φ) (hr : φ.range ≤ p.π.range) :
    ∃ (l : V → V) (θ : A.π →* X.π), Induces A X l θ ∧ EqOn (p.f ∘ l) f A.pts ∧
      p.π.comp θ = φ := by
  let := A.locallyPathConnected
  obtain ⟨P,hP,e,he⟩ := p.induced
  have hp : IsCoveringMap P := by
    rw [show (P : X.pts → Y.pts) = p.maps.restrict p.f X.pts Y.pts from
      funext fun x => Subtype.ext (hP x)]
    exact p.cover
  obtain ⟨a,ha,c,hc⟩ := hf
  obtain ⟨L,b,hL,hb,_⟩ := based_lift P hp a A.base X.base e c he hc hr
  refine ⟨ambient L,b.conj.toMonoidHom.comp (FundamentalGroup.map L A.base),
    ⟨L,fun x => (ambient_apply L x).symm,b,fun _ => rfl⟩,?_,MonoidHom.ext hb⟩
  intro x hx
  let t : A.pts := ⟨x,hx⟩
  change p.f (ambient L t.val) = f t.val
  rw [ambient_apply,← hP]
  exact (congrArg (fun F : C(A.pts,Y.pts) => (F t).val) hL).trans (ha t)

end Brunnian
