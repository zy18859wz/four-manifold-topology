module

public import Brunnian.Branched.Arbitrary

/-!
# All whiskers of an embedding lifted to a normal cover

The conjugation of the induced map and the coincidence criterion for
initial points are deduced together from the lifted path in the covering
groupoid. Thus a sheet never needs an independent basing convention.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open CategoryTheory Function Set FundamentalGroupoid

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
    {u : E} {y z : Y}

theorem loop_conj (g h : FundamentalGroup Y y) : (loopIso g).conj h = g * h * g⁻¹ := by
  apply End.ext
  simp only [Iso.conj_apply_asHom,End.mul_asHom]
  rfl

theorem whisker_points (p : C(E,Y)) (hp : IsCoveringMap p)
    (e : mk (p u) ≅ mk y) (c : mk z ≅ mk y)
    {ψ : FundamentalGroup E u →* FundamentalGroup Y y}
    (hψ : ∀ w, e.conj (FundamentalGroup.map p u w) = ψ w)
    (g h : FundamentalGroup Y y) :
    hp.monodromy (e ≪≫ (c ≪≫ loopIso g).symm).hom ⟨u,rfl⟩ =
      hp.monodromy (e ≪≫ (c ≪≫ loopIso h).symm).hom ⟨u,rfl⟩ ↔ g*h⁻¹ ∈ ψ.range := by
  simp only [Iso.trans_hom,Iso.symm_hom,Iso.trans_inv,travel_comp]
  rw [(hp.monodromy_bijective c.inv).1.eq_iff,travel_coset,marked_image p hp e hψ]

theorem whiskerLift : WhiskerLift := by
  intro n X Y A p hn a hr
  let := A.locallyPathConnected
  obtain ⟨P,hP,e,he⟩ := p.induced
  have hp : IsCoveringMap P := by
    rw [show (P : X.pts → Y.pts) = p.maps.restrict p.f X.pts Y.pts from
      funext fun x => Subtype.ext (hP x)]
    exact p.cover
  obtain ⟨F,hF,c,hc⟩ := a.induced
  let t (g : Y.π) := hp.monodromy (e ≪≫ (c ≪≫ loopIso g).symm).hom ⟨X.base,rfl⟩
  have h (g : Y.π) : ∃ l : Emb A X, EqOn (p.f ∘ l.f) a.f A.pts ∧
      (∀ x, p.π (l.π x) = g * a.π x * g⁻¹) ∧ l.f A.base = (t g).val.val := by
    let φ := (MulAut.conj g).toMonoidHom.comp a.π
    have hφ (w) : (c ≪≫ loopIso g).conj (FundamentalGroup.map F A.base w) = φ w := by
      refine (Iso.trans_conj c (loopIso g) _).trans ?_
      rw [loop_conj]
      exact congrArg (fun z => g*z*g⁻¹) (hc w)
    have hs : φ.range ≤ p.π.range := by
      rintro _ ⟨w,rfl⟩
      exact hn.conj_mem _ (hr (show a.π w ∈ a.π.range from ⟨w,rfl⟩)) g
    obtain ⟨L,b,hL,hb,ht⟩ := based_lift P hp F A.base X.base e (c ≪≫ loopIso g) he hφ hs
    have hl : Induces A X (ambient L) (b.conj.toMonoidHom.comp (FundamentalGroup.map L A.base)) :=
      ⟨L,fun x => (ambient_apply L x).symm,b,fun _ => rfl⟩
    have hl' : EqOn (p.f ∘ ambient L) a.f A.pts := by
      intro x hx
      let w : A.pts := ⟨x,hx⟩
      change p.f (ambient L w.val) = a.f w.val
      rw [ambient_apply,← hP]
      exact (congrArg (fun D : C(A.pts,Y.pts) => (D w).val) hL).trans (hF w)
    have emb := IsEmb.of_lift p.localDiff a.emb hl.maps hl.continuousOn hl'
    exact ⟨⟨_,_,emb,hl⟩,hl',hb,(ambient_apply L _).trans (congrArg Subtype.val ht)⟩
  choose l hl hb ht using h
  refine ⟨l,fun g => ⟨hl g,hb g⟩,fun g k => ?_⟩
  rw [ht,ht,← Subtype.ext_iff,← Subtype.ext_iff]
  exact whisker_points P hp e c he g k

theorem classification : Classification := ⟨indexTheorem,continuousLift,simpleLift,whiskerLift⟩

end Brunnian.Branched
