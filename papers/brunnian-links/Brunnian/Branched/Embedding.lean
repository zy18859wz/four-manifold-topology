module

public import Brunnian.Branched.Square

/-!
# The based lift of a pullback diagram

The condition is equality of the two subgroups after applying the
actual basings. This produces an injective map of the underlying
manifolds, over the given embedding. No normality is required.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open CategoryTheory Function Set FundamentalGroupoid

variable {A B E Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace Y]
    {u : E} {x y : Y}

theorem shifted_image (p : C(E,Y)) (hp : IsCoveringMap p)
    (e : mk (p u) ≅ mk y) (c : mk x ≅ mk y)
    {ψ : FundamentalGroup E u →* FundamentalGroup Y y}
    (hψ : ∀ w, e.conj (FundamentalGroup.map p u w) = ψ w)
    (g : FundamentalGroup Y x) (t : p ⁻¹' {x})
    (h : t = hp.monodromy (e ≪≫ c.symm).hom ⟨u,rfl⟩) :
    c.conj g ∈ ψ.range ↔ hp.monodromy g.asHom t = t := by
  have ht : hp.monodromy c.hom t = hp.monodromy e.hom ⟨u,rfl⟩ := by
    rw [h,← travel_comp,Iso.trans_hom,Iso.symm_hom,Category.assoc,c.inv_hom_id,Category.comp_id]
  rw [marked_image p hp e hψ,← ht,travel_conj,(hp.monodromy_bijective _).1.eq_iff]

theorem lift_diagram [PathConnectedSpace B] [LocallyPathConnectedSpace B]
    (f : C(B,A)) (hf : IsCoveringMap f) (z : B) {v : A} (b : mk (f z) ≅ mk v)
    (j : C(A,Y)) (hi : Injective j) (c : mk (j v) ≅ mk y)
    (p : C(E,Y)) (hp : IsCoveringMap p) (e : mk (p u) ≅ mk y)
    {φ : FundamentalGroup B z →* FundamentalGroup A v}
    {ψ : FundamentalGroup A v →* FundamentalGroup Y y}
    {ρ : FundamentalGroup E u →* FundamentalGroup Y y}
    (hφ : ∀ w, b.conj (FundamentalGroup.map f z w) = φ w)
    (hψ : ∀ w, c.conj (FundamentalGroup.map j v w) = ψ w)
    (hρ : ∀ w, e.conj (FundamentalGroup.map p u w) = ρ w)
    (hr : φ.range = ρ.range.comap ψ) :
    ∃ (l : C(B,E)) (s : mk (l z) ≅ mk u), p.comp l = j.comp f ∧
      (∀ w, ρ (s.conj (FundamentalGroup.map l z w)) = ψ (φ w)) ∧ Injective l := by
  let r : mk (j (f z)) ≅ mk y := (FundamentalGroupoid.map j).mapIso b ≪≫ c
  have hc (g) : r.conj (FundamentalGroup.map j (f z) g) = ψ (b.conj g) := by
    refine (Iso.trans_conj ((FundamentalGroupoid.map j).mapIso b) c _).trans ?_
    rw [← hψ]
    apply congrArg c.conj
    exact End.ext ((FundamentalGroupoid.map j).map_conj b g).symm
  have h (w) : r.conj (FundamentalGroup.map (j.comp f) z w) = (ψ.comp φ) w := by
    rw [← compose_map,hc,hφ]
    rfl
  have hs : (ψ.comp φ).range ≤ ρ.range := by
    rintro _ ⟨w,rfl⟩
    have hw : φ w ∈ φ.range := ⟨w,rfl⟩
    rw [hr] at hw
    exact hw
  obtain ⟨l,s,hl,hs,ht⟩ := based_lift p hp (j.comp f) z u e r hρ h hs
  refine ⟨l,s,hl,hs,square_injective f hf p hp j hi l hl z (fun g hg => ?_)⟩
  have hm := (shifted_image p hp e r hρ (FundamentalGroup.map j (f z) g)
    ⟨l z,DFunLike.congr_fun hl z⟩ (Subtype.ext ht)).mpr hg
  rw [hc] at hm
  have hg' : b.conj g ∈ φ.range := hr.symm ▸
    show b.conj g ∈ ρ.range.comap ψ from hm
  obtain ⟨w,hw⟩ := hg'
  exact ⟨w,b.conj.injective ((hφ w).trans hw)⟩

end Brunnian.Branched

namespace Brunnian
open CategoryTheory Function Set Branched

/-- Injective based lift of a connected cover of an embedded body
realizing the exact pulled-back subgroup. -/
theorem Cover.lift_pullback {n d : ℕ} {A B : Body n} {M T : Four}
    (p : Cover T M) (a : Emb A M) {f : V → V} {φ : B.π →* A.π}
    (hf : SmoothCoverOn d f B.pts A.pts) (hφ : Induces B A f φ)
    (hr : φ.range = p.π.range.comap a.π) :
    ∃ (l : V → V) (θ : B.π →* T.π), Induces B T l θ ∧
      EqOn (p.f ∘ l) (a.f ∘ f) B.pts ∧ p.π.comp θ = a.π.comp φ ∧ InjOn l B.pts := by
  let := B.locallyPathConnected
  obtain ⟨P,hP,e,he⟩ := p.induced
  have hp : IsCoveringMap P := by
    rw [show (P : T.pts → M.pts) = p.maps.restrict p.f T.pts M.pts from
      funext fun x => Subtype.ext (hP x)]
    exact p.cover
  obtain ⟨F,hF,b,hb⟩ := hφ
  have hfc : IsCoveringMap F := by
    rw [show (F : B.pts → A.pts) = hf.maps.restrict f B.pts A.pts from
      funext fun x => Subtype.ext (hF x)]
    exact hf.cover
  obtain ⟨J,hJ,c,hc⟩ := a.induced
  have hj : Injective J := by
    intro x y h
    exact Subtype.ext (a.emb.inj x.property y.property
      ((hJ x).symm.trans ((congrArg Subtype.val h).trans (hJ y))))
  obtain ⟨L,s,hL,hs,hi⟩ := lift_diagram F hfc B.base b J hj c P hp e hb hc he hr
  refine ⟨ambient L,s.conj.toMonoidHom.comp (FundamentalGroup.map L B.base),
    ⟨L,fun x => (ambient_apply L x).symm,s,fun _ => rfl⟩,?_,MonoidHom.ext hs,?_⟩
  · intro z hz
    let t : B.pts := ⟨z,hz⟩
    change p.f (ambient L t.val) = a.f (f t.val)
    rw [ambient_apply,← hP,← hF,← hJ]
    exact congrArg (fun G : C(B.pts,M.pts) => (G t).val) hL
  · intro x hx y hy h
    rw [ambient_apply L ⟨x,hx⟩,ambient_apply L ⟨y,hy⟩] at h
    exact congrArg Subtype.val (hi (Subtype.ext h))

end Brunnian
