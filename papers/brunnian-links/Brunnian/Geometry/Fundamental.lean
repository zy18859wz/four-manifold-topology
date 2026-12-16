module

public import Brunnian.Geometry.Models
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Induced maps with arbitrary basings

An isomorphism in the fundamental groupoid from the image of the source point
to the target point records the whisker. Composition uses the transported
whisker. In particular a change of whisker acts by an inner automorphism.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open CategoryTheory Function Set

abbrev Body.π {n : ℕ} (X : Body n) := FundamentalGroup X.pts X.base
abbrev Body.obj {n : ℕ} (X : Body n) := FundamentalGroupoid.mk X.base

variable {a b c : ℕ} {X : Body a} {Y : Body b} {Z : Body c}
variable {f g : V → V} {φ : X.π →* Y.π} {ψ : Y.π →* Z.π}

def Realizes (X : Body a) (Y : Body b)
    (F : FundamentalGroupoid X.pts ⥤ FundamentalGroupoid Y.pts) (p : X.π →* Y.π) : Prop :=
  ∃ e : F.obj X.obj ≅ Y.obj, ∀ x, e.conj (F.mapEnd X.obj x) = p x

def Induces (X : Body a) (Y : Body b) (f : V → V) (p : X.π →* Y.π) : Prop :=
  ∃ F : C(X.pts, Y.pts), (∀ x : X.pts, (F x).val = f x.val) ∧
    Realizes X Y (FundamentalGroupoid.map F) p

theorem Realizes.comp {F : FundamentalGroupoid X.pts ⥤ FundamentalGroupoid Y.pts}
    {G : FundamentalGroupoid Y.pts ⥤ FundamentalGroupoid Z.pts}
    (hg : Realizes Y Z G ψ) (hf : Realizes X Y F φ) :
    Realizes X Z (F ⋙ G) (ψ.comp φ) := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨G.mapIso e ≪≫ d, fun x => ?_⟩
  rw [Iso.trans_conj, MonoidHom.comp_apply, ← hd, ← he]
  exact congrArg d.conj (congrArg End.of (G.map_conj e (F.mapEnd X.obj x)).symm)

namespace Induces

theorem comp (hg : Induces Y Z g ψ) (hf : Induces X Y f φ) :
    Induces X Z (g ∘ f) (ψ.comp φ) := by
  obtain ⟨F, he, hF⟩ := hf
  obtain ⟨G, hd, hG⟩ := hg
  refine ⟨G.comp F, fun x => (hd (F x)).trans (congrArg g (he x)), ?_⟩
  rw [FundamentalGroupoid.map_comp]
  exact hG.comp hF

theorem congr (hf : Induces X Y f φ) (he : EqOn f g X.pts) : Induces X Y g φ := by
  obtain ⟨F, e, H⟩ := hf
  exact ⟨F, fun x => (e x).trans (he x.property), H⟩

theorem id (X : Body a) : Induces X X _root_.id (MonoidHom.id X.π) := by
  refine ⟨ContinuousMap.id X.pts, fun _ => rfl, ?_⟩
  rw [FundamentalGroupoid.map_id]
  exact ⟨Iso.refl _, fun x => Iso.refl_conj x⟩

theorem exists_of_continuous (X : Body a) (Y : Body b)
    (hc : ContinuousOn f X.pts) (h : MapsTo f X.pts Y.pts) :
    ∃ p, Induces X Y f p := by
  let F : C(X.pts, Y.pts) := ⟨h.restrict f X.pts Y.pts, hc.domRestrict.subtype_mk _⟩
  let P := FundamentalGroupoid.map F
  let e : P.obj X.obj ≅ Y.obj :=
    (Groupoid.isoEquivHom _ _).symm ⟦PathConnectedSpace.somePath (F X.base) Y.base⟧
  exact ⟨e.conj.toMonoidHom.comp (P.mapEnd X.obj), F, fun _ => rfl, e, fun _ => rfl⟩

theorem of_embedding (X : Body a) (Y : Body b)
    (hf : IsEmb f X.pts Y.pts) : ∃ p, Induces X Y f p :=
  exists_of_continuous X Y hf.smooth.continuousOn hf.maps

theorem homeo (X : Body a) (Y : Body b) (F : X.pts ≃ₜ Y.pts)
    (he : ∀ x : X.pts, (F x).val = f x.val) :
    ∃ e : X.π ≃* Y.π, Induces X Y f e.toMonoidHom := by
  let P := FundamentalGroupoidFunctor.equivOfHomotopyEquiv F.toHomotopyEquiv
  let e : P.functor.obj X.obj ≅ Y.obj :=
    (Groupoid.isoEquivHom _ _).symm ⟦PathConnectedSpace.somePath (F X.base) Y.base⟧
  let r : X.π ≃* FundamentalGroup Y.pts (F X.base) :=
    P.fullyFaithfulFunctor.mulEquivEnd X.obj
  let t : FundamentalGroup Y.pts (F X.base) ≃* Y.π := e.conj
  exact ⟨r.trans t, ⟨F, F.continuous⟩, he, e, fun _ => rfl⟩

theorem of_diff (X : Body a) (Y : Body b)
    (hf : IsDiff f X.pts Y.pts) : ∃ e : X.π ≃* Y.π, Induces X Y f e.toMonoidHom :=
  homeo X Y hf.homeo (fun _ => rfl)

/-- Changing only the basing changes all values by one simultaneous conjugation. -/
theorem conjugate (hf : Induces X Y f φ) {ρ : X.π →* Y.π}
    (hk : Induces X Y f ρ) : ∃ u : Y.π, ∀ x, ρ x = u * φ x * u⁻¹ := by
  obtain ⟨F, he, e, h₁⟩ := hf
  obtain ⟨G, hd, hG⟩ := hk
  have hFG : F = G := ContinuousMap.ext fun x => Subtype.ext ((he x).trans (hd x).symm)
  subst G
  obtain ⟨d, h₂⟩ := hG
  let u := e.symm ≪≫ d
  refine ⟨End.of u.hom, fun x => ?_⟩
  rw [← h₁, ← h₂]
  have h : u.conj (e.conj ((FundamentalGroupoid.map F).mapEnd X.obj x)) =
      d.conj ((FundamentalGroupoid.map F).mapEnd X.obj x) := by
    dsimp only [u]
    rw [Iso.trans_conj, Iso.symm_self_conj]
  rw [← h]
  have hi : (End.of u.hom : Y.π)⁻¹ = End.of u.inv := by
    apply inv_eq_of_mul_eq_one_left
    exact congrArg End.of u.hom_inv_id
  rw [hi]
  apply End.ext
  simp only [Iso.conj_apply_asHom, End.mul_asHom, Category.assoc]

theorem bijective_of_diff (h : Induces X Y f φ) (hf : IsDiff f X.pts Y.pts) :
    Bijective φ := by
  obtain ⟨e, he⟩ := of_diff X Y hf
  obtain ⟨u, hu⟩ := he.conjugate h
  have hx : (φ : X.π → Y.π) = (MulAut.conj u) ∘ e := funext hu
  rw [hx]
  exact (MulAut.conj u).bijective.comp e.bijective

end Induces

/-- A smooth embedding with a choice of the induced map, including basing. -/
structure Emb (X : Body a) (Y : Body b) where
  f : V → V
  π : X.π →* Y.π
  emb : IsEmb f X.pts Y.pts
  induced : Induces X Y f π

namespace Emb

def id (X : Body a) : Emb X X := ⟨_root_.id, .id _, .id _, .id _⟩

def comp (j : Emb Y Z) (i : Emb X Y) : Emb X Z :=
  ⟨j.f ∘ i.f, j.π.comp i.π, j.emb.comp i.emb, j.induced.comp i.induced⟩

@[simp] theorem comp_apply (j : Emb Y Z) (i : Emb X Y) (x : X.π) :
    (j.comp i).π x = j.π (i.π x) := rfl

def ofMap (X : Body a) (Y : Body b) (h : IsEmb f X.pts Y.pts) : Emb X Y :=
  ⟨f, _, h, (Induces.of_embedding X Y h).choose_spec⟩

def incl (X : Body a) (Y : Body b) (h : X.pts ⊆ Y.pts) : Emb X Y := ofMap X Y (.incl h)

def Essential (i : Emb X Y) : Prop := ∃ x, i.π x ≠ 1

theorem essential_comp (j : Emb Y Z) (i : Emb X Y)
    (hj : Injective j.π) (hi : i.Essential) : (j.comp i).Essential := by
  obtain ⟨x,hx⟩ := hi
  refine ⟨x, fun h => hx (hj ?_)⟩
  exact h.trans (map_one j.π).symm

theorem bijective (i : Emb X Y) (hf : IsDiff i.f X.pts Y.pts) :
    Bijective i.π := i.induced.bijective_of_diff hf

def equiv (i : Emb X Y) (hi : Bijective i.π) : X.π ≃* Y.π := MulEquiv.ofBijective i.π hi

theorem of_diffeomorphic (X : Body a) (Y : Body b) (h : Diffeomorphic X.pts Y.pts) :
    ∃ i : Emb X Y, IsDiff i.f X.pts Y.pts ∧ Bijective i.π := by
  obtain ⟨_, hf⟩ := h
  let i := ofMap X Y hf.toIsEmb
  exact ⟨i, hf, i.bijective hf⟩

end Emb

/-- The target condition in Definition 4.2. The rank of the target is existential. -/
def FitsJ (M : Four) : Prop :=
  ∃ (s : ℕ) (N : Four), IsJ s N ∧ ∃ i : Emb M N, Injective i.π

theorem FitsJ.pullback {M N : Four} (h : FitsJ N) (i : Emb M N)
    (hi : Injective i.π) : FitsJ M := by
  obtain ⟨s, J, hJ, j, hj⟩ := h
  exact ⟨s, J, hJ, j.comp i, hj.comp hi⟩

theorem FitsJ.congr {M N : Four} (h : FitsJ N) (e : Diffeomorphic M.pts N.pts) :
    FitsJ M := by
  obtain ⟨i, _, hi⟩ := Emb.of_diffeomorphic M N e
  exact h.pullback i hi.1

end Brunnian
