module

public import Brunnian.Bing.Arcs

/-!
# Choosing whiskers on simply connected open sets

On a simply connected set, fix paths to one auxiliary point. The class
of each path in that set is then the quotient of the two endpoint
values. The comparison between two such choices is constant on each
path component of the intersection.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open CategoryTheory Set Function

variable {X : Four} {A B : Set X.pts} {x y : X.pts}

def someBasings (X : Four) : Basings X :=
  fun x => (Groupoid.isoEquivHom _ _).symm ⟦PathConnectedSpace.somePath x X.base⟧

def changeBasings (δ : Basings X) (u : X.pts → X.π) : Basings X :=
  fun x => δ x ≪≫ (Groupoid.isoEquivHom _ _).symm (u x).asHom

theorem basedPath_change (δ : Basings X) (u : X.pts → X.π) (p : Path x y) :
    basedPath (changeBasings δ u) p = u y * basedPath δ p * (u x)⁻¹ := by
  apply End.ext
  let a : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
    Path.Homotopic.Quotient.mk p
  change (((u x)⁻¹).asHom ≫ (δ x).inv) ≫ a ≫ (δ y).hom ≫ (u y).asHom =
    ((u x)⁻¹).asHom ≫ ((δ x).inv ≫ a ≫ (δ y).hom) ≫ (u y).asHom
  simp

theorem basedPath_surjective (δ : Basings X) (g : X.π) :
    ∃ p : Path X.base X.base, basedPath δ p = g := by
  let e := (δ X.base).conj
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective (e.symm g).asHom
  have he : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = e.symm g := by
    apply End.ext
    exact hp
  refine ⟨p,?_⟩
  change e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = g
  rw [he,e.apply_symm_apply]

theorem path_source_in {p : Path x y} (h : range p ⊆ A) : x ∈ A :=
  h ⟨0,p.source⟩

theorem path_target_in {p : Path x y} (h : range p ⊆ A) : y ∈ A :=
  h ⟨1,p.target⟩

theorem homotopic_in (ha : IsSimplyConnected A) {p q : Path x y}
    (hp : range p ⊆ A) (hq : range q ⊆ A) : p.Homotopic q := by
  let _ := ha.simplyConnectedSpace
  let a : A := ⟨x,path_source_in hp⟩
  let b : A := ⟨y,path_target_in hp⟩
  let r (p : Path x y) (h : range p ⊆ A) : Path a b :=
    ⟨⟨fun t => ⟨p t,h ⟨t,rfl⟩⟩,p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩
  exact (SimplyConnectedSpace.paths_homotopic (r p hp) (r q hq)).map
    ⟨Subtype.val,continuous_subtype_val⟩

def Potential (δ : Basings X) (A : Set X.pts) (u : X.pts → X.π) : Prop :=
  ∀ {x y : X.pts} (p : Path x y), range p ⊆ A → basedPath δ p = (u y)⁻¹ * u x

theorem potential (δ : Basings X) (ha : IsSimplyConnected A) :
    ∃ u, Potential δ A u := by
  classical
  obtain ⟨z,hz⟩ := ha.nonempty
  have h (x : X.pts) : ∃ p : Path x z, x ∈ A → range p ⊆ A := by
    by_cases hx : x ∈ A
    · obtain ⟨p,hp⟩ := ha.isPathConnected.joinedIn x hx z hz
      exact ⟨p,fun _ => range_subset_iff.mpr hp⟩
    exact ⟨PathConnectedSpace.somePath x z,fun h => False.elim (hx h)⟩
  choose f hf using h
  refine ⟨fun x => basedPath δ (f x),?_⟩
  intro x y p hp
  have s : range (p.trans (f y)) ⊆ A := by
    rw [Path.trans_range]
    exact union_subset hp (hf y (path_target_in hp))
  have he := basedPath_homotopic δ (homotopic_in ha s (hf x (path_source_in hp)))
  rw [basedPath_mul] at he
  exact eq_inv_mul_iff_mul_eq.mpr he

theorem Potential.flat {δ : Basings X} {u : X.pts → X.π}
    (hu : Potential δ A u) {p : Path x y} (hp : range p ⊆ A) :
    basedPath (changeBasings δ u) p = 1 := by
  rw [basedPath_change,hu p hp,mul_inv_cancel_left,mul_inv_cancel]

theorem Potential.transition {δ : Basings X} {u v : X.pts → X.π}
    (hu : Potential δ A u) (hv : Potential δ B v) {C : Set X.pts}
    (hc : IsPathConnected C) (sub : C ⊆ A ∩ B) (hx : x ∈ C) (hy : y ∈ C) :
    v x * (u x)⁻¹ = v y * (u y)⁻¹ := by
  obtain ⟨p,hp⟩ := hc.joinedIn x hx y hy
  have s := (range_subset_iff.mpr hp).trans sub
  have e := (hu p (s.trans inter_subset_left)).symm.trans (hv p (s.trans inter_subset_right))
  rw [eq_inv_mul_iff_mul_eq,← mul_assoc] at e
  rw [← e,mul_assoc,mul_inv_cancel,mul_one]

end Brunnian.Bing
