module

public import Brunnian.Euclidean.Conclusions
public import Brunnian.Euclidean.Companion
public import Brunnian.Paper.Axis

/-!
# Prescribing the companion, unlink and meridians on round spheres

The new sphere tubes can always be chosen after the link and the
basepoint. The comparison path between basepoints is immaterial to the
criterion but is included explicitly in the construction.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Appendix StandardSphere Library KnotUnits Manifold CategoryTheory
open scoped Manifold ContDiff

variable {m : ℕ} {A L : Link 2 m} {U D : LinkData (Fin m)}
    {M : Four} {K : Tubed M} {e : S 2 → S 4} {w : FreeGroup (Fin m)}

namespace Euclidean

def Coordinates (K : Tubed M) (e : S 2 → S 4) : Prop :=
  M.pts = sphere 4 ∧ ∀ x, K.tube (Stereo.span (point x)) = point (e x)

theorem Coordinates.image (c : Coordinates K e) : K.knot = point '' range e := by
  have h := express_apply (by decide : 2 < 10) e
  rw [← StandardSphere.range_eq (by decide) h]
  apply knot_of_coordinates
  intro z hz
  obtain ⟨x,rfl⟩ := (round (by decide : 2 < 10)).onto hz
  exact (c.2 x).trans (h x).symm

theorem Coordinates.hypothesis (c : Coordinates K e) (t : Surfaces)
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e) :
    Hypothesis11 K ↔ Companion he := by
  have h := express_apply (by decide : 2 < 10) e
  rw [hypothesis_iff_open t.tubes c.1,c.image,companion_iff he h,
    StandardSphere.range_eq (by decide) h]

theorem choose_coordinates (t : Surfaces) (r : SmoothReplacement)
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e) :
    ∃ (M : Four) (K : Tubed M), Coordinates K e := by
  have h := express_apply (by decide : 2 < 10) e
  obtain ⟨X,hx,_⟩ := standard_round_inputs.sphereModel
  obtain ⟨K,a⟩ := tube_of_embedding (t.links r) standard_round_inputs hx
    ((emb_iff (by decide) (by decide) h).mp he)
  exact ⟨X,K,hx,fun x => (a (point_mem (by decide) x)).trans (h x)⟩

/-- This definition records a positive presentation and the specific
input marking. The output tubes are independent of the identification. -/
def PositiveImage (K : Tubed M) (A : Link 2 m) (x : A.Complement)
    (φ : FreeGroup (Fin m) ≃* FundamentalGroup A.Complement x)
    (w : FreeGroup (Fin m)) (L : Link 2 m) : Prop :=
  ∃ (U D : LinkData (Fin m)) (u : A.coordinates = U.L)
    (a : FundamentalGroupoid.mk ((A.modelOf U u).homeo x) ≅ U.O.obj)
    (S : Presented K w U D), L.coordinates = D.L ∧
      S.b = φ.trans (Link.comparison u x a) ∧
      PreservesSphereOrientation S.f (sphere 4 \ S.t '' int4 handle)

end Euclidean

namespace Appendix.Link

theorem realize_coordinates (A : Link 2 m) (t : Surfaces) (r : SmoothReplacement) :
    ∃ U : LinkData (Fin m), A.coordinates = U.L := by
  obtain ⟨U,h⟩ := link_of_system (t.links r) A.system
  exact ⟨U,h.symm⟩

theorem IsUnlink.smooth_basis (h : A.IsUnlink) (P : RecognitionInputs) :
    ∀ b : A.Complement, ∃ φ, A.SmoothBasis b φ := by
  obtain ⟨U,u⟩ := link_of_system P.link A.system
  have f := (U.standard P (by rw [u]; exact A.isUnlink_iff.mp h)).2
  exact fun x => (basis_iff u.symm x).mpr (U.open_basis P.link P.shapes.capFace f)

end Appendix.Link

namespace Paper
open Euclidean

variable (g : Geometry) (s : Smoothing) (d : Doubles) (l : Lifting)
    (t : Surfaces) (r : Rigidity)
    {x : A.Complement} {φ : FreeGroup (Fin m) ≃* FundamentalGroup A.Complement x}

include g s d l t r

/-- The general statement allows an arbitrary axis tube, identification
and choice of surgery coordinates for the output. -/
theorem theorem_A_mathlib (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e)
    (k : Companion he) (c : Coordinates K e)
    (z : Presented K w U D) (hm : 2 ≤ m) (hw : BrunnianWord w)
    (u : A.coordinates = U.L) (v : L.coordinates = D.L) : L.ExoticSatellite A :=
  (theorem_A g s d l t r z ((c.hypothesis t he).mpr k) (by simpa using hm) hw).satellite
    (g.recognition s d t) v u

theorem construct_A_mathlib (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e)
    (k : Companion he) (c : Coordinates K e) (un : A.IsUnlink)
    (b : A.SmoothBasis x φ) (hm : 2 ≤ m) (hw : BrunnianWord w) :
    ∃ L : Link 2 m, PositiveImage K A x φ w L ∧ L.ExoticSatellite A := by
  obtain ⟨U,u⟩ := A.realize_coordinates t g.replace
  obtain ⟨a⟩ := LocalGenerator.paths ((A.modelOf U u).homeo x) U.O.base
  have ub := (Link.basis_comparison u x a φ).mp b
  have sp : Spanned U.L (sphere 4) := by rw [← u]; exact A.isUnlink_iff.mp un
  obtain ⟨D,S,p,h,H⟩ := construct_A g t s d l r ((c.hypothesis t he).mpr k)
    sp ub (by simpa using hm) hw
  obtain ⟨J,v⟩ := (link_iff D.L).mp H.exotic.link
  exact ⟨J,⟨U,D,u,a,S,v,p,h⟩,H.satellite (g.recognition s d t) v u⟩

theorem exotic_links_exist_mathlib (existsK : Euclidean.CompanionExists)
    (m : ℕ) (hm : 2 ≤ m) : ∃ L A : Link 2 m, L.ExoticSatellite A := by
  obtain ⟨_,_,h⟩ := exotic_links_exist g s d l t r
    ((companion_iff_mathlib t g.replace).mpr existsK) m hm
  obtain ⟨L,A,v,u,_⟩ := h.mathlib
  exact ⟨L,A,h.satellite (g.recognition s d t) v u⟩

end Paper
end Brunnian
