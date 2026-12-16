module

public import Brunnian.Euclidean.Normal
public import Brunnian.Appendix.SmoothMeridian

/-!
# Boundary meridians versus smooth meridians

The comparison holds for every element, at every basepoint, along any
path to the preferred basepoint in the embedded model. The statement
compares classes in π₁, before abelianization.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix.Link
open Set Function CategoryTheory FundamentalGroupoid Euclidean

variable {m : ℕ} {L : Link 2 m} {D : LinkData (Fin m)}

def comparison (e : L.coordinates = D.L) (b : L.Complement)
    (a : FundamentalGroupoid.mk ((L.modelOf D e).homeo b) ≅ D.O.obj) :
    FundamentalGroup L.Complement b ≃* D.O.π :=
  (induced (L.modelOf D e).homeo b).trans a.conj

theorem meridian_comparison (e : L.coordinates = D.L) (b : L.Complement)
    (a : FundamentalGroupoid.mk ((L.modelOf D e).homeo b) ≅ D.O.obj)
    (i : Fin m) (μ : FundamentalGroup L.Complement b) :
    L.SmoothMeridian b i μ ↔ Meridian D.O (D.u i) (comparison e b a μ) := by
  obtain ⟨A,hA,p⟩ := adapted e i
  let h : L.Complement ≃ₜ D.O.pts := (L.modelOf D e).homeo
  have eq : (⟨h,h.continuous⟩ : C(L.Complement,D.O.pts)).comp
      (A.incl.comp (Hollow.core 2)) =
      (D.radialFace i radius radius_pos radius_le).comp faceSection := by
    ext1 z
    apply Subtype.ext
    exact (p _).trans (congrArg (D.u i) (section_eq z))
  rw [smoothMeridian_iff (by decide),meridian_iff_turns (by decide) A hA,A.turns_iff,
    hollow_iff,face_iff D i radius radius_pos radius_le]
  refine (LocalGenerator.postcomp_iff _ h).trans ?_
  rw [eq]
  exact LocalGenerator.whisker_iff _ a

/-- A free basis consisting of genuine smooth meridians, one per component.
The signs and the paths from the basepoint may be chosen independently. -/
def SmoothBasis {n k : ℕ} (J : Link n k) (b : J.Complement)
    (φ : FreeGroup (Fin k) ≃* FundamentalGroup J.Complement b) : Prop :=
  ∀ i, J.SmoothMeridian b i (φ (FreeGroup.of i))

theorem basis_comparison (e : L.coordinates = D.L) (b : L.Complement)
    (a : FundamentalGroupoid.mk ((L.modelOf D e).homeo b) ≅ D.O.obj)
    (φ : FreeGroup (Fin m) ≃* FundamentalGroup L.Complement b) :
    L.SmoothBasis b φ ↔ MeridianBasis D.O D.u (φ.trans (comparison e b a)) :=
  forall_congr' fun i => meridian_comparison e b a i _

theorem basis_iff (e : L.coordinates = D.L) (b : L.Complement) :
    (∃ φ, L.SmoothBasis b φ) ↔ ∃ φ, MeridianBasis D.O D.u φ := by
  obtain ⟨a⟩ := LocalGenerator.paths ((L.modelOf D e).homeo b) D.O.base
  constructor
  · rintro ⟨φ,h⟩
    exact ⟨_,(basis_comparison e b a φ).mp h⟩
  · rintro ⟨φ,h⟩
    let q := comparison e b a
    refine ⟨φ.trans q.symm,(basis_comparison e b a _).mpr ?_⟩
    intro i
    change Meridian D.O (D.u i) (q (q.symm (φ _)))
    rw [q.apply_symm_apply]
    exact h i

theorem smoothBasis_epi {n k : ℕ} {J : Link n k} {b : J.Complement}
    {φ : FreeGroup (Fin k) ≃* FundamentalGroup J.Complement b}
    (hn : 1 ≤ n) (h : J.SmoothBasis b φ) : J.HasMeridionalEpi :=
  ⟨b,φ.symm.toMonoidHom,φ.symm.surjective,
    fun i => ⟨_,(smoothMeridian_iff hn).mp (h i),φ.symm_apply_apply _⟩⟩

end Brunnian.Appendix.Link
