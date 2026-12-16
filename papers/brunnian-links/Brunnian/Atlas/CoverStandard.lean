module

public import Brunnian.Atlas.CoverCharts
public import Brunnian.Atlas.CoverLoops
public import Brunnian.Background.Morse
public import Brunnian.Geometry.SphereTopology
public import Brunnian.Partner.Smoothing

/-!
# Finite covers of the standard connected sums in charts

The standard model is specified by a smooth parametrization. Its
compactness and separation pass to a finite cover. For the source
only connectedness is assumed. Whitney gives a realization of the
source to which the Morse comparison applies.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Classifying

namespace Classifying
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas 4 E} {B : Atlas 4 F} {m d : ℕ}

/-- A smooth parametrization by a standard connected sum of m copies
of the product. The case m = 0 means the standard four-sphere. -/
def Atlas.StandardJ (A : Atlas 4 E) (m : ℕ) : Prop :=
  ∃ (J : Four) (f : J.pts → E), IsJ m J ∧ (Atlas.native J).Diffeomorphism A f univ univ

theorem Atlas.StandardJ.native {J : Four} (hJ : IsJ m J) : (Atlas.native J).StandardJ m :=
  ⟨J,id,hJ,(Atlas.native J).diff_id univ⟩

theorem Atlas.StandardJ.model (h : A.StandardJ m) :
    ∃ P : Realization A, IsJ m P.body := by
  obtain ⟨J,_,hJ,hf⟩ := h
  exact ⟨Realization.parametrized J hf,hJ⟩

theorem Realization.standardJ_iff (P : Realization A) : A.StandardJ m ↔ IsJ m P.body := by
  constructor
  · rintro ⟨J,f,hJ,hf⟩
    have h := ((native J).compare P univ univ).mp ⟨f,hf⟩
    rw [(native J).full,P.full] at h
    obtain ⟨u,hu⟩ := h
    change IsDiff u J.pts P.body.pts at hu
    refine ⟨⟨?_,?_⟩,WithHandles.post hJ.2 ⟨u,hu⟩⟩
    · rw [Body.Compact,← hu.image]
      exact hJ.1.1.image_of_continuousOn hu.smooth.continuousOn
    · rw [← hu.image_edge,hJ.1.2,image_empty]
  · intro h
    obtain ⟨u,hu⟩ := ((native P.body).compare P univ univ).mpr
      (by
        rw [(native P.body).full,P.full]
        exact Diffeomorphic.refl P.body.pts)
    exact ⟨P.body,u,h,hu⟩

namespace Atlas.Covering
variable (p : A.Covering B)

/-- Version using any two given realizations. -/
theorem standard_of_models (M : MorseInputs) (P : Realization A) (Q : Realization B)
    (hp : p.Degree d) (hB : B.StandardJ m) :
    d ≤ d*m + 1 ∧ A.StandardJ (1 + d*m - d) := by
  obtain ⟨le,h⟩ := cover_isJ_bound M (P.realizeCover Q p)
    ((P.realizeCover_degree Q p).mpr hp) (Q.standardJ_iff.mp hB)
  exact ⟨le,P.standardJ_iff.mpr h⟩

/-- Lemma 2.2(i) in the given atlases, including the rank bound. -/
theorem standard [ConnectedSpace E] (W : Whitney) (M : MorseInputs)
    (hp : p.Degree d) (hB : B.StandardJ m) :
    d ≤ d*m + 1 ∧ A.StandardJ (1 + d*m - d) := by
  obtain ⟨Q,hQ⟩ := hB.model
  let _ := Q.identify.t2Space
  let _ := hausdorff p.cover
  let _ := isCompact_iff_compactSpace.mp hQ.1.1
  let _ := Q.identify.compactSpace
  let _ := p.compact ⟨d,hp⟩
  obtain ⟨P⟩ := A.compact_realization W le_rfl
  exact p.standard_of_models M P Q hp hB

theorem standard_positive [ConnectedSpace E] (W : Whitney) (M : MorseInputs)
    (hp : p.Degree d) (hB : B.StandardJ m) (hm : 0 < m) :
    A.StandardJ (1 + d*(m-1)) := by
  have h := (p.standard W M hp hB).2
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simpa only [Nat.mul_succ,← Nat.add_assoc,Nat.add_sub_cancel,Nat.succ_sub_one] using h

/-- For the four-sphere no finite-degree assumption or realization is
needed. Every connected smooth covering is a diffeomorphism. -/
theorem sphere [ConnectedSpace E] (hB : B.StandardJ 0) :
    p.Degree 1 ∧ A.Diffeomorphism B p.f univ univ ∧ A.StandardJ 0 := by
  obtain ⟨J,f,hJ,hf⟩ := hB
  obtain ⟨u,hu⟩ : Diffeomorphic (Brunnian.sphere 4) J.pts := hJ.2
  let _ := SphereTopology.sphere_four
  let _ := (hu.homeo.trans hf.homeo).symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  have ho : Surjective (p.π x) := fun y => ⟨1,Subsingleton.elim _ _⟩
  have hd := p.diff_of_surjective x ho
  obtain ⟨v,hv,_,_⟩ := hd.inverse_exists
  exact ⟨(p.degree_iff x).mpr ⟨one_pos,Subgroup.index_eq_one.mpr
    (MonoidHom.range_eq_top.mpr ho)⟩,hd,J,v ∘ f,hJ,hv.comp hf⟩

end Atlas.Covering
end Classifying

namespace Paper

theorem lemma_2_2_i_atlas (W : Whitney) (c : HandleCalculus) (h : StandardHeights)
    (b : SupportedBoundaryGerm) (r : SmoothReplacement)
    {E F : Type} [TopologicalSpace E] [TopologicalSpace F] [ConnectedSpace E]
    {A : Atlas 4 E} {B : Atlas 4 F} {m d : ℕ}
    (p : A.Covering B) (hp : p.Degree d) (hB : B.StandardJ m) :
    d ≤ d*m + 1 ∧ A.StandardJ (1 + d*m - d) :=
  p.standard W (standard_morse c h (standard_paste b) r) hp hB

end Paper
end Brunnian
