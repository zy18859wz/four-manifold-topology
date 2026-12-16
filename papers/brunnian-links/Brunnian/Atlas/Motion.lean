module

public import Brunnian.Atlas.MotionSphere
public import Brunnian.Atlas.MotionRealization

/-!
# Exotic Brunnian links in an abstract smooth four-sphere

The sphere, the components and the spanning balls are specified in
charts. The positive isotopies respect the labels. The obstruction
excludes even a diffeomorphism carrying one union onto the other.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function

variable {E : Type} [TopologicalSpace E] {A : Atlas 4 E} {ι : Type}

namespace Atlas

/-- The ambient space is required to have the standard smooth structure. -/
structure ExoticBrunnian (A : Atlas 4 E) (L U : ι → Set E) : Prop where
  ambient : A.IsFourSphere
  components : 2 ≤ Nat.card ι
  link : A.SphereSystem L
  unlink : A.Spanned U
  topological : A.Isotopic false ∅ L U
  proper : ∀ S : Set ι, S ≠ univ →
    A.Isotopic true ∅ (fun i : S => L i) (fun i : S => U i)
  exotic : ¬ A.PairDiff L U

theorem isFourSphere_iff_realized (A : Atlas 4 E) :
    A.IsFourSphere ↔ ∃ P : Realization A, P.body.pts = sphere 4 := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨Realization.ofNativeDiff (D := roundBody 4 (by decide) (by decide)) h,rfl⟩
  · rintro ⟨P,h⟩
    rw [P.isFourSphere_iff,h]

namespace ExoticBrunnian
variable {L U : ι → Set E} (h : A.ExoticBrunnian L U)

include h

theorem homeomorphic : PairHomeo L U := h.topological.homeo

theorem no_smooth (R : Set E) : ¬ A.Isotopic true R L U :=
  fun iso => h.exotic iso.pair

theorem no_relabel (R : Set E) (e : ι ≃ ι) : ¬ A.Isotopic true R L (U ∘ e) :=
  fun iso => h.exotic (iso.pair_of_relabel e.surjective)

/-- Labelled smooth isotopy holds for precisely the proper subfamilies. -/
theorem proper_iff (S : Set ι) :
    A.Isotopic true ∅ (fun i : S => L i) (fun i : S => U i) ↔ S ≠ univ := by
  refine ⟨fun iso e => ?_,h.proper S⟩
  subst S
  exact h.no_smooth ∅ (iso.reindex (fun i : ι => ⟨i,trivial⟩))

end ExoticBrunnian
end Atlas

namespace Realization

variable (P : Realization A)

/-- The full link property in any identification with the standard sphere. -/
theorem exotic_iff (h : P.body.pts = sphere 4) (L U : ι → Set E) :
    A.ExoticBrunnian L U ↔ Brunnian.ExoticBrunnian (P.marks L) (P.marks U) := by
  have link := P.sphereSystem_iff L
  have unlink := P.spanned_iff U
  have top := P.isotopic_empty_iff false L U
  have proper (S : Set ι) := P.isotopic_empty_iff true
    (fun i : S => L i) (fun i : S => U i)
  have pair := P.pairDiff_iff L U
  rw [h] at link unlink top pair
  simp only [h] at proper
  constructor
  · intro x
    exact ⟨x.components,link.mp x.link,unlink.mp x.unlink,top.mp x.topological,
      fun S hs => (proper S).mp (x.proper S hs),fun d => x.exotic (pair.mpr d)⟩
  · intro x
    exact ⟨A.isFourSphere_iff_realized.mpr ⟨P,h⟩,x.components,link.mpr x.link,
      unlink.mpr x.unlink,top.mpr x.topological,
      fun S hs => (proper S).mpr (x.proper S hs),fun d => x.exotic (pair.mp d)⟩

/-- The identification with the sphere may be prescribed point by point. -/
theorem exotic_at {a : V → V} (ha : IsDiff a P.body.pts (sphere 4)) (L U : ι → Set E) :
    A.ExoticBrunnian L U ↔
      Brunnian.ExoticBrunnian (fun i => a '' P.marks L i) (fun i => a '' P.marks U i) := by
  obtain ⟨Q,hQ,e⟩ := P.reembed (Atlas.roundBody 4 (by decide) (by decide)) ha
  have h (K : ι → Set E) : Q.marks K = fun i => a '' P.marks K i := by
    funext i
    rw [marks,marks,image_image]
    exact image_congr (fun x _ => e x)
  rw [Q.exotic_iff (congrArg Body.pts hQ),h,h]

theorem change_exotic_iff (Q : Realization A) (hp : P.body.pts = sphere 4)
    (hq : Q.body.pts = sphere 4) (L U : ι → Set E) :
    Brunnian.ExoticBrunnian (P.marks L) (P.marks U) ↔
      Brunnian.ExoticBrunnian (Q.marks L) (Q.marks U) :=
  (P.exotic_iff hp L U).symm.trans (Q.exotic_iff hq L U)

end Realization

/-- No independent embedding hypothesis is needed for a standard sphere. -/
theorem Atlas.exotic_iff_realized (A : Atlas 4 E) (L U : ι → Set E) :
    A.ExoticBrunnian L U ↔ ∃ P : Realization A, P.body.pts = sphere 4 ∧
      Brunnian.ExoticBrunnian (P.marks L) (P.marks U) := by
  constructor
  · intro h
    obtain ⟨P,hP⟩ := A.isFourSphere_iff_realized.mp h.ambient
    exact ⟨P,hP,(P.exotic_iff hP L U).mp h⟩
  · rintro ⟨P,hP,h⟩
    exact (P.exotic_iff hP L U).mpr h

/-- Regard a family of ambient subsets as a family on the sphere itself. -/
def sphereMarks (L : ι → Region) (i : ι) : Set (sphere 4) := Subtype.val ⁻¹' L i

theorem sphereMarks_image {L : ι → Region} (h : ∀ i, L i ⊆ sphere 4) :
    Realization.fourSphere.marks (sphereMarks L) = L := by
  funext i
  change Subtype.val '' (Subtype.val ⁻¹' L i : Set (sphere 4)) = L i
  rw [image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_left.mpr (h i)]

theorem exotic_fourSphere_iff {L U : ι → Region} (hl : ∀ i, L i ⊆ sphere 4)
    (hu : ∀ i, U i ⊆ sphere 4) :
    Atlas.fourSphere.ExoticBrunnian (sphereMarks L) (sphereMarks U) ↔
      Brunnian.ExoticBrunnian L U := by
  rw [Realization.fourSphere.exotic_iff rfl,sphereMarks_image hl,sphereMarks_image hu]

end Brunnian.Classifying

namespace Brunnian
open Classifying

/-- The embedded link conclusion gives the full statement in charts. -/
theorem ExoticBrunnian.atlas {ι : Type} {L U : ι → Region} (h : ExoticBrunnian L U) :
    Atlas.fourSphere.ExoticBrunnian (sphereMarks L) (sphereMarks U) :=
  (exotic_fourSphere_iff h.link.sub h.unlink.system.sub).mpr h

end Brunnian
