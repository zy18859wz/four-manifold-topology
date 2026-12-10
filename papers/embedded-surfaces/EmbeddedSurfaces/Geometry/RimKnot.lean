import EmbeddedSurfaces.Geometry.RimLocal
import EmbeddedSurfaces.Geometry.Targets

/-! Puncturing a classical knot at one of its own points preserves its entire
open complement. Both ambient and knot parameters use stereographic charts. -/
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff

namespace EmbeddedSurfaces.Geometry.Rim

/-- A punctured round sphere in linear coordinates. -/
def puncture {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : StandardSphere n) (L : Euclid n ≃L[ℝ] E) : OpenPartialHomeomorph (StandardSphere n) E := by
  letI : Fact (Module.finrank ℝ (Euclid (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (stereographic' n p).trans L.toHomeomorph.toOpenPartialHomeomorph

@[simp] theorem puncture_source {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : StandardSphere n) (L : Euclid n ≃L[ℝ] E) : (puncture p L).source = {p}ᶜ := by
  simp [puncture, OpenPartialHomeomorph.trans_source]

@[simp] theorem puncture_target {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : StandardSphere n) (L : Euclid n ≃L[ℝ] E) : (puncture p L).target = univ := by
  simp [puncture, OpenPartialHomeomorph.trans_target]

/-- The knot with its chosen point at infinity, expressed as one map of the
line into the three-dimensional slice. -/
def puncturedKnot (K : ClassicalKnot) (p : StandardSphere 1)
    (L : Euclid 1 ≃L[ℝ] ℝ) (J : Euclid 3 ≃L[ℝ] Slice) (t : ℝ) : Slice :=
  puncture (K.val p) J (K.val ((puncture p L).symm t))

theorem punctured_range (K : ClassicalKnot) (p : StandardSphere 1)
    (L : Euclid 1 ≃L[ℝ] ℝ) (J : Euclid 3 ≃L[ℝ] Slice) (s : Slice) :
    s ∈ range (puncturedKnot K p L J) ↔ (puncture (K.val p) J).symm s ∈ range K.val := by
  let d := puncture p L
  let a := puncture (K.val p) J
  have hd (t : ℝ) : d.symm t ≠ p := by
    have h := d.map_target (show t ∈ d.target by simp [d]); simpa [d] using h
  have ha (s : Slice) : a.symm s ≠ K.val p := by
    have h := a.map_target (show s ∈ a.target by simp [a]); simpa [a] using h
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨d.symm t, ?_⟩
    exact (a.left_inv (by simpa [a] using fun h => hd t (K.property.isEmbedding.injective h))).symm
  · rintro ⟨x, hx⟩
    have hxp : x ≠ p := fun he => ha s (hx.symm.trans (congrArg K.val he))
    refine ⟨d x, ?_⟩
    change a (K.val (d.symm (d x))) = s
    rw [d.left_inv (by simpa [d] using hxp), hx, a.right_inv (by simp [a])]

/-- The actual complement homeomorphism goes from the slice into the original
three-sphere by inverse stereographic projection. -/
def puncturedComplement (K : ClassicalKnot) (p : StandardSphere 1)
    (L : Euclid 1 ≃L[ℝ] ℝ) (J : Euclid 3 ≃L[ℝ] Slice) :
    OpenComplement (puncturedKnot K p L J) ≃ₜ OpenComplement K.val := by
  let a := puncture (K.val p) J
  have hsource (x : OpenComplement K.val) : x.val ∈ a.source := by
    simpa [a] using (fun h : x.val = K.val p => x.property ⟨p, h.symm⟩)
  have htarget (s : Slice) : s ∈ a.target := by simp [a]
  exact
    { toFun := fun q => ⟨a.symm q.val, fun h => q.property ((punctured_range K p L J q.val).2 h)⟩
      invFun := fun x => ⟨a x.val, fun h => x.property (by
        have hi := (punctured_range K p L J (a x.val)).1 h
        change a.symm (a x.val) ∈ range K.val at hi
        rwa [a.left_inv (hsource x)] at hi)⟩
      left_inv := fun q => Subtype.ext (a.right_inv (htarget q.val))
      right_inv := fun x => Subtype.ext (a.left_inv (hsource x))
      continuous_toFun := (a.symm.continuousOn.comp_continuous continuous_subtype_val
        (fun q => htarget q.val)).subtype_mk _
      continuous_invFun := (a.continuousOn.comp_continuous continuous_subtype_val hsource).subtype_mk _ }

/-- A long arc presented as the punctured image of a given knot has that
classical knot's open complement. -/
def presentedComplement (k : LongArc) (K : ClassicalKnot) (p : StandardSphere 1)
    (L : Euclid 1 ≃L[ℝ] ℝ) (J : Euclid 3 ≃L[ℝ] Slice)
    (image_eq : range k.arc = range (puncturedKnot K p L J)) :
    OpenComplement k.arc ≃ₜ OpenComplement K.val :=
  (Homeomorph.setCongr (congrArg (fun s : Set Slice => sᶜ) image_eq)).trans
    (puncturedComplement K p L J)

end EmbeddedSurfaces.Geometry.Rim
