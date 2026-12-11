import SurfaceConcordance.CellEquivalence

/-! A collar push and its lift to an arbitrary connected covering.
No compactness of the ambient manifold or of the cover is used. -/
noncomputable section
namespace SurfaceConcordance
open Topology Set Geometric
open scoped Manifold ContDiff
variable {W E : Type*} [TopologicalSpace W] [TopologicalSpace E]
namespace Interior
abbrev incl (U : Set W) : C(U,W) := ⟨Subtype.val,continuous_subtype_val⟩
abbrev pre (U : Set W) (p : C(E,W)) := (p : E → W) ⁻¹' U
abbrev proj (U : Set W) (p : C(E,W)) : C(pre U p,U) :=
  ⟨fun a => ⟨p a.val,a.property⟩,(p.continuous.comp continuous_subtype_val).subtype_mk _⟩

structure Push (U K : Set W) where
  h : C(I × W,W)
  start : ∀ y, h (0,y) = y
  last : ∀ y, h (1,y) ∈ U
  stay : ∀ t y, y ∈ U → h (t,y) ∈ U
  fix : ∀ t y, y ∈ K → h (t,y) = y

variable {U K : Set W} (D : Push U K)

def Push.retract : C(W,U) := ⟨fun y => ⟨D.h (1,y),D.last y⟩,
  (D.h.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

include D in
theorem Push.equivalence : IsEquivalence (incl U) := by
  refine ⟨D.retract,ContinuousMap.Homotopic.symm ⟨?_⟩,ContinuousMap.Homotopic.symm ⟨?_⟩⟩
  · exact ⟨⟨fun z => ⟨D.h (z.1,z.2.val),D.stay _ _ z.2.property⟩,
      (D.h.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val)).subtype_mk _⟩,
      fun x => Subtype.ext (D.start _),fun _ => rfl⟩
  · exact ⟨D.h,D.start,fun _ => rfl⟩

def Push.lift (p : C(E,W)) (hp : IsCoveringMap (p : E → W)) :
    Push (pre U p) (pre K p) := by
  let H : C(I × E,W) := ⟨fun z => D.h (z.1,p z.2),by fun_prop⟩
  have h0 (a : E) : H (0,a) = p a := D.start _
  let L := hp.liftHomotopy H (.id E) h0
  have eq (t : I) (a : E) : p (L (t,a)) = D.h (t,p a) :=
    congrFun (hp.liftHomotopy_lifts H (.id E) h0) (t,a)
  have ini (a : E) : L (0,a) = a := hp.liftHomotopy_zero H (.id E) h0 a
  refine ⟨L,ini,fun a => ?_,fun t a ha => ?_,fun t a ha => ?_⟩
  · change p (L (1,a)) ∈ U
    rw [eq]; exact D.last _
  · change p (L (t,a)) ∈ U
    rw [eq]; exact D.stay _ _ ha
  · have fixed (s : I) : p (L (s,a)) = p a := (eq s a).trans (D.fix _ _ ha)
    exact (hp.const_of_comp (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s r => (fixed s).trans (fixed r).symm) t 0).trans (ini a)

end Interior

/-- Collar neighbourhood theorem in push-off form. Only avoidance of a
specified compact set in the interior is required of the collar. -/
axiom External.collar_push {HW : Type*} [TopologicalSpace HW]
    (J : ModelWithCorners ℝ (Euc 4) HW) [ChartedSpace HW W] [IsManifold J ∞ W]
    [T2Space W] [SecondCountableTopology W] (K : Set W) (c : IsCompact K)
    (s : K ⊆ J.interior W) : Nonempty (Interior.Push (J.interior W) K)

end SurfaceConcordance
