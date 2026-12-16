module

public import Brunnian.Topological.Classification
public import Brunnian.Geometry.Pasting
public import Brunnian.Units.CyclicBoundary

/-!
# The prescribed topological identification in Proposition 3.2

Freedman–Quinn 11.7A enters only on the open complement. After recovering
the homotopy type of the compact exterior we realize the specified boundary
identification on fundamental groups, up to homotopy, and then pointwise.
Only then is relative rigidity (§11.5) applied.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function ContinuousMap Partner

/-- Freedman–Quinn, §11.5, p. 205, in the special case of compact smooth
four-manifolds of circle homotopy type with infinite cyclic groups.
Those conditions imply asphericity and poly-(finite or cyclic) groups.
The specified homotopy equivalence must already induce a homeomorphism
of boundaries. The homotopy to the new homeomorphism is relative to
the entire boundary. -/
def FQRigidity : Prop :=
  ∀ {A B : Four}, A.Compact → B.Compact → CircleType A.pts → CircleType B.pts →
    Nonempty (A.π ≃* Zed) → Nonempty (B.π ≃* Zed) →
    ∀ (E : A.pts ≃ₕ B.pts) (φ : V → V), TopIso φ (bd4 A.pts) (bd4 B.pts) →
      (∀ x : A.pts, x.val ∈ bd4 A.pts → (E x).val = φ x.val) →
      ∃ (f : V → V) (h : TopIso f A.pts B.pts),
        E.toFun.HomotopicRel h.homeo.toHomotopyEquiv.toFun {x : A.pts | x.val ∈ bd4 A.pts}

structure TopologicalInputs : Prop where
  standard : HandleFacts
  cut : ExcisionInputs
  maps : CircleMaps
  extend : BoundaryHEP
  unknot : FQUnknot
  rigid : FQRigidity

namespace Circle

theorem seam_compact (std : HandleFacts) : IsCompact seam := by
  have e : seam = handle ∩ {x | Round.v x = 1} :=
    Set.ext fun _ => ⟨fun h => ⟨seam_subset_handle h,h.2.2⟩,
      fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩
  rw [e]
  exact std.compact.inter_right (isClosed_eq Round.smooth_v.continuous continuous_const)

theorem homeomorphism (maps : CircleMaps) (hep : BoundaryHEP) (rigid : FQRigidity)
    {D : Body 3} {A B : Four} (cd : D.Compact) (ca : A.Compact) (cb : B.Compact)
    (ha : CircleType A.pts) (hb : CircleType B.pts) (z : A.π ≃* Zed)
    (i : Emb D A) (j : Emb D B) (bi : Bijective i.π) (bj : Bijective j.π)
    (hd : D.pts = bd4 A.pts) (hi : i.f = id)
    (e : TopIso j.f (bd4 A.pts) (bd4 B.pts)) :
    ∃ f, TopIso f A.pts B.pts ∧ EqOn f j.f (bd4 A.pts) := by
  obtain ⟨E,hE⟩ := exact_boundary maps hep cd ca cb ha hb i j bi bj hd hi
  let z' := ((j.equiv bj).symm.trans (i.equiv bi)).trans z
  obtain ⟨f,hf,rel⟩ := rigid ca cb ha hb ⟨z⟩ ⟨z'⟩ E j.f e hE
  refine ⟨f,hf,?_⟩
  intro x hx
  let y : A.pts := ⟨x,edge_subset hx⟩
  have eq := rel.fst_eq_snd (x := y) hx
  exact (congrArg Subtype.val eq.symm).trans (hE y hx)

end Circle

/-- The homeomorphism agrees with the prescribed boundary map pointwise.
The group isomorphism between the two boundary inclusions is deduced
from the selected marking and van Kampen. -/
theorem Tubed.topological_exterior (F : TopologicalInputs) {M : Four} (K : Tubed M)
    (h : M.pts = sphere 4) (e : Nonempty (K.ext.π ≃* Zed)) {φ : V → V}
    (p : IsDiff φ (bd4 K.ext.pts) seam) :
    ∃ f, TopIso f K.ext.pts handle ∧ EqOn f φ (bd4 K.ext.pts) := by
  have ha := K.circle_type standard_shapes.capFace F.unknot h e
  obtain ⟨z⟩ := e
  obtain ⟨D,i,hd,_,hi,bi⟩ := K.boundary_of_cyclic F.cut h z
  obtain ⟨H,hh⟩ := F.standard.model
  have hb : CircleType H.pts := by rw [hh]; exact Circle.handle_type
  have cb : H.Compact := by unfold Body.Compact; rw [hh]; exact F.standard.compact
  have eφ : IsDiff φ D.pts seam := by rw [hd]; exact p
  obtain ⟨_,g,_⟩ := eφ.inverse_exists
  have cd : D.Compact := by
    unfold Body.Compact
    rw [← g.image]
    exact (Circle.seam_compact F.standard).image_of_continuousOn g.smooth.continuousOn
  have d : IsDiff φ D.pts (bd4 H.pts) := by rw [hh,F.standard.boundary]; exact eφ
  let j := Emb.ofMap D H (emb_target d.toIsEmb edge_subset)
  have bj := iso_through_boundary (F.standard.seamIso hh) j d
  have t : TopIso j.f (bd4 K.ext.pts) (bd4 H.pts) := by rw [← hd]; exact d.top
  rw [← hh]
  exact Circle.homeomorphism F.maps F.extend F.rigid cd K.compact cb ha hb z i j bi bj hd hi t

end Brunnian.KnotUnits
