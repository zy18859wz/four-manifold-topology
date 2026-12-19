module

public import Formal.PathWalk
public import Formal.PathSheets

@[expose] public section
noncomputable section
open Set Topology

namespace Niu.Paths

variable {M : Type} [TopologicalSpace M]

/-- The endpoint of an arbitrary lift is represented by concatenation. -/
theorem ends_from (h : Basis M) {q : M} (a : Point q) {y : M} (l : Path a.pt y)
    (b : C(unitInterval, Point q)) (h₀ : b 0 = a) (hp : ∀ t, (b t).pt = l t) :
    b 1 = (⟨y,a.cls.trans (Path.Homotopic.Quotient.mk l)⟩ : Point q) := by
  obtain ⟨p,he⟩ := walk_lift l a.cls
  have hb : (⇑b) = ⇑p := by
    refine (covering h q).eq_of_comp_eq b.continuous p.continuous ?_ 0 (h₀.trans p.source.symm)
    exact funext fun t => (hp t).trans (he t).symm
  exact (congrFun hb 1).trans p.target

theorem ends (h : Basis M) (q : M) (y : M) (l : Path q y)
    (b : C(unitInterval, Point q)) (h₀ : b 0 = origin q) (hp : ∀ t, (b t).pt = l t) :
    b 1 = (⟨y,⟦l⟧⟩ : Point q) := by
  have hh := ends_from h (origin q) l b h₀ hp
  exact hh.trans (congrArg (Point.mk y)
    (Path.Homotopic.Quotient.refl_trans (Path.Homotopic.Quotient.mk l)))

/-- Projection of a path upstairs represents the difference of the endpoint
classes. This gives a direct proof for paths with any two common endpoints. -/
theorem projection_class (h : Basis M) {q : M} {a b : Point q} (p : Path a b) :
    Path.Homotopic.Quotient.mk (p.map (covering h q).continuous) = a.cls.symm.trans b.cls := by
  have hh := ends_from h a (p.map (covering h q).continuous) p.toContinuousMap p.source
    (fun _ => rfl)
  have hh' : b = (⟨b.pt,a.cls.trans (Path.Homotopic.Quotient.mk
      (p.map (covering h q).continuous))⟩ : Point q) := p.target.symm.trans hh
  have he : b.cls = a.cls.trans (Path.Homotopic.Quotient.mk
      (p.map (covering h q).continuous)) := eq_of_heq (Point.mk.inj hh').2
  rw [he,← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

theorem unique_path_class (h : Basis M) {q : M} {a b : Point q} (p r : Path a b) :
    Path.Homotopic p r := by
  have hh := Path.Homotopic.Quotient.eq.mp
    ((projection_class h p).trans (projection_class h r).symm)
  exact ((covering h q).homotopicRel_iff_comp (f₀ := p.toContinuousMap)
    (f₁ := r.toContinuousMap) (S := {(0 : unitInterval),1})
    ⟨0,by simp,p.source.trans r.source.symm⟩).mpr hh

/-- Connectivity and uniqueness of relative homotopy classes upstairs
do not require connectedness of any other component of the base. -/
theorem simply_connected (h : Basis M) (q : M) : SimplyConnectedSpace (Point q) :=
  simply_connected_iff_paths_homotopic'.mpr ⟨path_connected q,unique_path_class h⟩

end Niu.Paths
