module

public import Brunnian.Partner.Tubes
public import Brunnian.Links.Cores
public import Brunnian.Links.Movement
public import Brunnian.Cyclic.Motion
public import Brunnian.Geometry.SurgeryGroup

/-!
# A single motion theorem for families of circles

The one-tube motion in the partner construction and the two auxiliary
motion results used in the cyclic invariant and free-basis calculations
are consequences of the same compactly supported version. The group map
from the core to a handle is handled by the linear deformation retraction.
-/

@[expose] public section
noncomputable section
namespace Brunnian.CompactTubeMotion

open Set Function

variable (P : CompactTubeMotion)
include P

theorem single {X : Four} {u v : V → V} {x : X.π}
    (hu : IsEmb u handle (int4 X.pts)) (hv : IsEmb v handle (int4 X.pts))
    (ru : Represents X u x) (rv : Represents X v x) :
    ∃ g, IsDiff g X.pts X.pts ∧ EqOn g id (bd4 X.pts) ∧
      g '' (u '' handle) = v '' handle ∧ g '' (u '' sphere 1) = v '' sphere 1 := by
  have a : Tubes handle X.pts (fun _ : Unit => u) :=
    ⟨fun _ => hu,fun _ _ ne => False.elim (ne (Subsingleton.elim _ _))⟩
  have b : Tubes handle X.pts (fun _ : Unit => v) :=
    ⟨fun _ => hv,fun _ _ ne => False.elim (ne (Subsingleton.elim _ _))⟩
  obtain ⟨g,C,hg,_,hc,fix,he⟩ := P (x := fun _ => x) a b (fun _ => ru) (fun _ => rv)
  have hs : bd4 X.pts ⊆ X.pts \ C := fun _ h => ⟨h.1,fun h' => h.2 (hc h')⟩
  exact ⟨g,hg,fix.mono hs,he ()⟩

theorem tubes (std : HandleFacts) (pr : ProductInputs)
    (circle : ∃ C : Body 1, C.pts = sphere 1) : TubeIsotopy := by
  refine ⟨?_,?_⟩
  · intro H hH
    obtain ⟨C,hC⟩ := circle
    let i := Emb.incl C H (by rw [hC,hH]; exact Basis.core_subset)
    have bi := coreIso hC hH i rfl
    obtain ⟨e⟩ := (std.seamIso hH).cyclic pr
    exact ⟨C,i,e.trans (i.equiv bi).symm,hC,rfl,bi⟩
  · intro X u v x hu hv ru rv
    obtain ⟨g,hg,fix,he,_⟩ := P.single hu hv ru rv
    exact ⟨g,hg,fix,he⟩

theorem motion (std : HandleFacts) : MotionInputs := by
  have hs : seam ⊆ bd4 handle := std.boundary.ge
  refine ⟨Basis.core_subset,hs.trans edge_subset,hs,?_⟩
  intro X u v x hu hv ru rv
  obtain ⟨g,hg,_,e⟩ := P.single hu hv ru rv
  exact ⟨g,hg,e⟩

theorem sums : Basis.MoveTubes := by
  intro X ι _ u v hu hv h
  choose x h₁ h₂ using h
  obtain ⟨g,_,hg,_,_,_,he⟩ := P hu hv h₁ h₂
  exact ⟨g,hg,he⟩

end Brunnian.CompactTubeMotion

