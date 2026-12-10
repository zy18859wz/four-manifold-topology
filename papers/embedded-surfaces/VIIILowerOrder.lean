import VIIIAxialOrientation

noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.KnotChoice.SourceDirection
open Rim OrientedCap KnotClosure KnotChartSign
/-- On the open lower half of the capped torus the physical knot core
increases in the positive local coordinate of the closed source knot. -/
theorem lower_order {W : ClassicalKnot} (F : FramedPresentation W)
    {o : Orientation 1 S₁} (orient : Increasing F.puncturePoint F.sourceAxes o)
    (axis : ∀ t,F.arc.arc t=puncturedKnot W F.puncturePoint F.sourceAxes F.ambientAxes t)
    (T : FramedTube F.cutoff) (b : Box T) :
    ∃ u : C(Line,S₁),PositiveChart o u ∧ range u={F.puncturePoint}ᶜ ∧
      ∀ z w : Circle,(z:ℂ).im≤0 → (w:ℂ).im≤0 → (z:ℂ).re<(w:ℂ).re →
        ∃ a c : ℝ,a<c ∧
          u ![a]=parameter b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq z ∧
          u ![c]=parameter b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq w := by
  obtain ⟨u,pos,img,mono⟩:=orient
  refine ⟨u,pos,img,?_⟩
  intro z w hz hw hx
  let d:=puncture F.puncturePoint F.sourceAxes
  have coords (v : Circle) (hv : (v:ℂ).im≤0) :
      ∃ t : ℝ,u ![t]=parameter b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq v ∧
        d (u ![t])=axial b v := by
    rw [parameter_lower b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq axis v hv]
    have mem : d.symm (axial b v) ∈ range u := by
      rw [img,←puncture_source F.puncturePoint F.sourceAxes]
      exact d.map_target (by simp [d])
    obtain ⟨a,ha⟩:=mem
    have e : (![a 0] : Line)=a := by ext i; fin_cases i; rfl
    exact ⟨a 0,e ▸ ha,by rw [e,ha,d.right_inv (by simp [d])]⟩
  obtain ⟨a,ha,da⟩:=coords z hz
  obtain ⟨c,hc,dc⟩:=coords w hw
  refine ⟨a,c,?_,ha,hc⟩
  by_contra! le
  have rev:=mono.monotone le
  change d (u ![c])≤d (u ![a]) at rev
  rw [dc,da] at rev
  exact (not_lt_of_ge rev) (mul_lt_mul_of_pos_left hx b.positive)
end EmbeddedSurfaces.Geometry.KnotChoice.SourceDirection
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SourceDirection.lower_order
