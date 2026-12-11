import SurfaceConcordance.SevenExteriorPuncture

/-! The exterior inclusion in Proposition 7.1(2), for an arbitrary
closed embedded surface admitting a transverse dual sphere in a smooth
four-manifold without boundary. No restriction on the normal Euler
number of the sphere, or on the surface group, is needed here. -/
noncomputable section
namespace SurfaceConcordance.Exterior
open Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Manifold Geometric

section
variable {S W : Type*} [TopologicalSpace S] [TopologicalSpace W]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) W]
  {f : C(S,W)} {T : Tube f} {s : S} (c : Coordinates f T.body T.π T.out s)
  (d : C(Round,W)) (t : Round)

/-- Every element of the fundamental group of the actual circle fiber
dies, including at arbitrary choices of basepoint on that fiber. -/
theorem meridian_trivial
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sd : ContMDiff (𝓡 2) (𝓡 4) ∞ d)
    (meet : f s = d t) (only : ∀ y,d y ∈ range f → y = t)
    (reg : NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (f ∘ Prod.fst) (d ∘ Prod.snd) (s,t))
    (v : Rim2) : Kills (meridian (Outside T.body) T.body T.π (c.rim (0,v))) := by
  letI := punctured t
  obtain ⟨Y,_,H⟩ := punctured_homotopy c d t sf sd meet only reg
  have kill := Kills.homotopic H (Kills.using_space Y (T.out.comp (puncture d t only)))
  let p := T.π.comp (sharedRight (Outside T.body) T.body)
  let z := c.rim (0,v)
  let lift : C(↥(Fiber p z),↥(p ⁻¹' {s})) :=
    ⟨fun x => ⟨x.val,(show p x.val = p z from x.property).trans (c.at_center v)⟩,
     continuous_subtype_val.subtype_mk _⟩
  have eq : meridian (Outside T.body) T.body T.π z = c.center.comp (c.angle.comp lift) := by
    ext x
    exact congrArg (fun y : ↥(Outside T.body ∩ T.body) => y.val) (c.angle_inverse (lift x)).symm
  rw [show c.rim (0,v) = z from rfl,eq]
  exact Kills.pre _ kill
end

section
variable {S W : Type*}
  [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
  [T2Space S] [SecondCountableTopology S] [CompactSpace S] [ConnectedSpace S]
  [TopologicalSpace W] [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]
  [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
  (f : C(S,W)) (hf : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)

include hf in
theorem outside_connected (T : Tube f) : PathConnectedSpace (Outside T.body) := by
  letI := chart_pathConnected (M:=W) (𝓡 4)
  have hp : IsPathConnected (range f)ᶜ := by
    have eq : (univ : Set W) \ range f = (range f)ᶜ := by ext; simp
    rw [← eq]
    exact External.path_avoidance (m:=2) (n:=4) (by decide) f hf univ
      isOpen_univ isPathConnected_univ
  letI := isPathConnected_iff_pathConnectedSpace.mp hp
  have onto : Function.Surjective T.out := by
    intro x
    have hx : x.val ∈ (range f)ᶜ := fun h => x.property (T.inside h)
    exact ⟨⟨x.val,hx⟩,Subtype.ext (T.fixes _ x.property)⟩
  exact onto.pathConnectedSpace T.out.continuous

variable (d : C(Round,W)) (hd : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d)
  (s : S) (t : Round) (meet : f s = d t)
  (single : (range f ∩ range d).Subsingleton)
  (reg : NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (f ∘ Prod.fst) (d ∘ Prod.snd) (s,t))

include hf hd meet single reg

/-- Any closed tube with the standard normal-coordinate properties works,
even when the sphere has not been straightened to a fiber in that tube. -/
theorem of_dual (T : Tube f) (x : Outside T.body) :
    Function.Bijective (FundamentalGroup.map (Sum.inclusion (Outside T.body)) x) := by
  letI := chart_pathConnected (M:=S) (𝓡 2)
  letI := disk_contract
  letI := rim_connected
  letI := outside_connected f hf T
  have only (y : Round) (hy : d y ∈ range f) : y = t :=
    hd.isEmbedding.injective (single ⟨hy,mem_range_self y⟩ ⟨⟨s,meet⟩,mem_range_self t⟩)
  obtain ⟨c⟩ := T.coordinates s
  let v := Classical.arbitrary Rim2
  let z := c.rim (0,v)
  have kill := meridian_trivial c d t hf.contMDiff hd.contMDiff meet only reg v
  have cov : Outside T.body ∪ T.body = univ := by
    apply eq_univ_of_forall
    intro w
    exact or_iff_not_imp_left.mpr fun h => interior_subset (not_not.mp h)
  have bij := meridian_criterion (Outside T.body) T.body isOpen_interior.isClosed_compl
    T.closed cov T.seam T.π (T.disks f) T.rims z (kill _)
  exact move_basepoint _ _ x (PathConnectedSpace.somePath _ x) bij

/-- Existence and universality for the actual fundamental groups. Neither
a tubular neighbourhood nor a nullhomotopy of a meridian is a hypothesis. -/
theorem exterior_inclusion :
    Nonempty (Tube f) ∧ ∀ (T : Tube f) (x : Outside T.body),
      Function.Bijective (FundamentalGroup.map (Sum.inclusion (Outside T.body)) x) :=
  ⟨External.closed_tubular_neighbourhood f hf,of_dual f hf d hd s t meet single reg⟩

end
end SurfaceConcordance.Exterior
