import SurfaceConcordance.BandSixMotion

/-! A based homotopy of the slide, using the convex coordinate square.
The entire protected closed set stays fixed, not just the basepoint. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

def between (e : planar) (t : I) (x : Plane) := x + (t:ℝ) • (e x - x)

variable (a : OpenPartialHomeomorph N Model) (hb : block ⊆ a.target)
    {e : planar} (h : frozen e)

include h in
theorem between_off (t : I) : frozen (between e t) := by
  intro p hp
  simp [between,h _ hp]

include h in
theorem between_maps (t : I) : MapsTo (between e t) square square := by
  have cs : Convex ℝ square := (convex_Icc _ _).prod (convex_Icc _ _)
  exact fun _ hp => cs.add_smul_sub_mem hp (invariant h hp) t.property

def motionPath (a : OpenPartialHomeomorph N Model) (e : planar) (z : I × N) :=
  action a (between e z.1) z.2

theorem motion_start (e : planar) (p : N) : motionPath a e (0,p) = p := by
  by_cases hp : p ∈ a.source
  · simp [motionPath,action,spread,between,hp,a.left_inv hp]
  · exact if_neg hp

theorem motion_stop (e : planar) (p : N) : motionPath a e (1,p) = action a e p := by
  have he : between e 1 = e := by
    funext x
    simp [between]
  exact congrArg (fun u => action a u p) he

include hb h in
theorem motion_cont [T2Space N] : Continuous (motionPath a e) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hp : z.2 ∈ a.source
  · have ca : ContinuousAt (fun x : I × N => a x.2) z :=
      (a.continuousAt hp).comp continuousAt_snd
    have co : ContinuousAt (fun x : I × N => spread (between e x.1) (a x.2)) z :=
      ca.fst.prodMk (ca.snd.add ((continuous_subtype_val.comp continuous_fst).continuousAt.smul
        ((e.continuous.continuousAt.comp ca.snd).sub ca.snd)))
    apply ((a.continuousAt_symm (remains a hb (between_off h z.1) (between_maps h z.1) hp)).comp
      (f:=fun x : I × N => spread (between e x.1) (a x.2)) co).congr
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (a.open_source.mem_nhds hp)]
      with y hy using (if_pos hy).symm
  · have cl := (block_compact.image_of_continuousOn (a.continuousOn_symm.mono hb)).isClosed
    have out : z.2 ∉ a.symm '' block := by
      rintro ⟨m,hm,hm'⟩
      exact hp (hm' ▸ a.map_target (hb hm))
    apply continuousAt_snd.congr
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (cl.isOpen_compl.mem_nhds out)]
      with y hy using (off a (between_off h y.1) hy).symm

end SurfaceConcordance.GraphBuild.Separation

