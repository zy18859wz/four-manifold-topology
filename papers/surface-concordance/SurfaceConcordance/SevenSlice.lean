import SurfaceConcordance.SevenWidth
import SurfaceConcordance.BandSixHomotopy

/-! Restrict the neat three-dimensional extension germ to its central
plane. The width direction is tangent to the boundary face. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Band Geometric Filter Topology Set
open scoped ContDiff Manifold
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def slab : Set (Plane × ℝ) := (angular ⁻¹' strip) ×ˢ univ

theorem slab_frontier (x : Plane) (s : ℝ) :
    (x,s) ∈ frontier slab ↔ angular x ∈ frontier strip := by
  have h : angular ⁻¹' strip = (univ : Set ℝ) ×ˢ Icc (-1:ℝ) 1 := rfl
  simp [slab,h,frontier_prod_eq,frontier_Icc (by norm_num : (-1:ℝ) ≤ 1),strip_frontier,angular]

/-- A defining function vanishes along a germ of the entire width line
through each boundary point. Strict negativity would make it interior. -/
theorem slab_face_zero {F : Plane × ℝ → ℝ} {x : Plane} (hx : angular x ∈ strip)
    (bd : angular x ∈ frontier strip)
    (cont : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ContinuousAt F z)
    (side : ∀ᶠ z in 𝓝 (x,(0:ℝ)), z ∈ slab ↔ F z ≤ 0) :
    (fun s : ℝ => F (x,s)) =ᶠ[𝓝 0] (fun _ => 0) := by
  have l : Tendsto (fun s : ℝ => (x,s)) (𝓝 0) (𝓝 (x,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [l.eventually cont,l.eventually side.eventually_nhds] with s hc hs
  have mem : (x,s) ∈ slab := ⟨hx,mem_univ _⟩
  refine le_antisymm (hs.self_of_nhds.mp mem) (le_of_not_gt fun h => ?_)
  have e : ∀ᶠ y in 𝓝 (x,s), F y < 0 := hc.eventually (gt_mem_nhds h)
  apply ((slab_frontier x s).mpr bd).2
  exact mem_interior_iff_mem_nhds.mpr (show ∀ᶠ y in 𝓝 (x,s), y ∈ slab from
    (hs.and e).mono fun _ hy => hy.1.mpr hy.2.le)

/-- If the derivative vanishes in the width direction, its restriction
to the central plane detects every nonzero differential. -/
theorem slab_slice_rank {F : Plane × ℝ → ℝ} {x : Plane}
    (zero : (fun s : ℝ => F (x,s)) =ᶠ[𝓝 0] (fun _ => 0))
    (rank : fderiv ℝ F (x,(0:ℝ)) ≠ 0) :
    fderiv ℝ (fun y => F (y,0)) x ≠ 0 := by
  have d : DifferentiableAt ℝ F (x,(0:ℝ)) :=
    of_not_not (fun bad => rank (fderiv_zero_of_not_differentiableAt bad))
  have vert := d.hasFDerivAt.comp (0:ℝ) ((hasFDerivAt_const x (0:ℝ) (𝕜:=ℝ)).prodMk
    (hasFDerivAt_id (𝕜:=ℝ) (0:ℝ)))
  have hor := d.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk
    (hasFDerivAt_const (0:ℝ) x (𝕜:=ℝ)))
  have z : fderiv ℝ (fun s : ℝ => F (x,s)) 0 = 0 :=
    (zero.fderiv_eq (𝕜:=ℝ)).trans (hasFDerivAt_const (0:ℝ) (0:ℝ) (𝕜:=ℝ)).fderiv
  intro e
  apply rank
  apply ContinuousLinearMap.ext
  rintro ⟨v,t⟩
  have a : fderiv ℝ F (x,(0:ℝ)) (v,0) = 0 :=
    DFunLike.congr_fun (hor.fderiv.symm.trans e) v
  have b : fderiv ℝ F (x,(0:ℝ)) (0,t) = 0 :=
    DFunLike.congr_fun (vert.fderiv.symm.trans z) t
  rw [show ((v,t) : Plane × ℝ) = (v,0) + (0,t) by simp,map_add,a,b,zero_add]
  rfl

theorem neat_slice {X : Type} [TopologicalSpace X] [ChartedSpace (Euc 3) X]
    [IsManifold (𝓡 3) ∞ X] {T : Set X} {b : Cylinder → X} {P : Plane × ℝ → X}
    {x : Plane} (hx : angular x ∈ strip)
    (eq : ∀ y, angular y ∈ strip → P (y,0) = b (angular y))
    (h : NeatAt 3 id slab P T (x,0)) :
    NeatAt 3 angular strip b T x := by
  obtain ⟨g,ge,gs,gi,tr⟩ := h
  let j : Plane →L[ℝ] Plane × ℝ := (ContinuousLinearMap.id ℝ Plane).prod 0
  have sm : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,Plane × ℝ) ∞ j := j.contDiff.contMDiff
  have tj : Tendsto j (𝓝 x) (𝓝 (x,(0:ℝ))) := j.continuous.continuousAt
  refine ⟨g ∘ j,?_,?_,?_,?_⟩
  · have tw : Tendsto j (𝓝[angular ⁻¹' strip] x) (𝓝[id ⁻¹' slab] (x,(0:ℝ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within j
        (tj.mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono
          fun _ hy => ⟨hy,mem_univ _⟩)
    filter_upwards [tw.eventually ge,eventually_mem_nhdsWithin] with y he hy
    exact he.trans (eq _ hy)
  · exact (tj.eventually gs).mono fun y hy => hy.comp y (sm y)
  · rw [mfderiv_comp x (gs.self_of_nhds.mdifferentiableAt (by simp))
      (sm.mdifferentiable (by simp) x),mfderiv_eq_fderiv,j.hasFDerivAt.fderiv]
    exact gi.comp (show Function.Injective j from fun _ _ e => congrArg Prod.fst e)
  · intro bd
    obtain ⟨a,sa,cut,side,rank⟩ := tr ((slab_frontier x 0).mpr bd)
    refine ⟨a,sa,cut,?_,?_⟩
    · exact (tj.eventually side).mono fun _ h => ⟨fun hy => h.mp ⟨hy,mem_univ _⟩,
        fun hy => (h.mpr hy).1⟩
    · have cont : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ContinuousAt (a ∘ g) z := by
        filter_upwards [gs,gs.self_of_nhds.continuousAt.eventually sa] with y yg ya
        exact ya.continuousAt.comp yg.continuousAt
      exact slab_slice_rank (slab_face_zero hx bd cont side) rank

end SurfaceConcordance.GraphBuild.Cyclic
