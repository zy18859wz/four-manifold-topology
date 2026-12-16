module

public import Brunnian.Collar.Coordinates
public import Brunnian.Collar.Flow
public import Brunnian.Marked.Permutation
public import Brunnian.Partner.Collar

/-!
# From a smooth collar to the marked product collar

The disk isotopy is applied to one positively scaled affine ball in
dimension three, relative to the exterior sphere. Both parametrizations
of the resulting collar are verified.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Partner

namespace SmoothCollar

open Marked

def oneBall (t : Chart) : Layout Unit :=
  ⟨fun _ => t,fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩

theorem move_annulus (motion : OrderedBalls) {c r : ℝ} (hr : 0 < r)
    (h : |c| + r < 1) :
    ∃ f, IsDiff f (handle \ fiberBall c r '' int4 handle) annulus ∧
      EqOn f id seam ∧ EqOn (f ∘ fiberBall c r) (dilate (1/2)) handle := by
  let L := oneBall (axial c r hr h)
  let M := oneBall (axial 0 (1/2) (by norm_num) (by norm_num))
  obtain ⟨f,hf,e,m⟩ := move_holes motion L M (Equiv.refl Unit)
  have a : L.holes () = fiberBall c r := axial_tube c r hr h
  have b : M.holes () = dilate (1/2) := axial_tube 0 (1/2) (by norm_num) (by norm_num)
  have q : EqOn (f ∘ fiberBall c r) (dilate (1/2)) handle := by
    rw [← a,← b]; exact m ()
  refine ⟨f,hf.sdiff ?_ ?_,e,q⟩
  · rw [← a]; exact (image_mono inside_subset).trans (L.tubes.maps ()).image_subset
  rw [← image_comp]
  exact image_congr (q.mono inside_subset)

variable {A : Four} {μ : V → V}

/-- The input collar is unmarked. The new outer parametrization is
exactly the inverse of the chosen marking. No compactness assertion
about A is needed. -/
theorem product (d : SmoothCollar A) (motion : OrderedBalls)
    (m : Marking A μ) {c r : ℝ} (hr : 0 < r) (h : |c| + r < 1)
    {C : Region} (cc : IsCompact C) (s : C ⊆ int4 A.pts) :
    ∃ D : ProductCollar A (fiberBall c r) μ, EqOn D.core.f id C ∧ EqOn (μ ∘ D.shell) id seam := by
  obtain ⟨f,hf,e,q⟩ := move_annulus motion hr h
  obtain ⟨p,fixed⟩ := d.relative cc s
  obtain ⟨l,hl,left,right⟩ := m.inverse_exists
  have hd := (d.place_diff p.positive (p.maps (left_mem_Icc.mpr zero_le_one)).2 hl).comp hf
  rw [d.shell p] at hd
  let g := d.place (p.f 0) l ∘ f
  have outer : EqOn g l seam := fun _ a =>
    (congrArg (d.place (p.f 0) l) (e a)).trans (d.place_outer (p.f 0) hl a)
  let j := Emb.ofMap A A (emb_region (d.embedding p))
  refine ⟨⟨j,g,d.core_in p,d.core_homotopic p,emb_target hd.toIsEmb sdiff_subset,
    hd.image,(image_congr outer).trans hl.image,?_⟩,fixed,
    fun _ a => (congrArg μ (outer a)).trans (right a)⟩
  intro x hx
  have k := q (standard_shapes.handleFace.ge (m.maps hx)).1
  exact (d.core_zero p hx).trans ((d.place_inner (p.f 0) m left hx).symm.trans
    (congrArg (d.place (p.f 0) l) k.symm))

end SmoothCollar

theorem standard_product_collar (s : SmoothCollars) (m : Marked.OrderedBalls) :
    ProductCollarTheorem := by
  intro A μ _ h c r hr b C cc ci
  obtain ⟨d⟩ := s A
  obtain ⟨D,e,_⟩ := d.product m h hr b cc ci
  exact ⟨D,e⟩

end Brunnian
