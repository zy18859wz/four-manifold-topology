module

public import Brunnian.Bicollar.Coordinates
public import Brunnian.Background.Derivative
public import Brunnian.Basis.Morse

/-!
# Flattening a spanning disk

The parametrized disk theorem identifies the given closed disk with the
flat disk in a stereographic chart. A coorienting function pulls back to
a smooth function with nonzero differential, even at the rim.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bicollar

open Set Function Filter Topology SphericalCharts
open scoped ContDiff

theorem three_four : plane 3 ⊆ plane 4 := fun _ h j hj => h j (by omega)

structure Chart (b : V → V) where
  U : Region
  opened : IsOpen U
  f : V → V
  diff : IsDiff f (plane 4) (sphere 4 ∩ U)
  on_disk : EqOn f b (Brunnian.disk 3)

variable {b : V → V} {F : V → ℝ}

theorem flatten (D : Disks.Parametrized) (hb : IsEmb b (disk 3) (sphere 4)) :
    Nonempty (Chart b) := by
  have u := chart (4 : Fin 10) (a := 1) (by norm_num)
  obtain ⟨j,hj,_,_⟩ := u.inverse_exists
  have hw : IsDiff j (plane 4) (sphere 4 ∩ patch 4 1) := hj
  have he : IsEmb j (disk 3) (sphere 4) :=
    hw.toIsEmb.restrict (fun _ hx => three_four hx.1)
      (fun _ hx => (hw.maps (three_four hx.1)).1)
  obtain ⟨S,hS,c⟩ := sphere_body (n := 4) (by decide) (by decide)
  have l := Disks.lower (X := S) (k := 3) D (by decide) (by decide)
    (a := fun _ : Unit => j) (b := fun _ => b)
  rw [Body.int_eq_of_closed c,hS] at l
  obtain ⟨C,_,_,H,p⟩ := l (Disks.system_one he) (Disks.system_one hb)
  obtain ⟨U,ho,h⟩ := Morse.restrict_source (H.diff sdiff_subset) (patch_open 4 1)
  exact ⟨U,ho,H.last ∘ j,h.comp hw,p ()⟩

namespace Chart
variable (w : Chart b)

def coord (x : V) := w.f (proj 4 x)

theorem coord_eq {x : V} (h : x ∈ plane 4) : w.coord x = w.f x := by
  rw [coord,fixed h]

theorem smooth : ContDiff ℝ ∞ w.coord := by
  have h : SmoothOn w.coord univ :=
    w.diff.smooth.comp (.of_contDiff (proj 4).contDiff) (fun _ _ => mem 4 _)
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨U,o,hu,g,hg,e⟩ := h x trivial
  exact (hg.contDiffAt (o.mem_nhds hu)).congr_of_eventuallyEq (by
    filter_upwards [o.mem_nhds hu] with y hy using e ⟨trivial,hy⟩)

include w in
theorem regular (hF : Bing.Coorients F (b '' disk 3)) {x : V} (hx : x ∈ disk 3) :
    ∃ v, fderiv ℝ (F ∘ w.coord) x v = 1 := by
  have q := three_four hx.1
  obtain ⟨γ,z,s,m,d⟩ := hF.regular (w.f x) ⟨x,hx,(w.on_disk hx).symm⟩
  obtain ⟨k,hk,l,r⟩ := w.diff.inverse_exists
  have a : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ sphere 4 ∩ w.U := by
    have he : γ 0 ∈ w.U := z.symm ▸ (w.diff.maps q).2
    filter_upwards [s.continuous.continuousAt.preimage_mem_nhds (w.opened.mem_nhds he)] with t ht
    exact ⟨m t,ht⟩
  obtain ⟨L,_,hL⟩ := hk.smooth.differential
  have c := (s.differentiable (by simp) 0).hasDerivAt
  have dk := hL _ (w.diff.maps q) γ z c a
  have dh := ((hF.smooth.comp w.smooth).differentiable (by simp) ((k ∘ γ) 0)).hasFDerivAt
  have p := (dh.comp_hasDerivAt 0 dk).congr_of_eventuallyEq
    (show F ∘ γ =ᶠ[𝓝 0] (F ∘ w.coord) ∘ (k ∘ γ) by
      filter_upwards [a] with t ht
      simp only [comp_apply,coord_eq w (hk.maps ht),r ht])
  have e : (k ∘ γ) 0 = x := by rw [comp_apply,z,l q]
  exact ⟨_,by rw [← e]; exact p.unique d⟩

end Chart
end Brunnian.Bicollar
