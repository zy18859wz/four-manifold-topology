module

public import Brunnian.Bing.Bridge
public import Brunnian.Geometry.Pasting

/-!
# Joining three product cylinders

The central cylinder has heights from −1 to 1. Translating copies by
two units in opposite directions gives a longer cylinder with precisely
the original end faces as overlaps. This models the topology of attaching
a 1-handle to two different 3-balls.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Real KnotUnits KnotUnits.Stereo
open scoped ContDiff

namespace Cylinder

def height (a b : ℝ) (y : V) := panel (a*y 2 + b) y
def next (s : ℝ) := height 1 (2*s)
def side (s : ℝ) : Region := next s '' bar
def long : Region := bar ∪ side 1 ∪ side (-1)

theorem at_panel (a b t : ℝ) (p : V) :
    height a b (panel t p) = panel (a*t+b) p := rfl

theorem next_panel (s t : ℝ) (p : V) : next s (panel t p) = panel (t+2*s) p := by
  rw [next,at_panel,one_mul]

theorem smooth_height (a b : ℝ) : ContDiff ℝ ∞ (height a b) := by
  apply smooth_code <;> fun_prop

theorem next_diff (s : ℝ) : IsDiff (next s) bar (side s) := by
  apply IsEmb.onto_image (Y := univ)
  refine ⟨mapsTo_univ _ _,.of_contDiff (smooth_height _ _),next (-s),?_,
    .of_contDiff (smooth_height _ _)⟩
  rintro _ ⟨t,_,p,_,rfl⟩
  rw [next_panel,next_panel,show t+2*s+2*(-s) = t by ring]

theorem compact_side (s : ℝ) : IsCompact (side s) :=
  compact_bar.image_of_continuousOn (next_diff s).smooth.continuousOn

theorem end_panel (s : ℝ) (p : V) : next s (panel (-s) p) = panel s p := by
  rw [next_panel,show -s + 2*s = s by ring]

theorem overlap {s : ℝ} (hs : s^2 = 1) : bar ∩ side s = panel s '' disk 2 := by
  ext y
  constructor
  · rintro ⟨⟨t,ht,p,hp,rfl⟩,_,⟨u,hu,q,_,rfl⟩,he⟩
    rw [next_panel] at he
    have e : u+2*s = t := congrFun he 2
    have t' : t = s := by
      rcases sq_eq_one_iff.mp hs with rfl|rfl <;> linarith [ht.1,ht.2,hu.1,hu.2]
    exact ⟨p,hp,by rw [t']⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨panel_maps hs hp,_,panel_maps (s := -s) (by rw [neg_sq,hs]) hp,end_panel s p⟩

theorem apart : Disjoint (side 1) (side (-1)) := by
  apply disjoint_left.mpr
  rintro _ ⟨_,⟨t,ht,p,_,rfl⟩,rfl⟩ ⟨_,⟨u,hu,q,_,rfl⟩,he⟩
  rw [next_panel,next_panel] at he
  have e : u+2*(-1) = t+2*1 := congrFun he 2
  linarith [ht.1,hu.2]

theorem side_image (s : ℝ) {t : ℝ} (ht : t-2*s ∈ Icc (-1:ℝ) 1)
    {x : V} (hx : x ∈ disk 2) : panel t x ∈ side s := by
  exact ⟨panel (t-2*s) x,⟨_,ht,_,hx,rfl⟩,by rw [next_panel,sub_add_cancel]⟩

theorem long_iff {x : V} : x ∈ long ↔
    ∃ t ∈ Icc (-3:ℝ) 3, ∃ p ∈ disk 2, panel t p = x := by
  constructor
  · rintro ((⟨t,ht,p,hp,rfl⟩ | ⟨_,⟨t,ht,p,hp,rfl⟩,rfl⟩) | ⟨_,⟨t,ht,p,hp,rfl⟩,rfl⟩)
    · exact ⟨t,⟨by linarith [ht.1],by linarith [ht.2]⟩,p,hp,rfl⟩
    · rw [next_panel]
      exact ⟨_,⟨by linarith [ht.1],by linarith [ht.2]⟩,p,hp,rfl⟩
    · rw [next_panel]
      exact ⟨_,⟨by linarith [ht.1],by linarith [ht.2]⟩,p,hp,rfl⟩
  · rintro ⟨t,ht,p,hp,rfl⟩
    by_cases h : 1 ≤ t
    · exact Or.inl (Or.inr (side_image 1 ⟨by linarith,by linarith [ht.2]⟩ hp))
    by_cases h' : -1 ≤ t
    · exact Or.inl (Or.inl ⟨_,⟨h',le_of_not_ge h⟩,_,hp,rfl⟩)
    · exact Or.inr (side_image (-1) ⟨by linarith [ht.1],by linarith⟩ hp)

theorem triple : IsDiff (height 3 0) bar long := by
  refine ⟨⟨?_,.of_contDiff (smooth_height _ _),height (1/3) 0,?_,
    .of_contDiff (smooth_height _ _)⟩,?_⟩
  · rintro _ ⟨t,ht,p,hp,rfl⟩
    rw [at_panel,long_iff]
    exact ⟨_,⟨by linarith [ht.1],by linarith [ht.2]⟩,p,hp,rfl⟩
  · rintro _ ⟨t,ht,p,hp,rfl⟩
    rw [at_panel,at_panel,show (1/3:ℝ)*(3*t+0)+0 = t by ring]
  · intro y hy
    obtain ⟨t,ht,p,hp,rfl⟩ := long_iff.mp hy
    refine ⟨panel (t/3) p,⟨t/3,⟨by linarith [ht.1],by linarith [ht.2]⟩,p,hp,rfl⟩,?_⟩
    rw [at_panel,show (3:ℝ)*(t/3)+0 = t by ring]

end Cylinder
end Brunnian.Bing
