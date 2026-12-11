import SurfaceConcordance.BandParity
import SurfaceConcordance.BandEmbedding
import SurfaceConcordance.GenericTracks

/-! Extend the radial-circle move by the original embedding on the
entire complementary surface. The normal and collar coordinates here
range over open lines, with the original boundary at u=1. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

/-- Coordinates of a tubular neighbourhood, with the two ambient
normal directions and the actual overlap with the original surface. -/
structure Patch (f : C(S,X)) where
  j : C(Cylinder,S)
  op : IsOpenEmbedding j
  P : C(Chart,X)
  fibers : ∀ y z, P y = P z ↔ z = y ∨ z = deck y
  initial : ∀ y : Cylinder, f (j y) = P (y.1,y.2,1,0)
  clean : ∀ z, f z ∈ range P → z ∈ range j

namespace Patch
variable (B : Patch f)

def model (t : I) (y : Cylinder) : Chart :=
  liftMove cutoff 1 1 (collaredTime t) y

theorem model_initial (y : Cylinder) : model 0 y = (y.1,y.2,1,0) := by
  rw [model,collaredTime_initial (by norm_num),liftMove_initial]

def move (z : S × I) : X :=
  if h : z.1 ∈ range B.j then B.P (model z.2 h.choose) else f z.1

theorem on_patch (y : Cylinder) (t : I) :
    B.move (B.j y,t) = B.P (model t y) := by
  have h := mem_range_self (f:=B.j) y
  simp only [move,dite_eq_left h,B.op.injective h.choose_spec]

theorem outside (z : S) (t : I) (h : z ∉ range B.j) : B.move (z,t) = f z := by
  simp only [move,dite_eq_right h]

def active : Set S := B.j '' (univ ×ˢ Icc (-2:ℝ) 2)

theorem active_compact : IsCompact B.active :=
  (isCompact_univ.prod isCompact_Icc).image B.j.continuous

theorem stationary (z : S) (t : I) (h : z ∉ B.active) : B.move (z,t) = f z := by
  by_cases hz : z ∈ range B.j
  · obtain ⟨y,rfl⟩ := hz
    have hcut : 2 ≤ |y.2| := le_of_not_gt fun lt =>
      h ⟨y,⟨mem_univ _,abs_le.mp lt.le⟩,rfl⟩
    rw [B.on_patch,model,liftMove_stationary (cutoff_supported hcut),B.initial]
  exact B.outside z t hz

theorem at_zero (z : S) : B.move (z,0) = f z := by
  by_cases hz : z ∈ range B.j
  · obtain ⟨y,rfl⟩ := hz
    rw [B.on_patch,model_initial,B.initial]
  exact B.outside _ _ hz

theorem depends (z : S) (s t : I) (h : collaredTime s = collaredTime t) :
    B.move (z,s) = B.move (z,t) := by
  by_cases hz : z ∈ range B.j
  · obtain ⟨y,rfl⟩ := hz
    rw [B.on_patch,B.on_patch,model,model,h]
  rw [B.outside _ _ hz,B.outside _ _ hz]

def middle : I := ⟨1/2, by constructor <;> norm_num⟩
def site (x : UnitAddCircle) : S := B.j (x,0)
def point (x : UnitAddCircle) : S × I := (B.site x,middle)

theorem site_injective : Function.Injective B.site :=
  fun _ _ h => congrArg Prod.fst (B.op.injective h)

theorem core (x : UnitAddCircle) : B.move (B.point x) = B.P (center x) := by
  rw [point,site,B.on_patch]
  congr 1
  change liftMove cutoff 1 1 (collaredTime (1/2)) (x,0) = center x
  rw [collaredTime_middle (by norm_num) (by norm_num)]
  simp [liftMove,cutoff_at_zero,center]

theorem on_pair (x : UnitAddCircle) :
    B.site x ≠ B.site (x+half) ∧ B.move (B.point x) = B.move (B.point (x+half)) := by
  refine ⟨fun e => half_ne_zero (add_left_cancel ((B.site_injective e).symm.trans (add_zero _).symm)),?_⟩
  rw [B.core,B.core,B.fibers]
  right
  simp [deck,center]

theorem only_pair (fi : Function.Injective f) (z w : S) (t : I)
    (hne : z ≠ w) (eq : B.move (z,t) = B.move (w,t)) :
    ∃ x, (z,t) = B.point x ∧ (w,t) = B.point (x+half) := by
  by_cases hz : z ∈ range B.j
  · obtain ⟨y,rfl⟩ := hz
    rw [B.on_patch] at eq
    have hw : w ∈ range B.j := by
      by_contra no
      rw [B.outside _ _ no] at eq
      exact no (B.clean _ ⟨_,eq⟩)
    obtain ⟨q,rfl⟩ := hw
    rw [B.on_patch,B.fibers] at eq
    have h : (y,q) ∈ doublePairs cutoff 1 1 (collaredTime t) :=
      ⟨fun e => hne (congrArg B.j e),(project_eq _ _).mpr eq⟩
    obtain ⟨ht,hs,hq⟩ := (mem_doublePairs_iff cutoff_even cutoff_at_zero
      (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1) _ _ _).mp h
    have et : t = middle := Subtype.ext ((collaredTime_critical_iff _).mp ht)
    exact ⟨y.1,Prod.ext (congrArg B.j (Prod.ext rfl hs)) et,Prod.ext (congrArg B.j hq) et⟩
  rw [B.outside _ _ hz] at eq
  by_cases hw : w ∈ range B.j
  · obtain ⟨q,rfl⟩ := hw
    rw [B.on_patch] at eq
    exact (hz (B.clean _ ⟨_,eq.symm⟩)).elim
  rw [B.outside _ _ hw] at eq
  exact (hne (fi eq)).elim

theorem inj_slice (fi : Function.Injective f) {t : I} (ht : t ≠ middle) :
    Function.Injective (fun z => B.move (z,t)) := by
  intro z w h
  by_contra n
  obtain ⟨x,e,_⟩ := B.only_pair fi z w t n h
  exact ht (congrArg Prod.snd e)

end Patch
end SurfaceConcordance.Band

