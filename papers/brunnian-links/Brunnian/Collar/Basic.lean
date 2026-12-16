module

public import Brunnian.Geometry.Ambient
public import Brunnian.Bing.Frame

/-!
# Smooth collars with ordinary product coordinates

This is the usual closed collar form of the collar theorem. Relative
closedness refers to the original manifold and is needed when the
boundary is noncompact. There is no compression or product marking in
the input.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function

def collarDomain (X : Four) := Times ×ˢ bd4 X.pts

/-- An embedding of [0,1] × ∂X with inverse on the image. The full image
is relatively closed and the half-open collar is relatively open. -/
structure SmoothCollar (X : Four) where
  c : ℝ × V → V
  k : V → ℝ × V
  maps : MapsTo c (collarDomain X) X.pts
  smooth : SmoothOn c (collarDomain X)
  back : SmoothOn k (c '' collarDomain X)
  left : LeftInvOn k c (collarDomain X)
  zero : ∀ x ∈ bd4 X.pts, c (0,x) = x
  closed : ∃ Q : Region, IsClosed Q ∧ c '' collarDomain X = X.pts ∩ Q
  opened : ∃ U : Region, IsOpen U ∧
    c '' (Ico (0 : ℝ) 1 ×ˢ bd4 X.pts) = X.pts ∩ U

/-- Smooth collar existence, including the noncompact case. See Hirsch,
*Differential Topology*, chapter 4 §6, Theorem 6.1. -/
def SmoothCollars : Prop := ∀ X : Four, Nonempty (SmoothCollar X)

namespace SmoothCollar

variable {X : Four} (d : SmoothCollar X) {x : V}

def strip : Region := d.c '' collarDomain X
def ht (x : V) := (d.k x).1
def foot (x : V) := (d.k x).2

theorem sub : d.strip ⊆ X.pts := d.maps.image_subset

theorem face : bd4 X.pts ⊆ d.strip :=
  fun x hx => ⟨(0,x),⟨left_mem_Icc.mpr zero_le_one,hx⟩,d.zero x hx⟩

theorem coords (hx : x ∈ d.strip) : d.k x ∈ collarDomain X := by
  obtain ⟨z,hz,rfl⟩ := hx
  rwa [d.left hz]

theorem right (hx : x ∈ d.strip) : d.c (d.ht x,d.foot x) = x := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact congrArg d.c (d.left hz)

theorem on_face (hx : x ∈ bd4 X.pts) : d.k x = (0,x) :=
  (congrArg d.k (d.zero x hx).symm).trans (d.left ⟨left_mem_Icc.mpr zero_le_one,hx⟩)

theorem at_height {s : ℝ} (hs : s ∈ Times) (hx : x ∈ bd4 X.pts) :
    d.ht (d.c (s,x)) = s ∧ d.foot (d.c (s,x)) = x := by
  simp [ht,foot,d.left (show (s,x) ∈ collarDomain X from ⟨hs,hx⟩)]

theorem interior_iff (hx : x ∈ d.strip) : x ∈ int4 X.pts ↔ 0 < d.ht x := by
  constructor
  · intro a
    refine lt_of_le_of_ne (d.coords hx).1.1 fun e => ?_
    have p := d.right hx
    rw [← e,d.zero (d.foot x) (d.coords hx).2] at p
    have k : d.foot x ∈ bd4 X.pts := (d.coords hx).2
    rw [p] at k
    exact k.2 a
  · intro a
    by_contra h
    have e := congrArg Prod.fst (d.on_face ⟨d.sub hx,h⟩)
    exact a.ne' e

theorem off_inside (hx : x ∈ X.pts) (h : x ∉ d.strip) : x ∈ int4 X.pts :=
  by_contra fun a => h (d.face ⟨hx,a⟩)

theorem smooth_ht : SmoothOn d.ht d.strip :=
  (SmoothOn.of_contDiff contDiff_fst).comp d.back (mapsTo_univ _ _)

theorem smooth_foot : SmoothOn d.foot d.strip :=
  (SmoothOn.of_contDiff contDiff_snd).comp d.back (mapsTo_univ _ _)

/-- Every point is either locally inside the closed strip or locally
outside the part below height 3/4. -/
theorem patches (hx : x ∈ X.pts) :
    ∃ U : Region, IsOpen U ∧ x ∈ U ∧
      (X.pts ∩ U ⊆ d.strip ∨ ∀ y ∈ X.pts ∩ U, y ∈ d.strip → 3/4 ≤ d.ht y) := by
  obtain ⟨Q,hq,eq⟩ := d.closed
  by_cases a : x ∈ d.strip
  · by_cases h : d.ht x < 1
    · obtain ⟨U,hu,e⟩ := d.opened
      have b : x ∈ X.pts ∩ U :=
        e.le ⟨(d.ht x,d.foot x),⟨⟨(d.coords a).1.1,h⟩,(d.coords a).2⟩,d.right a⟩
      exact ⟨U,hu,b.2,Or.inl (e.ge.trans (image_mono
        (fun _ k => ⟨⟨k.1.1,k.1.2.le⟩,k.2⟩)))⟩
    obtain ⟨U,hu,e⟩ := continuousOn_iff'.mp d.smooth_ht.continuousOn
      (Ioi (3/4)) isOpen_Ioi
    have k : x ∈ U := (e.le ⟨show 3/4 < d.ht x by linarith,a⟩).1
    exact ⟨U,hu,k,Or.inr fun y hy g =>
      le_of_lt (show 3/4 < d.ht y from (e.ge ⟨hy.2,g⟩).1)⟩
  exact ⟨Qᶜ,hq.isOpen_compl,fun b => a (eq.ge ⟨hx,b⟩),Or.inr fun _ h k =>
    (h.2 (eq.le k).2).elim⟩

/-- A compact subset of the interior stays uniformly above height zero
where it meets the collar. -/
theorem avoid {C : Region} (c : IsCompact C) (s : C ⊆ int4 X.pts) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ x ∈ C ∩ d.strip, a ≤ d.ht x := by
  obtain ⟨Q,hq,e⟩ := d.closed
  have cc : IsCompact (C ∩ d.strip) := by
    rw [strip,e,← inter_assoc,inter_eq_self_of_subset_left (s.trans inside_subset)]
    exact c.inter_right hq
  by_cases h : (C ∩ d.strip).Nonempty
  · obtain ⟨y,hy,u⟩ := cc.exists_isMinOn h (d.smooth_ht.continuousOn.mono inter_subset_right)
    exact ⟨d.ht y,(d.interior_iff hy.2).mp (s hy.1),(d.coords hy.2).1.2,fun _ k => u k⟩
  exact ⟨1,zero_lt_one,le_rfl,fun _ k => (h ⟨_,k⟩).elim⟩

end SmoothCollar
end Brunnian
