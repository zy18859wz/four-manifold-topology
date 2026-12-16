module

public import Brunnian.Collar.Height
public import Brunnian.Collar.Push

/-!
# Compressing a collar

The height profile is used in the product coordinates, with the map
equal to the identity outside the collar. We verify both directions of
the embedding and identify the exact remaining compact-height strip.
-/

@[expose] public section
noncomputable section
namespace Brunnian.SmoothCollar

open Set Function
open scoped ContDiff

variable {X : Four} (d : SmoothCollar X) (p : Profile) {x : V}

def core (x : V) := d.push x (p.f (d.ht x))
def undo (x : V) := d.push x (p.g (d.ht x))

theorem core_on {s : ℝ} (hs : s ∈ Times) (hx : x ∈ bd4 X.pts) :
    d.core p (d.c (s,x)) = d.c (p.f s,x) := by
  rw [core,(d.at_height hs hx).1,d.push_c ⟨hs,hx⟩]

theorem core_zero (hx : x ∈ bd4 X.pts) : d.core p x = d.c (p.f 0,x) :=
  (congrArg (d.core p) (d.zero x hx).symm).trans (d.core_on p (left_mem_Icc.mpr zero_le_one) hx)

theorem core_off (h : x ∉ d.strip) : d.core p x = x := d.push_off h _

theorem core_strip (hx : x ∈ d.strip) : d.core p x ∈ d.strip :=
  d.push_mem hx (p.maps (d.coords hx).1)

theorem core_ht (hx : x ∈ d.strip) :
    d.ht (d.core p x) = p.f (d.ht x) ∧ d.foot (d.core p x) = d.foot x :=
  d.push_coords hx (p.maps (d.coords hx).1)

theorem core_in : MapsTo (d.core p) X.pts (int4 X.pts) := by
  intro z hz
  by_cases h : z ∈ d.strip
  · apply (d.interior_iff (d.core_strip p h)).mpr
    rw [(d.core_ht p h).1]
    exact p.pos (d.coords h).1
  rw [d.core_off p h]
  exact d.off_inside hz h

theorem undo_core : LeftInverse (d.undo p) (d.core p) := by
  intro z
  by_cases h : z ∈ d.strip
  · rw [undo,d.push_on (d.core_strip p h),(d.core_ht p h).1,(d.core_ht p h).2,p.left]
    exact d.right h
  rw [d.core_off p h,undo,d.push_off h]

theorem core_smooth : SmoothOn (d.core p) X.pts := by
  have hf := d.smooth_height (SmoothOn.id X.pts)
  exact d.smooth_push (.id _) (fun _ h => h)
    ((SmoothOn.of_contDiff p.smooth).comp hf (mapsTo_univ _ _))
    (fun _ h => p.maps (d.coords h.2).1) (fun _ _ he => p.top _ he)

theorem undo_smooth : SmoothOn (d.undo p) (d.core p '' X.pts) := by
  have hg := d.smooth_height (SmoothOn.id (d.core p '' X.pts))
  refine d.smooth_push (.id _) (fun _ h => inside_subset ((d.core_in p).image_subset h))
    ((SmoothOn.of_contDiff p.inverse).comp hg (mapsTo_univ _ _)) ?_
    (fun _ _ he => p.inv_top he)
  rintro _ ⟨⟨z,hz,rfl⟩,k⟩
  have h : z ∈ d.strip := by
    by_contra a
    exact a (d.core_off p a ▸ (show d.core p z ∈ d.strip from k))
  change p.g (d.ht (d.core p z)) ∈ Times
  rw [(d.core_ht p h).1,p.left]
  exact (d.coords h).1

theorem embedding : IsEmb (d.core p) X.pts (int4 X.pts) :=
  ⟨d.core_in p,d.core_smooth p,d.undo p,fun _ _ => d.undo_core p _,d.undo_smooth p⟩

theorem relative {C : Region} (c : IsCompact C) (s : C ⊆ int4 X.pts) :
    ∃ p : Profile, EqOn (d.core p) id C := by
  obtain ⟨a,ha,le,h⟩ := d.avoid c s
  obtain ⟨p,f⟩ := Profile.exists_small ha le
  refine ⟨p,fun x hx => ?_⟩
  by_cases k : x ∈ d.strip
  · exact (congrArg (d.push x) (f (h x ⟨hx,k⟩))).trans (d.push_same x)
  exact d.core_off p k

def short (a : ℝ) := d.c '' (Icc (0:ℝ) a ×ˢ bd4 X.pts)

theorem short_domain {a : ℝ} (ha : a ≤ 1) :
    (Icc (0:ℝ) a ×ˢ bd4 X.pts) ⊆ collarDomain X :=
  fun _ h => ⟨⟨h.1.1,h.1.2.trans ha⟩,h.2⟩

theorem short_iff {a : ℝ} (ha : a ≤ 1) :
    x ∈ d.short a ↔ x ∈ d.strip ∧ d.ht x ≤ a := by
  constructor
  · rintro ⟨⟨s,z⟩,h,rfl⟩
    have m := short_domain (X := X) ha h
    exact ⟨mem_image_of_mem _ m,((d.at_height m.1 h.2).1).trans_le h.1.2⟩
  · exact fun h => ⟨(d.ht x,d.foot x),⟨⟨(d.coords h.1).1.1,h.2⟩,(d.coords h.1).2⟩,d.right h.1⟩

theorem shell : d.short (p.f 0) = X.pts \ d.core p '' int4 X.pts := by
  have h := (p.maps (left_mem_Icc.mpr zero_le_one)).2
  ext z
  rw [d.short_iff h]
  constructor
  · rintro ⟨hz,u⟩
    refine ⟨d.sub hz,?_⟩
    rintro ⟨x,hx,rfl⟩
    have a : x ∈ d.strip := by
      by_contra k
      exact k (d.core_off p k ▸ hz)
    rw [(d.core_ht p a).1] at u
    exact (p.mono ((d.interior_iff a).mp hx)).not_ge u
  · intro hz
    have a : z ∈ d.strip := by
      by_contra k
      exact hz.2 ⟨z,d.off_inside hz.1 k,d.core_off p k⟩
    refine ⟨a,le_of_not_gt fun u => ?_⟩
    obtain ⟨s,hs,pos,e⟩ := p.range (d.coords a).1 u
    have b : d.foot z ∈ bd4 X.pts := (d.coords a).2
    have m : d.c (s,d.foot z) ∈ d.strip := mem_image_of_mem _ ⟨hs,b⟩
    refine hz.2 ⟨_,(d.interior_iff m).mpr ?_,?_⟩
    · rw [(d.at_height hs b).1]; exact pos
    rw [d.core_on p hs b,e]
    exact d.right a

end Brunnian.SmoothCollar
