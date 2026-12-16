module

public import Brunnian.Geometry.PuncturedSphere
public import Brunnian.Partner.DiskEdges
public import Brunnian.Geometry.Ambient

/-!
# Coning a homeomorphism of a coordinate sphere

Continuity at the vertex follows by descending the continuous map
on the compact product of the sphere with a closed interval.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Topology SphericalCharts

theorem TopIso.of_compact {X Y : Region} {f : V → V} (cx : IsCompact X)
    (cf : ContinuousOn f X) (m : MapsTo f X Y) (i : InjOn f X) (s : SurjOn f X Y) :
    TopIso f X Y := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp cx
  let p : X → Y := m.restrict f X Y
  have c : Continuous p := cf.domRestrict.subtype_mk _
  have q : IsQuotientMap p := c.isClosedMap.isQuotientMap c (by
    intro y
    obtain ⟨x,hx,e⟩ := s y.property
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩)
  have l := i.leftInvOn_invFunOn
  refine ⟨m,cf,invFunOn f X,?_,?_,l,s.rightInvOn_invFunOn⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := s hy
    rwa [l hx]
  · rw [continuousOn_iff_continuous_domRestrict,q.continuous_iff]
    exact continuous_subtype_val.congr (fun x => (l x.property).symm)

namespace Cone

variable {n : ℕ} {x : V} {f g : V → V}

def extend (f : V → V) (x : V) := ‖euclid x‖ • f (‖euclid x‖⁻¹ • x)

theorem on_ray (f : V → V) (hx : x ∈ sphere n) {t : ℝ} (ht : 0 ≤ t) :
    extend f (t • x) = t • f x := by
  unfold extend
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,norm_sphere hx,mul_one]
  by_cases h : t = 0
  · simp [h]
  rw [inv_smul_smul₀ h]

theorem face (f : V → V) : EqOn (extend f) f (sphere n) := by
  intro x hx
  simpa using on_ray f hx zero_le_one

theorem scaled (hx : x ∈ sphere n) {t : ℝ} (ht : t ∈ Times) :
    t • x ∈ disk (n+1) := by
  refine ⟨plane_smul hx.1 _,?_⟩
  rw [squareSum_smul,hx.2]
  nlinarith [ht.1,ht.2]

theorem rays (hx : x ∈ disk (n+1)) :
    ∃ t ∈ Times, ∃ u ∈ sphere n, t • u = x := by
  by_cases h : ‖euclid x‖ = 0
  · have e : x = 0 := euclid.injective ((norm_eq_zero.mp h).trans (map_zero _).symm)
    let u : V := fun i => if i = 0 then 1 else 0
    refine ⟨0,left_mem_Icc.mpr zero_le_one,u,⟨?_,?_⟩,by simp [e]⟩
    · intro i hi
      have ne : i ≠ 0 := by rintro rfl; simp at hi
      simp [u,ne]
    · unfold squareSum
      rw [Finset.sum_eq_single (0 : Fin 10)]
      · simp [u]
      · intro j _ hj
        simp [u,hj]
      simp
  have p := norm_plane hx.1
  refine ⟨‖euclid x‖,⟨norm_nonneg _,by nlinarith [hx.2]⟩,‖euclid x‖⁻¹ • x,
    ⟨plane_smul hx.1 _,?_⟩,smul_inv_smul₀ h _⟩
  rw [squareSum_smul,← p,← mul_pow,inv_mul_cancel₀ h,one_pow]

theorem continuous (hf : ContinuousOn f (sphere n)) :
    ContinuousOn (extend f) (disk (n+1)) := by
  let : CompactSpace ↥(sphere n) := isCompact_iff_compactSpace.mp (Relative.compact_sphere n)
  let p (z : unitInterval × ↥(sphere n)) : ↥(disk (n+1)) :=
    ⟨z.1.val • z.2.val,scaled z.2.property z.1.property⟩
  have cp : Continuous p := by unfold p; fun_prop
  have q : IsQuotientMap p := cp.isClosedMap.isQuotientMap cp (by
    intro x
    obtain ⟨t,ht,u,hu,e⟩ := rays x.property
    exact ⟨(⟨t,ht⟩,⟨u,hu⟩),Subtype.ext e⟩)
  rw [continuousOn_iff_continuous_domRestrict,q.continuous_iff]
  exact ((continuous_subtype_val.comp continuous_fst).smul
    (hf.domRestrict.comp continuous_snd)).congr
      (fun z => (on_ray f z.2.property z.1.property.1).symm)

theorem maps (hf : MapsTo f (sphere n) (sphere n)) :
    MapsTo (extend f) (disk (n+1)) (disk (n+1)) := by
  intro x hx
  obtain ⟨t,ht,u,hu,rfl⟩ := rays hx
  rw [on_ray f hu ht.1]
  exact scaled (hf hu) ht

theorem left (hf : MapsTo f (sphere n) (sphere n)) (l : LeftInvOn g f (sphere n)) :
    LeftInvOn (extend g) (extend f) (disk (n+1)) := by
  intro x hx
  obtain ⟨t,ht,u,hu,rfl⟩ := rays hx
  rw [on_ray f hu ht.1,on_ray g (hf hu) ht.1,l hu]

theorem homeo (h : TopIso f (sphere n) (sphere n)) :
    TopIso (extend f) (disk (n+1)) (disk (n+1)) := by
  obtain ⟨g,hg,l,r⟩ := h.inverse_exists
  exact ⟨maps h.maps,continuous h.continuous,extend g,maps hg.maps,continuous hg.continuous,
    left h.maps l,left hg.maps r⟩

end Cone
end Brunnian
