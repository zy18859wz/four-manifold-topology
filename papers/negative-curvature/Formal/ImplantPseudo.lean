module

public import Formal.ImplantSmooth
public import Formal.LocalCylinder

@[expose] public section
noncomputable section
open Set
open scoped Classical ContDiff Manifold

namespace Niu

local notation "I₄" => 𝓘(ℝ,Euc4)
local notation "J" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) I₄)

namespace SmoothPatch

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M]
  {e : V → M} {p : Strip → M} (a : SmoothPatch e p)
  {P : CylMap} {f : RS}

def above (p : Strip → M) (x : M) : Prop := ∃ w : W, p (inc w) = x

include a in
theorem above_iff (x : M) : above p x ↔ x ∈ range e := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨proj w,(a.compat w).symm⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨w,rfl⟩ := proj_surjective v
    exact ⟨w,a.compat w⟩

/-- Choose a point above a point of the closed tube, apply the lifted cylinder map,
and project back. The first coordinate is read off from the cylinder map itself. -/
def extCyl (p : Strip → M) (P : CylMap) (u : ℝ × M) : ℝ × M :=
  if h : above p u.2 then
    let v := P (u.1,inc h.choose)
    (v.1,p v.2)
  else u

include a in
theorem extCyl_off (P : CylMap) (t : ℝ) {x : M} (hx : x ∉ range e) :
    extCyl p P (t,x) = (t,x) := by
  exact dite_eq_right (show ¬above p x from mt (a.above_iff x).mp hx)

include a in
theorem p_shift (z : Strip) (hz : ‖z.2‖ ≤ 1) (m : ℤ) : p (shift m z) = p z := by
  let w := asW z hz
  change p (inc (translateW m w)) = p (inc w)
  rw [a.compat,a.compat,proj_translateW]

include a in
theorem extCyl_on (h : StripPseudo f P) (t : ℝ) (z : Strip) (hz : ‖z.2‖ ≤ 1) :
    extCyl p P (t,p z) = ((P (t,z)).1,p (P (t,z)).2) := by
  let w := asW z hz
  have hw : above p (p z) := ⟨w,rfl⟩
  have he : proj hw.choose = proj w := by
    apply a.emb.injective
    rw [← a.compat,← a.compat]
    exact hw.choose_spec
  obtain ⟨m,hm⟩ := (proj_eq_iff _ _).mp he
  have hh : inc hw.choose = shift m z := by rw [hm]; rfl
  rw [extCyl,dite_eq_left hw]
  change ((P (t,inc hw.choose)).1,p (P (t,inc hw.choose)).2) = _
  rw [hh,h.shift]
  exact Prod.ext rfl (a.p_shift _ (h.disk t z hz) m)

include a in
theorem extCyl_left (h : StripPseudo f P) :
    Function.LeftInverse (extCyl p P.symm) (extCyl p P) := by
  rintro ⟨t,x⟩
  by_cases hx : x ∈ range e
  · obtain ⟨w,rfl⟩ := (a.above_iff x).mpr hx
    rw [a.extCyl_on h t (inc w) (disk_le _),
      a.extCyl_on (StripPseudo.symm h) _ _ (h.disk t (inc w) (disk_le _)),
      Prod.mk.eta, P.symm_apply_apply]
  · rw [a.extCyl_off _ _ hx,a.extCyl_off _ _ hx]

include a in
theorem extCyl_maps (h : StripPseudo f P) :
    MapsTo (extCyl p P) (cylinder M) (cylinder M) := by
  rintro ⟨t,x⟩ ht
  by_cases hx : x ∈ range e
  · obtain ⟨w,rfl⟩ := (a.above_iff x).mpr hx
    rw [a.extCyl_on h t (inc w) (disk_le _)]
    exact ⟨h.time t ht.1 (inc w),trivial⟩
  · rw [a.extCyl_off _ _ hx]
    exact ht

variable [T2Space M]

include a in
theorem extCyl_smooth (h : StripPseudo f P) :
    ContMDiffOn J J ∞ (extCyl p P) (cylinder M) := by
  obtain ⟨r,hr,hc⟩ := h.collar
  exact a.glue h.sm ⟨r,hr,fun t _ => hc t⟩ (fun t _ => a.extCyl_on h t)
    (fun t _ _ hx => a.extCyl_off P t hx)

theorem implant_pseudo (h : StripPseudo f P) : Pseudo (a.toPatch.implant f.val) := by
  refine ⟨extCyl p P,extCyl p P.symm, a.extCyl_maps h, a.extCyl_maps (StripPseudo.symm h),
    fun u _ => a.extCyl_left h u, fun u _ => a.extCyl_left (StripPseudo.symm h) u,
    a.extCyl_smooth h, a.extCyl_smooth (StripPseudo.symm h), ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ range e
    · obtain ⟨w,rfl⟩ := (a.above_iff x).mpr hx
      rw [a.extCyl_on h 0 (inc w) (disk_le _), h.bot 0 le_rfl]
    · exact a.extCyl_off _ _ hx
  · intro x
    by_cases hx : x ∈ range e
    · obtain ⟨w,rfl⟩ := (a.above_iff x).mpr hx
      rw [a.extCyl_on h 1 (inc w) (disk_le _), h.top 1 le_rfl,
        a.implant_on_strip f.val (inc w) (disk_le _)]
    · rw [a.extCyl_off _ _ hx,a.toPatch.implant_off _ hx]

end SmoothPatch

end Niu
