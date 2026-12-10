import EmbeddedSurfaces.Geometry.SeedAtlas

/-! The affine solid is compact, with topological frontier exactly the smooth
surface used in the stereographic embedding. -/
noncomputable section
open Set Topology
namespace EmbeddedSurfaces.Geometry.Seed

theorem body_compact (g : ℕ) : IsCompact (body g) := by
  let f : Plane × ℝ → Space := fun q => point q.1 (q.2*Real.sqrt (profile g q.1))
  have hc : Continuous f := by dsimp [f,point]; have := (profile_smooth g).continuous; fun_prop
  have he : f '' (domain g ×ˢ Icc (-1) 1) = body g := by
    ext p
    constructor
    · rintro ⟨⟨q,t⟩,⟨hq,ht⟩,rfl⟩
      have hs := Real.sq_sqrt ((profile_nonneg_iff g q).mpr hq)
      have hb : t^2 ≤ 1 := by simpa using sq_le_sq' ht.1 ht.2
      change (t*Real.sqrt (profile g q))^2-profile g q ≤ 0
      rw [mul_pow,hs]
      linarith [mul_le_mul_of_nonneg_right hb ((profile_nonneg_iff g q).mpr hq)]
    · intro hp
      change p.2.2^2 - profile g (xy p) ≤ 0 at hp
      have hn : 0 ≤ profile g (xy p) := by linarith [sq_nonneg p.2.2]
      have hm := (profile_nonneg_iff g (xy p)).mp hn
      by_cases hz : profile g (xy p)=0
      · have hy : p.2.2=0 := by nlinarith
        exact ⟨(xy p,0),⟨hm,by norm_num⟩,by change (p.1,p.2.1,0*_) = p; rw [zero_mul,←hy]⟩
      let r := Real.sqrt (profile g (xy p))
      have hr : 0 < r := Real.sqrt_pos_of_pos (lt_of_le_of_ne hn (Ne.symm hz))
      have hs : r^2=profile g (xy p) := Real.sq_sqrt hn
      have hbound : |p.2.2| ≤ r := by rw [←abs_of_pos hr,←sq_le_sq,hs]; linarith
      refine ⟨(xy p,p.2.2/r),⟨hm,⟨(le_div_iff₀ hr).mpr (by linarith [(abs_le.mp hbound).1]),
        (div_le_iff₀ hr).mpr (by linarith [(abs_le.mp hbound).2])⟩⟩,?_⟩
      change point (xy p) ((p.2.2/r)*r)=p
      rw [div_mul_cancel₀ _ hr.ne']; rfl
  rw [←he]; exact ((domain_compact g).prod isCompact_Icc).image hc

theorem frontier_body (g : ℕ) : frontier (body g) = surface g := by
  apply Set.Subset.antisymm
  · intro p hp
    have hh := (level_smooth g).continuous.frontier_preimage_subset (Iic (0:ℝ)) hp
    simpa [frontier_Iic,surface] using hh
  · intro p hp
    let c := adaptedAt g ⟨p,hp⟩
    have h : c.e.IsImage (body g) ((univ : Set (Euclid 2)) ×ˢ Iic (0:ℝ)) := by
      intro q _
      simp [body,c.last]
    apply (h.frontier (in_adaptedAt g ⟨p,hp⟩)).mp
    simpa [frontier_Iic,c.last] using (show level g p=0 from hp)

end EmbeddedSurfaces.Geometry.Seed
