module

public import Brunnian.Partner.FiniteCut
public import Brunnian.Links.Shrink

/-!
# Compact exteriors and open complements of sphere systems

Cutting the compact tubes leaves a connected smooth exterior with exactly
the peripheral faces. The open complement is also connected, by adjoining
the punctured tubes along their peripheral faces.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function KnotUnits

theorem connected_seam : IsConnected seam := by
  obtain ⟨B,e⟩ := model_seam
  rw [← e]
  exact B.isConnected

namespace Radial

open KnotUnits.Round

theorem norm_pos {x : V} (h : x ∈ cap \ belt) : 0 < u x := by
  refine (u_nonneg x).lt_of_ne fun e => h.2 ⟨h.1,?_⟩
  rw [u,squareSum02] at e
  exact ⟨by nlinarith [sq_nonneg (x 1)],by nlinarith [sq_nonneg (x 0)]⟩

theorem punctured_cap :
    (fun z : ℝ × V => shrink z.1 z.2) '' (Ioc 0 1 ×ˢ seam) = cap \ belt := by
  ext x
  constructor
  · rintro ⟨⟨t,w⟩,⟨ht,hw⟩,rfl⟩
    exact parallel ⟨ht.1.le,ht.2⟩ ht.1 hw
  · intro hx
    let t := √(u x)
    have ht : 0 < t := Real.sqrt_pos.mpr (norm_pos hx)
    have he : t^2 = u x := Real.sq_sqrt (u_nonneg _)
    have hl : t ≤ 1 := by nlinarith [show u x ≤ 1 from hx.1.2.1]
    refine ⟨(t,shrink t⁻¹ x),⟨⟨ht,hl⟩,scale_plane _ _ hx.1.1,?_,?_⟩,?_⟩
    · change u (scale t⁻¹ 1 x) = 1
      rw [scale_u,inv_pow,he,inv_mul_cancel₀ (norm_pos hx).ne']
    · change v (scale t⁻¹ 1 x) = 1
      rw [scale_v,one_pow,one_mul]
      exact hx.1.2.2
    · change scale t 1 (scale t⁻¹ 1 x) = x
      rw [scale_scale,mul_inv_cancel₀ ht.ne',one_mul,Round.scale_one]

theorem punctured_connected : IsConnected (cap \ belt) := by
  rw [← punctured_cap]
  exact ((isConnected_Ioc (show (0 : ℝ) < 1 by norm_num)).prod connected_seam).image _
    continuous.continuousOn

end Radial

variable {ι : Type} {u : ι → V → V} {M : Four}

theorem Tubes.punctured_sub (h : Tubes cap M.pts u) (i : ι) :
    u i '' (cap \ belt) ⊆ M.pts \ ⋃ j, u j '' belt := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨h.maps i hx.1,?_⟩
  intro a
  obtain ⟨j,y,hy,he⟩ := mem_iUnion.mp a
  by_cases k : j = i
  · subst j
    exact hx.2 ((h.emb i).inj hy.1 hx.1 he ▸ hy)
  exact disjoint_left.mp (h.disjoint k) ⟨y,hy.1,he⟩ ⟨x,hx.1,rfl⟩

theorem Tubes.open_connected (h : Tubes cap M.pts u) (c : IsConnected (drill cap M.pts u))
    (e : bd4 (drill cap M.pts u) = ⋃ i, u i '' seam) :
    IsConnected (M.pts \ ⋃ i, u i '' belt) := by
  have sub : drill cap M.pts u ⊆ M.pts \ ⋃ i, u i '' belt :=
    sdiff_subset_sdiff_right (iUnion_mono fun _ => image_mono standard_shapes.beltInt)
  obtain ⟨z,hz⟩ := c.nonempty
  refine ⟨⟨z,sub hz⟩,isPreconnected_of_forall z ?_⟩
  intro y hy
  by_cases hmem : y ∈ drill cap M.pts u
  · exact ⟨_,sub,hz,hmem,c.isPreconnected⟩
  have hm : y ∈ ⋃ i, u i '' int4 cap := by
    by_contra hn
    exact hmem ⟨hy.1,hn⟩
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hm
  have a : x ∈ cap \ belt := ⟨hx.1,fun b => hy.2 (mem_iUnion.mpr ⟨i,x,b,rfl⟩)⟩
  have b : IsConnected (u i '' (cap \ belt)) := Radial.punctured_connected.image _
    ((h.emb i).smooth.continuousOn.mono sdiff_subset)
  obtain ⟨w,hw⟩ := connected_seam.nonempty
  have d : w ∈ bd4 cap := standard_shapes.capFace.ge hw
  have ir : (drill cap M.pts u ∩ u i '' (cap \ belt)).Nonempty :=
    ⟨u i w,edge_subset (e.ge (mem_iUnion.mpr ⟨i,w,hw,rfl⟩)),
      w,⟨d.1,fun a => d.2 (standard_shapes.beltInt a)⟩,rfl⟩
  exact ⟨_,union_subset sub (h.punctured_sub i),Or.inl hz,Or.inr ⟨x,a,rfl⟩,
    (c.union ir b).isPreconnected⟩

theorem standard_link_cut {ι : Type} [Finite ι] {M : Four} (c : M.Closed)
    {u : ι → V → V} (h : Tubes cap M.pts u) :
    ∃ X O : Four, X.pts = drill cap M.pts u ∧ O.pts = M.pts \ ⋃ i, u i '' belt ∧
      X.Compact ∧ bd4 X.pts = ⋃ i, u i '' seam := by
  obtain ⟨m,_,e⟩ := h.exterior M.manifold manifold_cap compact_cap
  rw [show bd4 M.pts = ∅ from c.2,empty_union,standard_shapes.capFace] at e
  have conn := h.connected_exterior M.manifold M.isConnected manifold_cap compact_cap
    (by rw [standard_shapes.capFace]; exact connected_seam)
  obtain ⟨X,hX⟩ := body_of_connected m conn
  have cc : IsCompact (⋃ i, u i '' belt) := isCompact_iUnion fun i =>
    compact_belt.image_of_continuousOn ((h.emb i).smooth.continuousOn.mono belt_subset_cap)
  have mo : ManifoldDim 4 (M.pts \ ⋃ i, u i '' belt) := by
    refine ⟨by decide,by decide,fun y hy => ?_⟩
    exact (M.manifold.2.2 _ hy.1).localize cc.isClosed.isOpen_compl hy.2
      (by ext z; exact ⟨fun h => ⟨h,h.2⟩,fun h => h.1⟩)
  obtain ⟨O,hO⟩ := body_of_connected mo (h.open_connected conn e)
  exact ⟨X,O,hX,hO,by rw [Body.Compact,hX]; exact h.compact_exterior M.manifold c.1,
    by rw [hX]; exact e⟩

end Brunnian
