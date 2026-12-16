module

public import Brunnian.Partner.ProductGroups
public import Brunnian.Partner.StandardPieces
public import Brunnian.Partner.Circles
public import Brunnian.Basis.Collars
public import Brunnian.Bing.Angle
public import Brunnian.Relative.Slices

/-!
# Standard models and their group comparisons

The two simply connected sphere theorems are explicit background inputs.
The circle calculation is imported from the winding-number proof in Bing.Angle.
Every inclusion or projection is on the indicated subsets of the same
Euclidean space.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function KnotUnits Packing SphericalCharts

theorem standard_sphere (h₄ : SimplyConnectedSpace ↥(sphere 4)) :
    ∃ S : Four, S.pts = sphere 4 ∧ S.Closed ∧ Subsingleton S.π := by
  obtain ⟨S,hS,hc⟩ := sphere_body (n := 4) (by decide) (by decide)
  let _ : SimplyConnectedSpace S.pts := by rw [hS]; exact h₄
  exact ⟨S,hS,hc,inferInstanceAs (Subsingleton (FundamentalGroup S.pts S.base))⟩

theorem standard_disks : Relative.DiskFacts := by
  have m : ManifoldDim 4 (disk 4) := manifold_disk (by decide) (by decide)
  exact ⟨body_of_path m (path_disk _),edge_disk 3,edge_disk 1⟩

theorem compact_belt : IsCompact belt :=
  compact_cap.inter_right ((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply 1) continuous_const))

theorem sphere4_interior : int4 (sphere 4) = sphere 4 := interior_sphere (by decide)

theorem standard_shapes : Basis.Shapes :=
  ⟨manifold_disk (by decide) (by decide),Relative.compact_disk _,edge_disk 3,
    manifold_handle,compact_handle,edge_handle sphere4_interior,
    manifold_cap,compact_cap,edge_cap sphere4_interior,compact_belt,
    Round.belt_inside (edge_cap sphere4_interior)⟩

theorem standard_link_shapes (D : DiskIsotopy) : LinkShapes :=
  ⟨edge_cap sphere4_interior,compact_cap,edge_disk 2,standard_circle,D⟩

theorem standard_round_model (h₄ : SimplyConnectedSpace ↥(sphere 4)) :
    Nonempty Basis.RoundModel := by
  obtain ⟨S,hS,hc,hπ⟩ := standard_sphere h₄
  have e : Relative.slice 0 = belt := by
    ext x
    constructor
    · rintro ⟨hx,h₀,h₁⟩
      have hu : Round.u x = 0 := by simp [Round.u,squareSum02,h₀,h₁]
      exact ⟨⟨hx.1,show Round.u x ≤ 1 by linarith,
        show Round.v x = 1 by linarith [Round.sum hx]⟩,h₀,h₁⟩
    · exact fun hx => ⟨Round.belt_sphere hx,hx.2⟩
  refine ⟨⟨S,hS,hc,hπ,Round.k,?_,Round.h,?_,fun _ hx => Round.seam_agree hx,?_⟩⟩
  · rw [hS,sphere4_interior]
    exact Round.k_emb
  · rw [hS]
    exact Round.handle_cut (edge_cap sphere4_interior)
  · rw [hS,Round.k_belt,← e]
    have h : |(0 : ℝ)| < 1 := by norm_num
    exact ⟨_,Relative.span_embedding h,Relative.span_image h⟩

theorem standard_circle_group :
    ∃ C : Body 1, C.pts = sphere 1 ∧ Nonempty (Zed ≃* C.π) := by
  obtain ⟨e,_⟩ := Bing.circle_generator 0
  exact ⟨Bing.basedCircle standard_circle 0,rfl,⟨e⟩⟩

theorem seam_group (h₂ : SimplyConnectedSpace ↥(sphere 2)) (D : Body 3)
    (e : Diffeomorphic D.pts seam) : Nonempty (Zed ≃* D.π) := by
  obtain ⟨C,hC,⟨z⟩⟩ := standard_circle_group
  obtain ⟨B,hB⟩ := model_seam
  obtain ⟨i,_,bi⟩ := Emb.of_diffeomorphic D B (by rw [hB]; exact e)
  obtain ⟨p,_⟩ := projection (m := 2) (n := 3) (C := C) (D := B) (Y := sphere 2)
    (by decide) (fun _ h => (hC.le h).1) (fun _ h => h.1)
    (by rw [hC,hB,prod_seam]) h₂
  exact ⟨(z.trans p.symm).trans (i.equiv bi).symm⟩

theorem standard_handle (h₂ : SimplyConnectedSpace ↥(sphere 2)) : HandleFacts := by
  refine ⟨model_handle,compact_handle,edge_handle sphere4_interior,?_⟩
  intro H hH
  obtain ⟨C,hC⟩ := standard_circle
  obtain ⟨D,hD⟩ := model_seam
  have d : D.pts = bd4 H.pts := by rw [hD,hH,edge_handle sphere4_interior]
  let i := Emb.incl D H (d.le.trans edge_subset)
  let _ := disk_contractible 3
  obtain ⟨p,hp⟩ := projection (m := 2) (n := 3) (C := C) (D := H) (Y := disk 3)
    (by decide) (fun _ h => (hC.le h).1) (fun _ h => h.1)
    (by rw [hC,hH,prod_handle]) inferInstance
  have eq : D.pts = prod 2 C.pts (sphere 2) := by rw [hC,hD,prod_seam]
  have b := proj_iso (m := 2) (n := 3) (C := C) (D := D) (Y := sphere 2) (by decide) (fun _ h => (hC.le h).1)
    (fun _ h => h.1) eq h₂ (show Induces D C (left 2) (p.toMonoidHom.comp i.π)
      from hp.comp i.induced)
  exact ⟨D,i,d,by rw [hD],rfl,(Bijective.of_comp_iff' p.bijective i.π).mp b⟩

end Brunnian

