module

public import Brunnian.Links.EndMap
public import Brunnian.Links.LocalChange

/-! # Smooth changes of normal coordinates supported away from the seam -/

@[expose] public section
noncomputable section
namespace Brunnian.Ends
open Set Function KnotUnits PeripheralEnds Radial

variable {ι : Type} {u : ι → V → V} {X M A : Region} {f k : V → V} {i : ι}

variable [Finite ι]

theorem smooth_act (t : Tubes cap X u) (m : ManifoldDim 4 X) (s : M ⊆ X)
    (hf : SmoothOn f (cap \ A)) (maps : MapsTo f (cap \ A) cap)
    (fix : ∀ z ∈ cap \ A, 3/4 ≤ radiusToSeam z → f z = z) :
    SmoothOn (act u f) (M \ solids A u) := by
  apply SmoothOn.of_local
  intro x hx
  by_cases h : ∃ i, x ∈ u i '' int4 cap
  · obtain ⟨j,hj⟩ := h
    obtain ⟨O,ho,e⟩ := (Basis.into_region (t.emb j)).open_inside m
    have ht : (M \ solids A u) ∩ O ⊆ u j '' cap := fun _ hy =>
      image_mono inside_subset (e.ge ⟨s hy.1.1,hy.2⟩)
    obtain ⟨l,hl,gl⟩ := (t.emb j).inverse
    have a : MapsTo l ((M \ solids A u) ∩ O) (cap \ A) :=
      (inverse_on (A := A) (M := M) hl).mono_left (subset_inter inter_subset_left ht)
    refine ⟨O,ho,(e.le hj).2,?_⟩
    exact ((t.emb j).smooth.comp (hf.comp (gl.mono ht) a) (maps.comp a)).congr
      ((act_at' t j hl).mono ht)
  · let C := {z ∈ cap | radiusToSeam z ≤ 3/4}
    have cc : IsCompact C := compact_cap.inter_right (isClosed_le radius_cont continuous_const)
    have cp : IsCompact (solids C u) := isCompact_iUnion fun j =>
      cc.image_of_continuousOn ((t.emb j).smooth.continuousOn.mono (fun _ h => h.1))
    refine ⟨_,cp.isClosed.isOpen_compl,?_,(SmoothOn.id _).congr ?_⟩
    · intro a
      obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp a
      refine h ⟨j,z,?_,rfl⟩
      by_contra he
      have e := rad_seam (standard_shapes.capFace.le (show z ∈ bd4 cap from ⟨hz.1,he⟩))
      linarith [hz.2]
    · intro y hy
      by_cases e : y ∈ solids cap u
      · obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp e
        have a : z ∈ cap \ A := ⟨hz,fun b => hy.1.2 (mem_iUnion.mpr ⟨j,z,b,rfl⟩)⟩
        have b : 3/4 ≤ radiusToSeam z := le_of_not_gt fun w =>
          hy.2 (mem_iUnion.mpr ⟨j,z,⟨hz,w.le⟩,rfl⟩)
        rw [act_at t _ j hz,fix z a b]
        rfl
      exact act_out e

theorem change_diff (t : Tubes cap X u) (m : ManifoldDim 4 X) (s : M ⊆ X)
    (a : solids cap u ⊆ M) :
    IsDiff (act u (move push)) (M \ solids belt u) (M \ solids (shrink (push 0) '' cap) u) := by
  obtain ⟨l,dl,hl,hr⟩ := end_diff.inverse_exists
  have u₁ := end_diff.maps.mono_right sdiff_subset
  have u₂ := dl.maps.mono_right sdiff_subset
  have h₁ := act_maps t a (emb push_zero push_start.le).maps.image_subset end_diff.maps
  have h₂ := act_maps t a belt_subset_cap dl.maps
  have sl : SmoothOn (act u l) (M \ solids (shrink (push 0) '' cap) u) := by
    apply smooth_act t m s dl.smooth u₂
    intro z hz r
    have e := above_sub ((above_pos push_zero).ge hz)
    exact (congrArg l (move_fixed (fun _ => push_fixed) e r).symm).trans (hl e)
  refine ⟨⟨h₁,smooth_act t m s end_diff.smooth u₁ (fun _ => move_fixed (fun _ => push_fixed)),
    act u l,act_left t u₁ hl,sl.mono h₁.image_subset⟩,?_⟩
  exact fun y hy => ⟨_,h₂ hy,act_left t u₂ hr hy⟩

end Brunnian.Ends
