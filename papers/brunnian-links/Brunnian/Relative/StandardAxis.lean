module

public import Brunnian.Relative.Exterior
public import Brunnian.Basis.Summands

/-!
# The axis in a compact standard disk exterior

The full positive axis tube and the based word of the given satellite
can be kept in a single compact standard disk exterior. Its inclusion in
the complement of the double induces the comparison on fundamental groups.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits

variable {ι : Type} [Finite ι] {Δ : ι → Region} {M : Four} {K : Tubed M}
    {w : FreeGroup ι} {U D : LinkData ι} {c : StandardChart Δ} {S : Satellite K w U D}

theorem InFront.standard_axis (h : InFront c S) (P : AxisChoice) (E : ExteriorInputs) :
    ∃ (A : Four) (j : Emb A U.O) (b : FreeGroup ι ≃* A.π),
      DiskExterior Δ A ∧ A.Compact ∧ j.f = id ∧ Bijective j.π ∧
      IsEmb S.t handle (int4 A.pts) ∧ Represents A S.t (b w) ∧
      ∀ i, Meridian U.O (U.u i) (j.π (b (FreeGroup.of i))) := by
  obtain ⟨B,i,hB,_,hi,bi⟩ := front_group P c.positive h.source
  rw [← removed_front] at hB
  have face := P.recognition.shapes.capFace
  have hs : S.t '' handle ⊆ int4 plus \ ⋃ k, front (c.t k) := by
    rw [inside_plus P.disk]
    intro z hz
    refine ⟨h.north hz,?_⟩
    intro hm
    obtain ⟨k,hk⟩ := mem_iUnion.mp hm
    have g : z ∈ U.L k := by rw [h.source]; exact hk.1
    exact (S.pattern face k (image_mono belt_subset_cap g)).2 hz
  have hc := P.recognition.std.compact.image_of_continuousOn S.tube.smooth.continuousOn
  obtain ⟨A,u,k,hu,hz,hin,hk,bk,_⟩ := rounded_exterior_of_tubes E hc hs
    c.positive (local_front c.small) hB
  have d : displayed c.chart Δ = fun i => front (c.t i) := funext c.image
  let j := i.comp k
  have hj : j.f = id := by change i.f ∘ k.f = _; rw [hi,hk,id_comp]
  have bj := bi.comp bk
  obtain ⟨v,hv,bv⟩ := U.in_open P.recognition.link face
  let a := S.b.trans (v.equiv bv)
  let b := a.trans (j.equiv bj).symm
  have rep : Represents U.O S.t (a w) := by
    have r := S.axis.map v
    rw [hv,id_comp] at r
    exact r
  have hm := mapsTo_iff_image_subset.mpr hin
  refine ⟨A,j,b,⟨c.subset,c.chart,u,c.diff,by rw [d]; exact hu,hz⟩,hz.compact,hj,bj,
    S.tube.restrict Subset.rfl hm,
    Basis.through_puncture j hj bj rep (fun _ hx => inside_subset (hm (Basis.core_subset hx))),?_⟩
  intro l
  change Meridian U.O _ ((j.equiv bj) ((j.equiv bj).symm (a (FreeGroup.of l))))
  rw [MulEquiv.apply_symm_apply]
  exact ((S.basis l).map v).congr (by rw [hv,id_comp]; exact fun _ _ => rfl)

end Brunnian.Relative
