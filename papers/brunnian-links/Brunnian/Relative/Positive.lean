module

public import Brunnian.Relative.Contraction
public import Brunnian.Links.Tubes

/-!
# The positive half carries the full group of a standard double

Van Kampen is applied to open complements. Thus the common hypersurface
has no corners, and no rounding or choices of normal neighborhoods enter
the fundamental group comparison.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function

/-- The complement of a finite system of compact neat disks and its
boundary are smooth connected manifolds. This is the ordinary open-set
theorem and path general position in codimension two. -/
def ComplementModels : Prop :=
  ∀ {ι : Type} [Finite ι] {L : ι → Region}, PositiveDisks L →
    ∃ (X : Four) (E : Body 3), X.pts = plus \ ⋃ i, L i ∧
      E.pts = equator \ ⋃ i, L i ∧ bd4 X.pts = E.pts

variable {ι : Type} {t : ι → ℝ} {x : V}

theorem removed_front (t : ι → ℝ) : plus \ ⋃ i, front (t i) = plus \ omitted t := by
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx, ?_⟩
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hn (mem_iUnion.mpr ⟨i, hi, hx⟩)
  · rintro ⟨hx, hn⟩
    exact ⟨hx, fun h => hn (iUnion_mono (fun _ => inter_subset_left) h)⟩

theorem removed_edge (t : ι → ℝ) :
    equator \ ⋃ i, front (t i) = equator \ omitted t := by
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx, ?_⟩
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hn (mem_iUnion.mpr ⟨i, hi, hx.1⟩)
  · rintro ⟨hx, hn⟩
    exact ⟨hx, fun h => hn (iUnion_mono (fun _ => inter_subset_left) h)⟩

theorem reflected : IsDiff mirror (minus \ omitted t) (plus \ omitted t) := by
  obtain ⟨g, hg, hl, _⟩ := mirror_diff.inverse_exists
  have e : EqOn mirror g minus := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mirror_diff.onto hy
    exact (mirror_twice hz.1).trans (hl hz).symm
  apply (hg.congr e).toIsEmb.on_image sdiff_subset
  have hm : MapsTo mirror (minus \ omitted t) (plus \ omitted t) := fun _ hx => mirror_in hx
  refine hm.image_subset.antisymm ?_
  intro x hx
  exact ⟨mirror x, ⟨mirror_plus hx.1, off_slices hx.2 hx.1.1 rfl rfl⟩, mirror_twice hx.1.1⟩

theorem reflected_model {B : Four} {D : Body 3}
    (hB : B.pts = plus \ omitted t) (hD : D.pts = equator \ omitted t)
    (hb : bd4 B.pts = D.pts) :
    ∃ A : Four, A.pts = minus \ omitted t ∧ bd4 A.pts = D.pts := by
  have hm : IsDiff mirror (minus \ omitted t) B.pts := by rw [hB]; exact reflected
  obtain ⟨g, hg, hl, _⟩ := hm.inverse_exists
  obtain ⟨A,hA⟩ := Partner.model_image hg
  refine ⟨A,hA,?_⟩
  rw [hA, ← show g '' bd4 B.pts = bd4 (minus \ omitted t) from hg.image_edge 4, hb]
  apply Eq.trans _ (image_id D.pts)
  apply image_congr
  intro x hx
  have hy := hD.le hx
  have hk : x ∈ minus \ omitted t := ⟨hy.1.2, hy.2⟩
  exact (congrArg g (mirror_fixed hy.1).symm).trans (hl hk)

theorem omitted_closed [Finite ι] (t : ι → ℝ) : IsClosed (omitted t) := by
  apply isClosed_iUnion_of_finite
  intro i
  exact (closed_sphere 4).inter ((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply 1) continuous_const))

theorem no_boundary (P : LinkInputs) {F : Region} (hf : IsClosed F) :
    bd4 (sphere 4 \ F) = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro x ⟨hx, hn⟩
  apply hn
  apply Partner.inside_of_agree (P.sphere_interior.ge hx.1) hf.isOpen_compl hx.2
  ext z
  exact ⟨fun h => h.1, fun h => ⟨h,h.2⟩⟩

/-- Inclusion of the disk complement into the sphere complement is
π₁-bijective. The argument is uniform in arbitrary subsets of the slices. -/
theorem positive_iso [Finite ι] (P : LinkInputs) (models : ComplementModels)
    (vk : SplitVanKampen) (positive : PositiveDisks (fun i => front (t i)))
    {O : Four} (hO : O.pts = sphere 4 \ omitted t) :
    ∃ (B : Four) (j : Emb B O), B.pts = plus \ omitted t ∧
      bd4 B.pts = equator \ omitted t ∧ j.f = id ∧ Bijective j.π := by
  obtain ⟨B, D, hB, hD, hb⟩ := models positive
  rw [removed_front] at hB
  rw [removed_edge] at hD
  obtain ⟨A, hA, ha⟩ := reflected_model hB hD hb
  have ho : bd4 O.pts = ∅ := by rw [hO]; exact no_boundary P (omitted_closed t)
  have hu : A.pts ∪ B.pts = O.pts := by
    rw [hA, hB, hO, union_comm, ← union_sdiff_distrib, union]
  have he : A.pts ∩ B.pts = D.pts := by
    rw [hA,hB,hD,equator]
    ext x
    exact ⟨fun h => ⟨⟨h.2.1,h.1.1⟩,h.1.2⟩, fun h => ⟨⟨h.1.2,h.2⟩,h.1.1,h.2⟩⟩
  have hcl {M : Region} (hm : M ⊆ sphere 4) : M \ omitted t = O.pts ∩ M := by
    rw [hO]
    ext x
    exact ⟨fun h => ⟨⟨hm h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  obtain ⟨i, l, a, j, hi, hl, _, hj, push⟩ := vk ho hu he ha hb
    ⟨_,closed_minus,hA.trans (hcl minus_sub)⟩ ⟨_,closed_plus,hB.trans (hcl plus_sub)⟩
  have hf : IsEmb mirror A.pts B.pts := by rw [hA,hB]; exact reflected.toIsEmb
  refine ⟨B,j,hB,hb.trans hD,hj,?_⟩
  exact fold_pushout hi hl push (lower_surj hA hD i hi) hf
    (mirror_fixed.mono (hD.le.trans sdiff_subset))

end Brunnian.Relative

