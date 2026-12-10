import EmbeddedSurfaces.Geometry.RimReplacement
import EmbeddedSurfaces.Geometry.Targets

/-! An open cover of the actual complement of the replacement. The exterior
region is cut off by a compact block in the ambient manifold. The local region
and the overlap have explicit coordinates compatible with inclusion. -/

noncomputable section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace EmbeddedSurfaces.Geometry.Rim

variable {X : ClosedOriented 4} {F : SurfaceIn X}

namespace Coordinates

variable (c : Coordinates F) (k : LongArc) (R : ℝ)

def closedBlock : Set X.carrier :=
  c.block '' (univ ×ˢ Metric.closedBall (0 : Slice) R)

theorem closedBlock_compact : IsCompact (c.closedBlock R) := by
  apply (isCompact_univ.prod (isCompact_closedBall (0 : Slice) R)).image_of_continuousOn
  apply c.block.contMDiffOn_toFun.continuousOn.mono
  rw [c.block_full]; exact subset_univ _

theorem closedBlock_subset_target : c.closedBlock R ⊆ c.block.target := by
  rintro _ ⟨b, _, rfl⟩; exact c.block.map_source (c.block_source b)

theorem mem_closedBlock_iff (b : Block) : c.block b ∈ c.closedBlock R ↔ ‖b.2‖ ≤ R := by
  constructor
  · rintro ⟨b', hb', he⟩
    obtain rfl := c.block.toPartialEquiv.injOn (c.block_source _) (c.block_source _) he
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb'.2
  · intro hb
    exact ⟨b, ⟨mem_univ _, by simpa only [Metric.mem_closedBall, dist_zero_right] using hb⟩, rfl⟩

theorem replace_mem_range_iff (b : Block) :
    c.block b ∈ range (c.replaceMap k) ↔ b.2 ∈ range k.arc := by
  constructor
  · rintro ⟨x, hx⟩
    have hxs : x ∈ c.annulus.source := by
      rw [← c.preimage_after k]
      change c.replaceMap k x ∈ c.block.target
      rw [hx]
      exact c.block.map_source (c.block_source b)
    rw [c.replace_on k hxs] at hx
    exact (annulus_mem_range_iff k.arc b).1
      ⟨c.annulus x, c.block.toPartialEquiv.injOn (c.block_source _) (c.block_source _) hx⟩
  · intro h
    obtain ⟨a, rfl⟩ := (annulus_mem_range_iff k.arc b).2 h
    refine ⟨c.annulus.toPartialEquiv.symm a, ?_⟩
    rw [c.replace_on k (c.annulus.map_target (c.annulus_target a))]
    exact congrArg (fun a' => c.block (annulusMap k.arc a')) (c.annulus.right_inv (c.annulus_target a))

/-- Outside the compact cutoff, the old and new images agree in the ambient
manifold. The bound on the changed *image* is essential here. -/
theorem ranges_agree_outside (hR : 1 ≤ R) (hk : ∀ t, |t| ≤ 1 → ‖k.arc t‖ ≤ R)
    {y : X.carrier} (hy : y ∉ c.closedBlock R) :
    y ∈ range (c.replaceMap k) ↔ y ∈ range F.parametrization := by
  have key (x : F.surface.carrier) (hc : x ∈ c.core) :
      c.replaceMap k x ∈ c.closedBlock R ∧ F.parametrization x ∈ c.closedBlock R := by
    obtain ⟨a, ha, rfl⟩ := hc
    change c.replaceMap k (c.annulus.toPartialEquiv.symm a) ∈ c.closedBlock R ∧
      F.parametrization (c.annulus.toPartialEquiv.symm a) ∈ c.closedBlock R
    have hs := c.annulus.map_target (c.annulus_target a)
    have hinv : c.annulus (c.annulus.toPartialEquiv.symm a) = a := c.annulus.right_inv (c.annulus_target a)
    rw [c.replace_on k hs, c.on_annulus _ hs, hinv,
      c.mem_closedBlock_iff, c.mem_closedBlock_iff]
    have h : |a.2| ≤ 1 := abs_le.mpr ha.2
    exact ⟨hk _ h, by simpa [annulusMap, straight, Prod.norm_def, Real.norm_eq_abs] using h.trans hR⟩
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (c.replace_off_core k (fun hc => hy (key x hc).1)).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, c.replace_off_core k (fun hc => hy (key x hc).2)⟩

def outside : Set (OpenComplement (c.replaceMap k)) := Subtype.val ⁻¹' (c.closedBlock R)ᶜ

def inside : Set (OpenComplement (c.replaceMap k)) := Subtype.val ⁻¹' c.block.target

theorem outside_open : IsOpen (c.outside k R) :=
  (c.closedBlock_compact R).isClosed.isOpen_compl.preimage continuous_subtype_val

theorem inside_open : IsOpen (c.inside k) := c.block.open_target.preimage continuous_subtype_val

theorem cover : c.outside k R ∪ c.inside k = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases h : x.val ∈ c.closedBlock R
  · exact Or.inr (c.closedBlock_subset_target R h)
  · exact Or.inl h

/-- Coordinates of the entire open knot piece, with forward map induced by the
product chart of the ambient manifold. -/
def insideHomeomorph : Circle × ((range k.arc)ᶜ : Set Slice) ≃ₜ c.inside k where
  toFun q := ⟨⟨c.block (q.1, q.2.val), fun h => q.2.property ((c.replace_mem_range_iff k _).1 h)⟩,
    c.block.map_source (c.block_source _)⟩
  invFun q := ((c.block.invFun q.val.val).1, ⟨(c.block.invFun q.val.val).2, fun h => by
    have h' := (c.replace_mem_range_iff k (c.block.invFun q.val.val)).2 h
    have hi : c.block (c.block.invFun q.val.val) = q.val.val := c.block.right_inv q.property
    rw [hi] at h'
    exact q.val.property h'⟩)
  left_inv q := by
    have h : c.block.invFun (c.block (q.1, q.2.val)) = (q.1, q.2.val) :=
      c.block.left_inv (c.block_source _)
    exact Prod.ext (congrArg (fun b : Block => b.1) h) (Subtype.ext (congrArg (fun b : Block => b.2) h))
  right_inv q := by
    exact Subtype.ext (Subtype.ext (c.block.right_inv q.property))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hb : Continuous c.block := continuousOn_univ.mp (c.block_full ▸ c.block.contMDiffOn_toFun.continuousOn)
    exact hb.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    have hb : Continuous (fun q : c.inside k => c.block.invFun q.val.val) :=
      c.block.contMDiffOn_invFun.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) (fun q => q.property)
    exact hb.fst.prodMk (hb.snd.subtype_mk _)

@[simp] theorem insideHomeomorph_val (q : Circle × ((range k.arc)ᶜ : Set Slice)) :
    ((c.insideHomeomorph k q).val).val = c.block (q.1, q.2.val) := rfl

theorem insideHomeomorph_mem_outside (q : Circle × ((range k.arc)ᶜ : Set Slice)) :
    (c.insideHomeomorph k q).val ∈ c.outside k R ↔ R < ‖q.2.val‖ := by
  change (c.block (q.1, q.2.val) ∉ c.closedBlock R) ↔ R < ‖q.2.val‖
  rw [c.mem_closedBlock_iff, not_le]

/-- The annulus has the old parametrization when the input arc is straight. -/
theorem straight_replacement : c.replaceMap straightArc = F.parametrization := by
  funext x
  by_cases hx : x ∈ c.annulus.source
  · exact (c.replace_on straightArc hx).trans (c.on_annulus x hx).symm
  · exact c.replace_off straightArc hx

theorem mem_range_straight (y : X.carrier) :
    y ∈ range (c.replaceMap straightArc) ↔ y ∈ range F.parametrization := by
  rw [c.straight_replacement]

/-- The common outside piece for the two covers. Its underlying ambient map is
the identity. -/
def outsideHomeomorph (hR : 1 ≤ R) (hk : ∀ t, |t| ≤ 1 → ‖k.arc t‖ ≤ R) :
    c.outside k R ≃ₜ c.outside straightArc R where
  toFun q := ⟨⟨q.val.val, fun h => q.val.property ((c.ranges_agree_outside k R hR hk q.property).2
    ((c.mem_range_straight _).1 h))⟩, q.property⟩
  invFun q := ⟨⟨q.val.val, fun h => q.val.property (
    (c.mem_range_straight _).2 ((c.ranges_agree_outside k R hR hk q.property).1 h))⟩, q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Beyond the cutoff the long arc occupies precisely the real axis. -/
theorem _root_.EmbeddedSurfaces.Geometry.Rim.LongArc.off_axis_iff (k : LongArc)
    {R : ℝ} (hR : 1 ≤ R) (hk : ∀ t, |t| ≤ 1 → ‖k.arc t‖ ≤ R) {b : Slice} (hb : R < ‖b‖) :
    b ∉ range k.arc ↔ b.2 ≠ 0 := by
  constructor
  · intro hm hzero
    have hn : ‖b‖ = |b.1| := by simp [Prod.norm_def, hzero, Real.norm_eq_abs]
    have he := k.straightOutside b.1 (by linarith)
    exact hm ⟨b.1, he.trans (Prod.ext rfl hzero.symm)⟩
  · rintro hz ⟨t, he⟩
    by_cases ht : |t| ≤ 1
    · exact (not_lt_of_ge (he ▸ hk t ht)) hb
    · rw [k.straightOutside t (le_of_not_ge ht)] at he
      exact hz (congrArg (fun b : Slice => b.2) he).symm

/-- The overlap of the two actual open subsets, with its circle parameter and
the punctured shell in slice coordinates. -/
def overlapHomeomorph (hR : 1 ≤ R) (hk : ∀ t, |t| ≤ 1 → ‖k.arc t‖ ≤ R) :
    Circle × {b : Slice // b.2 ≠ 0 ∧ R < ‖b‖} ≃ₜ (c.outside k R ∩ c.inside k : Set _) where
  toFun q := by
    let p : Circle × ((range k.arc)ᶜ : Set Slice) :=
      (q.1, ⟨q.2.val, (k.off_axis_iff hR hk q.2.property.2).2 q.2.property.1⟩)
    exact ⟨(c.insideHomeomorph k p).val,
      (c.insideHomeomorph_mem_outside k R p).2 q.2.property.2, (c.insideHomeomorph k p).property⟩
  invFun q := by
    let a : c.inside k := ⟨q.val, q.property.2⟩
    let p := (c.insideHomeomorph k).symm a
    have hr : R < ‖p.2.val‖ := (c.insideHomeomorph_mem_outside k R p).1 (by
      change ((c.insideHomeomorph k) ((c.insideHomeomorph k).symm a)).val ∈ _
      rw [Homeomorph.apply_symm_apply]; exact q.property.1)
    exact (p.1, ⟨p.2.val, (k.off_axis_iff hR hk hr).1 p.2.property, hr⟩)
  left_inv q := by
    have he : c.block.invFun (c.block (q.1, q.2.val)) = (q.1, q.2.val) :=
      c.block.left_inv (c.block_source _)
    exact Prod.ext (congrArg (fun b : Block => b.1) he)
      (Subtype.ext (congrArg (fun b : Block => b.2) he))
  right_inv q := Subtype.ext (Subtype.ext (c.block.right_inv q.property.2))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hc : Continuous c.block := continuousOn_univ.mp (c.block_full ▸ c.block.contMDiffOn_toFun.continuousOn)
    change Continuous (fun q : Circle × {b : Slice // b.2 ≠ 0 ∧ R < ‖b‖} => c.block (q.1, q.2.val))
    exact hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    have hc : Continuous (fun q : ↥(c.outside k R ∩ c.inside k) => c.block.invFun q.val.val) :=
      c.block.contMDiffOn_invFun.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) (fun q => q.property.2)
    exact hc.fst.prodMk (hc.snd.subtype_mk _)

@[simp] theorem overlapHomeomorph_val (hR : 1 ≤ R) (hk : ∀ t, |t| ≤ 1 → ‖k.arc t‖ ≤ R)
    (q : Circle × {b : Slice // b.2 ≠ 0 ∧ R < ‖b‖}) :
    ((c.overlapHomeomorph k R hR hk q).val).val = c.block (q.1, q.2.val) := rfl

/-- The right incidence square commutes pointwise with the actual inclusions.
In coordinates the shell embeds by its literal slice point. -/
theorem overlap_to_inside (hR : 1 ≤ R) (hk : ∀ t, |t| ≤ 1 → ‖k.arc t‖ ≤ R)
    (q : Circle × {b : Slice // b.2 ≠ 0 ∧ R < ‖b‖}) :
    (⟨(c.overlapHomeomorph k R hR hk q).val, (c.overlapHomeomorph k R hR hk q).property.2⟩ :
      c.inside k) = c.insideHomeomorph k
      (q.1, ⟨q.2.val, (k.off_axis_iff hR hk q.2.property.2).2 q.2.property.1⟩) := rfl

/-- The old and new left incidence maps have identical values in the common
outside, including the external circle parameter and the marked slice point. -/
theorem overlap_to_outside (hR : 1 ≤ R) (hk : ∀ t, |t| ≤ 1 → ‖k.arc t‖ ≤ R)
    (hs : ∀ t, |t| ≤ 1 → ‖straightArc.arc t‖ ≤ R)
    (q : Circle × {b : Slice // b.2 ≠ 0 ∧ R < ‖b‖}) :
    c.outsideHomeomorph k R hR hk
      ⟨(c.overlapHomeomorph k R hR hk q).val, (c.overlapHomeomorph k R hR hk q).property.1⟩ =
      (⟨(c.overlapHomeomorph straightArc R hR hs q).val,
        (c.overlapHomeomorph straightArc R hR hs q).property.1⟩ : c.outside straightArc R) := rfl

theorem _root_.EmbeddedSurfaces.Geometry.Rim.straight_bound {R : ℝ} (hR : 1 ≤ R)
    (t : ℝ) (ht : |t| ≤ 1) : ‖straightArc.arc t‖ ≤ R := by
  simpa only [straightArc, straight, Prod.norm_def, Real.norm_eq_abs, norm_zero, max_eq_left (abs_nonneg t)]
    using ht.trans hR

end Coordinates
end EmbeddedSurfaces.Geometry.Rim
