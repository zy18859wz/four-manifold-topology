module

public import Brunnian.Branched.Ordinary
public import Brunnian.Basis.Images

/-!
# Selecting one component in simultaneous surgery

The two drilling orders agree literally. The distinguished tube is in
the intrinsic interior after drilling all others. Operating on that tube
carries the remaining tubes into the new manifold with their coordinates
unchanged, and gives an exterior diffeomorphism with both sets drilled.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Set

variable {ι : Type} {M H : Region} {u : Option ι → V → V} {X Y : Four}
    {w r : V → V}

theorem drill_option (H M : Region) (u : Option ι → V → V) :
    drill H M u = drill H M (u ∘ some) \ u none '' int4 H := by
  ext x
  rw [mem_drill,mem_sdiff,mem_drill]
  exact ⟨fun h => ⟨⟨h.1,fun j => h.2 (some j)⟩,h.2 none⟩,
    fun h => ⟨h.1.1,fun | none => h.2 | some j => h.1.2 j⟩⟩

theorem interior_off [Finite ι] {a : ι → V → V} (t : Tubes H M a)
    (hc : IsCompact H) {x : V} (hx : x ∈ int4 M) (ho : ∀ j, x ∉ a j '' H) :
    x ∈ int4 (drill H M a) := by
  have hs : IsOpen (locus a H)ᶜ := (compact_locus t Subset.rfl hc).isClosed.isOpen_compl
  have h₀ : x ∈ (locus a H)ᶜ := fun h => (mem_iUnion.mp h).elim fun j hj => ho j hj
  have hoff (y : V) (h : y ∈ M) (h' : y ∈ (locus a H)ᶜ) : y ∈ drill H M a :=
    mem_drill.mpr ⟨h,fun j hj => h' (mem_iUnion.mpr ⟨j,image_mono inside_subset hj⟩)⟩
  obtain ⟨U,W,hU,hW,hxU,f,hf⟩ := hx.2
  obtain ⟨O,hO,hd⟩ := hf.post_open hs
  have he : drill H M a ∩ (U ∩ (locus a H)ᶜ) = (M ∩ U) ∩ (locus a H)ᶜ := by
    ext y
    exact ⟨fun h => ⟨⟨drill_subset h.1,h.2.1⟩,h.2.2⟩,fun h =>
      ⟨hoff y h.1.1 h.2,h.1.2,h.2⟩⟩
  exact ⟨hoff x hx.1 h₀,U ∩ (locus a H)ᶜ,W ∩ O,hU.inter hs,hW.inter hO,⟨hxU,h₀⟩,f,
    by rw [he,← inter_assoc (plane 4)]; exact hd⟩

theorem none_emb [Finite ι] (t : Tubes H M u) (hc : IsCompact H) :
    IsEmb (u none) H (int4 (drill H M (u ∘ some))) := by
  have ht := t.reindex (show Injective (some : ι → Option ι) from Option.some_injective _)
  refine (t.emb none).restrict Subset.rfl (fun z hz =>
    interior_off ht hc ((t.emb none).maps hz) (fun j hj => ?_))
  exact disjoint_left.mp (t.disjoint (show none ≠ some j by simp)) ⟨z,hz,rfl⟩ hj

theorem rest_sub (t : Tubes H M u) (j : ι) :
    u (some j) '' H ⊆ M \ u none '' int4 H := by
  intro x hx
  exact ⟨(t.maps _).image_subset hx,fun h =>
    disjoint_left.mp (t.disjoint (show some j ≠ none by simp)) hx (image_mono inside_subset h)⟩

def retained (u : Option ι → V → V) (r : V → V) (j : ι) : V → V := r ∘ u (some j)

theorem retained_tubes (t : Tubes handle X.pts u) (hy : Y.Closed)
    (op : Surgery X.pts Y.pts (u none) w r) : Tubes handle Y.pts (retained u r) := by
  constructor
  · intro j
    rw [Basis.closed_int hy]
    have ha := (t.emb (some j)).restrict Subset.rfl (image_subset_iff.mp (rest_sub t j))
    exact (op.outside.toIsEmb.comp ha).restrict Subset.rfl (fun _ hz => (op.outside.maps (ha.maps hz)).1)
  · intro j k hjk
    refine disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,he⟩
    have heq := op.outside.inj (rest_sub t k ⟨y,hy,rfl⟩) (rest_sub t j ⟨z,hz,rfl⟩) he
    exact disjoint_left.mp (t.disjoint (Option.some_injective _ |>.ne hjk))
      ⟨z,hz,rfl⟩ ⟨y,hy,heq⟩

theorem cap_avoids (S : Basis.Shapes) (t : Tubes handle X.pts u)
    (op : Surgery X.pts Y.pts (u none) w r) (j : ι) :
    Disjoint (retained u r j '' handle) (w '' cap) := by
  unfold retained
  rw [image_comp]
  exact Basis.away_cap S op (by rw [drill_single]; exact rest_sub t j) ()
    (t.disjoint (show some j ≠ none by simp))

theorem retained_outside (t : Tubes handle X.pts u) (op : Surgery X.pts Y.pts (u none) w r) :
    IsDiff r (drill handle X.pts u) (drill handle Y.pts (retained u r) \ w '' int4 cap) := by
  rw [drill_option]
  unfold drill
  rw [Set.sdiff_sdiff_comm, Set.sdiff_sdiff_comm (s := Y.pts)]
  refine op.outside.sdiff
    (iUnion_subset fun j => (image_mono inside_subset).trans (rest_sub t j)) ?_
  simp only [image_iUnion,retained,image_comp,comp_apply]

end Brunnian.Branched
