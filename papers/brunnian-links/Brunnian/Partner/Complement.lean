module

public import Brunnian.Partner.Flatten
public import Brunnian.Partner.Openness

/-! # Smooth complements of compact submanifolds in the interior -/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function Topology

variable {n : ℕ} {x : V} {X A O : Region}

theorem inside_inter_open (n : ℕ) (A : Region) (ho : IsOpen O) :
    inside n (A ∩ O) = inside n A ∩ O := by
  ext x
  exact ⟨fun hx => ⟨inside_of_agree hx ho hx.1.2 (by rw [inter_assoc,inter_self]),hx.1.2⟩,
    fun hx => inside_of_agree hx.1 ho hx.2 (by rw [inter_assoc,inter_self])⟩

theorem inside_half_iff (hn : 1 ≤ n) :
    x ∈ inside n (half n) ↔ x ∈ plane n ∧ 0 < x 0 := by
  constructor
  · intro hx
    refine ⟨hx.1.1,hx.1.2.lt_of_ne ?_⟩
    intro e
    obtain ⟨W,hw,hxW,sub⟩ := plane_local
      (show half n ⊆ plane n from fun _ hy => hy.1) hx
    let u : V := fun j => if j = 0 then 1 else 0
    let f := fun t : ℝ => x - t • u
    have hf : Continuous f := by unfold f; fun_prop
    have h : f ⁻¹' W ∈ 𝓝 0 :=
      hf.continuousAt.preimage_mem_nhds (hw.mem_nhds (by simpa [f]))
    obtain ⟨a,b,k,j⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
    obtain ⟨t,ht,ht'⟩ := exists_between k.2
    have hp : f t ∈ plane n := by
      intro i hi
      simp [f,u,show i ≠ 0 by omega,hx.1.1 i hi]
    have hb := (sub ⟨hp,j ⟨k.1.trans ht,ht'⟩⟩).2
    simp [f,u,← e] at hb
    exact ht.not_ge hb
  · rintro ⟨hx,hp⟩
    let U := {y : V | 0 < y 0}
    have hu : IsOpen U := isOpen_lt continuous_const (continuous_apply _)
    have eq : half n ∩ U = plane n ∩ U :=
      Set.ext fun _ => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,le_of_lt h.2⟩,h.2⟩⟩
    exact ⟨⟨hx,hp.le⟩,U,U,hu,hu,hp,by rw [eq]⟩

theorem lower_diff (hn : 1 ≤ n) :
    IsDiff (-id : V → V) ((plane n ∩ O) \ (inside n (half n) ∩ O))
      (half n ∩ (-id : V → V) ⁻¹' O) := by
  have ng : ∀ {z}, z ∈ plane n → -z ∈ plane n :=
    fun hz i hi => by simp [hz i hi]
  have h : IsEmb (-id : V → V) univ univ := by
    exact ⟨mapsTo_univ _ _,.of_contDiff contDiff_id.neg,-id,fun x _ => neg_neg x,
      .of_contDiff contDiff_id.neg⟩
  refine ⟨h.restrict (subset_univ _) ?_,?_⟩
  · intro y hy
    have s : y 0 ≤ 0 := le_of_not_gt fun k =>
      hy.2 ⟨(inside_half_iff hn).mpr ⟨hy.1.1,k⟩,hy.1.2⟩
    exact ⟨⟨ng hy.1.1,neg_nonneg.mpr s⟩,show - -y ∈ O by rw [neg_neg]; exact hy.1.2⟩
  · intro z hz
    refine ⟨-z,⟨⟨ng hz.1.1,hz.2⟩,fun h => ?_⟩,neg_neg z⟩
    exact (neg_nonpos.mpr hz.1.2).not_gt ((inside_half_iff hn).mp h.1).2

theorem complement_at (hn : 1 ≤ n) (sub : A ⊆ X) (ha : x ∈ A)
    (m : ModeledAt A (half n) x) (hx : x ∈ inside n X) :
    ModeledAt (X \ inside n A) (half n) x := by
  obtain ⟨T,O,ht,ho,hxT,f,hf,e⟩ := flatten hn sub ha m hx
  have sub' : A ∩ T ⊆ X ∩ T := inter_subset_inter sub Subset.rfl
  have eq := (hf.toIsEmb.on_image sub' e).image_inside n
  rw [inside_inter_open _ _ ht,inside_inter_open _ _ ho] at eq
  have d := hf.sdiff (inter_subset_inter (inside_subset.trans sub) Subset.rfl) eq
  have r : (X \ inside n A) ∩ T = (X ∩ T) \ (inside n A ∩ T) :=
    Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1,h.2⟩,fun k => h.1.2 k.1⟩,
      fun h => ⟨⟨h.1.1,fun k => h.2 ⟨k,h.1.2⟩⟩,h.1.2⟩⟩
  refine ⟨T,_,ht,ho.preimage (show Continuous (-id : V → V) by fun_prop),hxT,?_⟩
  rw [r]
  exact ⟨_,(lower_diff hn).comp d⟩

theorem complement_away (n : ℕ) (A X : Region) :
    (X \ inside n A) ∩ Aᶜ = X ∩ Aᶜ :=
  Set.ext fun _ => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun a => h.2 (inside_subset a)⟩,h.2⟩⟩

theorem complement (m : ManifoldDim n X) (a : ManifoldDim n A) (c : IsClosed A)
    (sub : A ⊆ inside n X) :
    ManifoldDim n (X \ inside n A) ∧ inside n X \ A ⊆ inside n (X \ inside n A) := by
  constructor
  · refine ⟨m.1,m.2.1,fun x hx => ?_⟩
    by_cases h : x ∈ A
    · exact complement_at m.1 (sub.trans inside_subset) h (a.2.2 x h) (sub h)
    · exact (m.2.2 _ hx.1).localize c.isOpen_compl h (complement_away n A X).symm
  · exact fun _ hx => inside_of_agree hx.1 c.isOpen_compl hx.2 (complement_away n A X)

end Brunnian.Partner
