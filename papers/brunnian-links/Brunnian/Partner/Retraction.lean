module

public import Brunnian.Partner.BumpPatch
public import Brunnian.Partner.OpenImage

/-!
# Retraction near a compact subset of a smooth interior

In ambient extensions of a chart and its inverse, project to the coordinate
plane. Localize this correction by a smooth bump so the resulting map
fixes the whole manifold. Finite composition then suffices, since any
subsequent correction fixes the image once it lies on the manifold.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function Filter Topology
open scoped ContDiff

variable {x : V} {n : ℕ} {Y C : Region}

theorem small_retract (hx : x ∈ inside n Y) :
    ∃ (O : Region) (g : V → V), IsOpen O ∧ x ∈ O ∧ ContDiff ℝ ∞ g ∧
      EqOn g id Y ∧ MapsTo g O Y := by
  obtain ⟨hx,U,W,hu,hw,hxU,h,hh⟩ := hx
  obtain ⟨l,hl,lh,_⟩ := hh.inverse_exists
  have hx' : x ∈ Y ∩ U := ⟨hx,hxU⟩
  obtain ⟨P,hP,hxP,p,hp,ep⟩ := hh.smooth _ hx'
  obtain ⟨Q,hQ,hxQ,q,hq,eq⟩ := hl.smooth _ (hh.maps hx')
  let k := selectPlane n ∘ p
  have hk : ContDiffOn ℝ ∞ k P := (selectPlane_smooth n).comp_contDiffOn hp
  let T := (P ∩ U) ∩ k ⁻¹' (W ∩ Q)
  have ht : IsOpen T := (hk.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (hP.inter hu) (hw.inter hQ)
  have ek {y} (hy : y ∈ Y) (hyp : y ∈ P ∩ U) : k y = h y := by
    rw [show k y = selectPlane n (p y) from rfl,← ep ⟨⟨hy,hyp.2⟩,hyp.1⟩,
      selectPlane_eq (hh.maps ⟨hy,hyp.2⟩).1]
  have hxt : x ∈ T := ⟨⟨hxP,hxU⟩,show k x ∈ W ∩ Q by
    rw [ek hx ⟨hxP,hxU⟩]; exact ⟨(hh.maps hx').2,hxQ⟩⟩
  have hm {y} (hy : y ∈ T) : k y ∈ plane n ∩ W := ⟨selectPlane_mem _ _,hy.2.1⟩
  have hqk : ContDiffOn ℝ ∞ (q ∘ k) T :=
    hq.comp (hk.mono fun _ hy => hy.1.1) (fun _ hy => hy.2.2)
  obtain ⟨O,ho,hxO,ot,r⟩ := patch_rule ht hxt hqk
  obtain ⟨g,hg,e,b,fix⟩ := r id contDiff_id
  refine ⟨O,g,ho,hxO,hg,?_,?_⟩
  · intro y hy
    by_cases a : y ∈ T
    · apply fix y
      rw [comp_apply,← eq ⟨hm a,a.2.2⟩,ek hy a.1,lh ⟨hy,a.1.2⟩]
      rfl
    · exact b a
  · intro y hy
    rw [e hy,comp_apply,← eq ⟨hm (ot hy),(ot hy).2.2⟩]
    exact (hl.maps (hm (ot hy))).1

theorem compact_retract (hc : IsCompact C) (sub : C ⊆ inside n Y) :
    ∃ g : V → V, ContDiff ℝ ∞ g ∧ EqOn g id Y ∧
      ∀ x ∈ C, ∀ᶠ y in 𝓝 x, g y ∈ Y := by
  classical
  choose O r ho hx hr fix hm using fun x : C => small_retract (sub x.property)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover O ho
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx _⟩)
  have go (t : Finset C) : ∃ g : V → V, ContDiff ℝ ∞ g ∧ EqOn g id Y ∧
      ∀ i ∈ t, ∀ x ∈ C ∩ O i, ∀ᶠ y in 𝓝 x, g y ∈ Y := by
    induction t using Finset.induction_on with
    | empty => exact ⟨id,contDiff_id,fun _ _ => rfl,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨g,hg,eg,b⟩ := ih
      refine ⟨r i ∘ g,(hr i).comp hg,fun z hz => ?_,?_⟩
      · rw [comp_apply,eg hz,id_eq,fix i hz,id_eq]
      intro j hj x hx'
      rcases Finset.mem_insert.mp hj with rfl | h'
      · have m : g x ∈ O j := by
          rw [eg (sub hx'.1).1]; exact hx'.2
        filter_upwards [hg.continuous.continuousAt.preimage_mem_nhds
          ((ho j).mem_nhds m)] with y hy using hm j hy
      · filter_upwards [b j h' x hx'] with y hy
        rw [comp_apply,fix i hy,id_eq]
        exact hy
  obtain ⟨g,hg,eg,b⟩ := go s
  refine ⟨g,hg,eg,fun x hx => ?_⟩
  obtain ⟨i,hi,a⟩ := mem_iUnion₂.mp (hs hx)
  exact b i hi x ⟨hx,a⟩

end Brunnian.Partner
