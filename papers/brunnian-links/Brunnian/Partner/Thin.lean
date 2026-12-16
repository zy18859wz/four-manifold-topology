module

public import Brunnian.Partner.Models

/-!
# Finding a ball disjoint from finitely many lower-dimensional disks

A relatively open piece of a higher-dimensional manifold could be pulled
back through such an embedding, contradicting openness in the larger
coordinate subspace. Compactness permits successive removal of the images.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Topology
namespace Partner

variable {m n : ℕ} {A X U : Region} {x : V} {f : V → V} {ι : Type}

theorem no_interior (h : m < n) (hn : n ≤ 10) (sub : A ⊆ plane m) (x : V) :
    x ∉ inside n A := by
  intro hx
  obtain ⟨W,hw,hxW,g⟩ := plane_local
    (show A ⊆ plane n from fun _ ha i hi => sub ha i (h.le.trans hi)) hx
  let u : V := fun i => if i.val = m then 1 else 0
  let f := fun r : ℝ => x + r • u
  have hc : Continuous f := by unfold f; fun_prop
  have hn' : f ⁻¹' W ∈ 𝓝 0 :=
    hc.continuousAt.preimage_mem_nhds (hw.mem_nhds (by simpa [f]))
  obtain ⟨a,b,k,j⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn'
  obtain ⟨t,ht,ht'⟩ := exists_between k.2
  have hp : f t ∈ plane n := by
    intro i hi
    simp [f,u,show i.val ≠ m by omega,sub hx.1 i (by omega)]
  let l : Fin 10 := ⟨m,by omega⟩
  have e := sub (g ⟨hp,j ⟨k.1.trans ht,ht'⟩⟩) l le_rfl
  have d : x l = 0 := sub hx.1 l le_rfl
  have du : u l = 1 := by simp [u,l]
  simp [f,d,du] at e
  exact ht.ne' e

theorem avoid_image (h : m < n) (hn : n ≤ 10) (sub : A ⊆ plane m)
    (hf : IsEmb f A X) (ho : IsOpen U) (hu : (U ∩ inside n X).Nonempty) :
    ((U \ f '' A) ∩ inside n X).Nonempty := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨W,hw,hxW,s⟩ := inside_neighborhood hx.2
  have ho' := ho.inter hw
  have hx' : x ∈ inside n (X ∩ (U ∩ W)) :=
    inside_of_agree hx.2 ho' ⟨hx.1,hxW⟩ (by rw [inter_assoc,inter_self])
  by_contra g
  have v : X ∩ (U ∩ W) ⊆ f '' A := fun y hy => by
    by_contra he
    exact g ⟨y,⟨hy.2.1,he⟩,s ⟨hy.1,hy.2.2⟩⟩
  obtain ⟨k,hk,_⟩ := hf.onto_image.inverse_exists
  have r := hk.restrict_image v
  exact no_interior h hn (r.maps.image_subset.trans
    (by rw [r.image]; exact (image_mono v).trans (hk.maps.image_subset.trans sub))) _
      ((r.image_inside n).le (mem_image_of_mem _ hx'))

theorem avoid_family (h : m < n) (hn : n ≤ 10) (sub : A ⊆ plane m) (hc : IsCompact A)
    (hi : (inside n X).Nonempty) {u : ι → V → V} (hu : ∀ i, IsEmb (u i) A X)
    {s : Set ι} (hs : s.Finite) :
    ∃ W : Region, IsOpen W ∧ (W ∩ inside n X).Nonempty ∧ ∀ i ∈ s, Disjoint W (u i '' A) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨univ,isOpen_univ,by rw [univ_inter]; exact hi,by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨W,hw,hW,d⟩ := ih
    have hc' := (hc.image_of_continuousOn (hu i).smooth.continuousOn).isClosed
    refine ⟨_,hw.sdiff hc',avoid_image h hn sub (hu i) hw hW,?_⟩
    intro j hj
    rcases mem_insert_iff.mp hj with rfl | hj
    · exact disjoint_left.mpr fun _ hx hy => hx.2 hy
    · exact (d _ hj).mono_left sdiff_subset

end Partner

theorem standard_thin : Basis.ThinDisks := by
  intro X c ι _ u hu
  have hi : (int4 X.pts).Nonempty := ⟨X.base,(Basis.closed_int c).ge X.base.property⟩
  obtain ⟨W,hw,hW,d⟩ := Partner.avoid_family (m := 3) (n := 4) (A := disk 3)
    (by decide) (by decide) (fun _ h => h.1) (Relative.compact_disk 3) hi hu (finite_univ)
  exact ⟨W,hw,hW.mono (inter_subset_inter_right W inside_subset),fun i => d i (mem_univ _)⟩

end Brunnian
