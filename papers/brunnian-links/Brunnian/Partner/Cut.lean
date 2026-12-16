module

public import Brunnian.Partner.Complement
public import Brunnian.Partner.Models

/-! # Intrinsic interiors and boundary faces after excision -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Topology

namespace Partner

variable {n : ℕ} {x : V} {X A O : Region}

theorem positive_near (hn : 1 ≤ n) (ho : IsOpen O) (hx : x ∈ half n ∩ O) :
    (inside n (half n ∩ O)).Nonempty := by
  let u : V := fun j => if j = 0 then 1 else 0
  let f := fun t : ℝ => x + t • u
  have hf : Continuous f := by unfold f; fun_prop
  have h : f ⁻¹' O ∈ 𝓝 0 :=
    hf.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simpa [f] using hx.2))
  obtain ⟨a,b,k,j⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨t,ht,ht'⟩ := exists_between k.2
  have hp : f t ∈ plane n := by
    intro i hi
    simp [f,u,show i ≠ 0 by omega,hx.1.1 i hi]
  rw [inside_inter_open _ _ ho]
  refine ⟨f t,(inside_half_iff hn).mpr ⟨hp,?_⟩,j ⟨k.1.trans ht,ht'⟩⟩
  simp only [f,u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,↓reduceIte,mul_one]
  exact add_pos_of_nonneg_of_pos hx.1.2 ht

theorem interior_near (m : ManifoldDim n X) (ho : IsOpen O) (hx : x ∈ X ∩ O) :
    (inside n X ∩ O).Nonempty := by
  obtain ⟨U,W,hu,hw,hxU,f,hf⟩ := m.2.2 x hx.1
  obtain ⟨Z,hz,d⟩ := Morse.restrict_source hf ho
  rw [inter_assoc,inter_assoc] at d
  obtain ⟨z,hz'⟩ := positive_near m.1 (hw.inter hz) (d.maps ⟨hx.1,hxU,hx.2⟩)
  obtain ⟨y,hy,_⟩ := (d.image_inside n).ge hz'
  rw [inside_inter_open _ _ (hu.inter ho)] at hy
  exact ⟨y,hy.1,hy.2.2⟩

theorem complement_interior (m : ManifoldDim n X) (a : ManifoldDim n A)
    (c : IsClosed A) (sub : A ⊆ inside n X) :
    inside n (X \ inside n A) = inside n X \ A := by
  refine Subset.antisymm (fun x hx => ⟨subset_inside sdiff_subset m hx,?_⟩)
    (complement m a c sub).2
  intro h
  obtain ⟨U,hu,hxU,eq,_⟩ := local_inside sdiff_subset m hx
  obtain ⟨y,hy,hyU⟩ := interior_near a hu ⟨h,hxU⟩
  exact (eq.le ⟨(sub hy.1).1,hyU⟩).1.2 hy

theorem complement_edge (m : ManifoldDim n X) (a : ManifoldDim n A)
    (c : IsClosed A) (sub : A ⊆ inside n X) :
    edge n (X \ inside n A) = edge n X ∪ edge n A := by
  rw [edge,complement_interior m a c sub]
  ext x
  constructor
  · rintro ⟨⟨hx,ha⟩,g⟩
    by_cases h : x ∈ A
    · exact Or.inr ⟨h,ha⟩
    · exact Or.inl ⟨hx,fun b => g ⟨b,h⟩⟩
  · rintro (h | h)
    · exact ⟨⟨h.1,fun j => h.2 (sub j.1)⟩,fun j => h.2 j.1⟩
    · exact ⟨⟨(sub h.1).1,h.2⟩,fun j => j.2 h.1⟩

end Partner

open Partner

variable {H X : Region} {ι : Type} [Finite ι] {u : ι → V → V}

theorem Tubes.exterior (h : Tubes H X u) (m : ManifoldDim 4 X) (a : ManifoldDim 4 H)
    (c : IsCompact H) :
    ManifoldDim 4 (drill H X u) ∧ int4 (drill H X u) = int4 X \ ⋃ i, u i '' H ∧
      bd4 (drill H X u) = bd4 X ∪ ⋃ i, u i '' bd4 H := by
  have t := h.pieces c
  have b := t.manifold (fun i => (h.emb i).onto_image.manifoldDim a)
  have sub : (⋃ i, u i '' H) ⊆ int4 X := iUnion_subset (fun i => (h.emb i).maps.image_subset)
  have r : drill H X u = X \ int4 (⋃ i, u i '' H) := by
    rw [t.interior,drill]
    exact congrArg (fun A => X \ A) (iUnion_congr fun i => (h.emb i).onto_image.image_inside 4)
  rw [r]
  refine ⟨(complement m b t.total.isClosed sub).1,
    complement_interior m b t.total.isClosed sub,?_⟩
  change edge 4 _ = _
  rw [complement_edge m b t.total.isClosed sub]
  change bd4 X ∪ bd4 (⋃ i, u i '' H) = _
  rw [t.boundary]
  exact congrArg (fun A => bd4 X ∪ A)
    (iUnion_congr fun i => ((h.emb i).onto_image.image_edge 4).symm)

theorem standard_cut : Basis.CutInterior := by
  intro H X m a c ι _ u h
  obtain ⟨b,e,_⟩ := h.exterior m a c
  exact ⟨b,fun _ hx he => e.ge ⟨hx,fun g => Exists.elim (mem_iUnion.mp g) he⟩⟩

end Brunnian
