module

public import Brunnian.Euclidean.Ball
public import Brunnian.Euclidean.Section
public import Brunnian.Euclidean.OpenSphere

/-!
# A chart of the pair adapted to a prescribed product tube

The chart has open image by the full-dimensional embedding theorem on
interiors. At its centre the standard turned circle lands in the indicated
parallel copy of the boundary, with the sphere coordinate at the pole.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Euclidean
open Set Function Topology StandardSphere Appendix KnotUnits.Stereo

theorem inside_open_map {X Y : Region} {n : ℕ} {a : V → V}
    (h : IsEmb a X Y) (m : ManifoldDim n Y) :
    IsOpenEmbedding ((h.restrict inside_subset (h.maps.mono_left inside_subset) :
      IsEmb a (inside n X) Y).map) := by
  obtain ⟨U,op,e⟩ := h.open_inside m
  let d := (h.onto_image.restrict_image (show inside n X ⊆ X from inside_subset)).homeo
  let f := Set.inclusion ((image_mono (f := a) (inside_subset (n := n))).trans
    h.maps.image_subset)
  have emb : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have t : range f = (Subtype.val : Y → V) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact (e.le w.property).2
    · intro hz
      exact ⟨⟨z.val,e.ge ⟨z.property,hz⟩⟩,rfl⟩
  have opf : IsOpenEmbedding f := ⟨emb,t.symm ▸ op.preimage continuous_subtype_val⟩
  exact opf.comp d.isOpenEmbedding

variable {m : ℕ} {L : Link 2 m} {D : LinkData (Fin m)}

theorem tube_iff (e : L.coordinates = D.L) (i : Fin m) (x : S 4)
    (z : V) (hz : z ∈ cap) (h : point x = D.u i z) :
    (x ∈ L.component i ↔ z ∈ belt) ∧ (x ∈ L.support ↔ z ∈ belt) := by
  have belt_comp (a : z ∈ belt) : x ∈ L.component i := by
    have hc : point x ∈ L.coordinates i := by rw [e,h]; exact ⟨z,a,rfl⟩
    obtain ⟨y,hy,eq⟩ := hc
    exact (point_inj (by decide : 4 < 10) eq) ▸ hy
  have comp_support (b : x ∈ L.component i) : x ∈ L.support :=
    mem_iUnion.mpr ⟨i,b⟩
  have support_belt (b : x ∈ L.support) : z ∈ belt := by
    by_contra a
    have t := D.punctured i ⟨hz,a⟩
    rw [D.open_eq,← h,← e,L.coordinates_support] at t
    exact t.2 (mem_image_of_mem _ b)
  exact ⟨⟨support_belt ∘ comp_support,belt_comp⟩,
    ⟨support_belt,comp_support ∘ belt_comp⟩⟩

theorem adapted (e : L.coordinates = D.L) (i : Fin m) :
    ∃ A : PairChart L, A.a 0 ∈ L.component i ∧
      ∀ z, point (A.a z) = D.u i (Germs.patch 1 (compress z).val) := by
  let h := ((D.tubes.emb i).restrict (Subset.refl _) (D.tubes.maps i)).comp (Germs.patch_embedding (s := 1) (by norm_num))
  obtain ⟨B,be,_⟩ := sphere_body (n := 4) (by decide) (by decide)
  have m4 : ManifoldDim 4 (sphere 4) := by rw [← be]; exact B.manifold
  let r := (h.restrict inside_subset (h.maps.mono_left inside_subset) :
    IsEmb (D.u i ∘ Germs.patch 1) (int4 (disk 4)) (sphere 4)).map
  let j := StandardSphere.homeo (by decide : 4 < 10)
  let a : Model 2 → S 4 := j.symm ∘ r ∘ compress
  have op : IsOpenEmbedding a :=
    j.symm.isOpenEmbedding.comp ((inside_open_map h m4).comp compress.isOpenEmbedding)
  have eq (z : Model 2) : point (a z) = D.u i (Germs.patch 1 (compress z).val) :=
    congrArg Subtype.val (j.apply_symm_apply (r (compress z)))
  have t (z : Model 2) := tube_iff e i _ _ (Germs.patch_maps (s := 1) (by norm_num)
    (inside_subset (compress z).property)) (eq z)
  refine ⟨⟨a,op,fun u v => (t (u,v)).2.trans (compress_belt u v)⟩,?_,eq⟩
  exact (t _).1.mpr ((compress_belt 0 0).mpr rfl)

theorem section_eq (z : CircleMap.S) :
    Germs.patch 1 (compress (Hollow.core 2 z).val).val =
    Radial.shrink radius (faceSection z).val := by
  rw [compress_core]
  funext j
  fin_cases j <;> first | rfl | exact (one_mul _).symm

end Brunnian.Euclidean
