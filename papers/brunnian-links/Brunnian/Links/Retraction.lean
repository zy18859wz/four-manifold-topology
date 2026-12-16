module

public import Brunnian.Links.LocalChange

/-!
# A simultaneous strong deformation retraction to the compact exterior

Apply the radial homotopy in each disjoint punctured tube. We prove joint
continuity by pasting on the preimages of the closed tubes and the exterior.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Ends

open Set Function KnotUnits PeripheralEnds ContinuousMap

theorem path_fixed (s : ℝ) : EqOn (pathToSeam s) id seam := by
  intro z hz
  have e : radiusToSeam z = 1 := by rw [radiusToSeam,show Round.u z = 1 from hz.2.1,Real.sqrt_one]
  simp [pathToSeam,toSeam,e,Radial.shrink]

variable {ι : Type} {u : ι → V → V} {X : Four}

abbrev complement (X : Four) (u : ι → V → V) := X.pts \ solids belt u

theorem exterior_sub : drill cap X.pts u ⊆ complement X u :=
  sdiff_subset_sdiff_right (iUnion_mono fun _ => image_mono standard_shapes.beltInt)

theorem start (t : Tubes cap X.pts u) : EqOn (act u (pathToSeam 0)) id (complement X u) := by
  intro x hx
  by_cases a : x ∈ solids cap u
  · obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp a
    rw [act_at t _ j hz,path_start (show z ∈ cap \ belt from
      ⟨hz,fun h => hx.2 (mem_iUnion.mpr ⟨j,z,h,rfl⟩)⟩)]
    rfl
  exact act_out a

variable [Finite ι]

theorem finish (t : Tubes cap X.pts u) :
    MapsTo (act u (pathToSeam 1)) (complement X u) (drill cap X.pts u) := by
  intro x hx
  rcases (t.cover compact_cap).ge hx.1 with a | a
  · obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp a
    have b : z ∈ cap \ belt := ⟨hz,fun h => hx.2 (mem_iUnion.mpr ⟨j,z,h,rfl⟩)⟩
    rw [act_at t _ j hz,path_end]
    exact t.face_in_drill compact_cap j ⟨_,standard_shapes.capFace.ge (seam_map b),rfl⟩
  rw [act_fixed t (path_fixed _) a]
  exact a

theorem cont_path {Z : Type} [TopologicalSpace Z] {A : Set Z} {x : Z → V} {s : Z → ℝ}
    (a : ContinuousOn x A) (b : ContinuousOn s A) (h : MapsTo x A (cap \ belt)) :
    ContinuousOn (fun y => pathToSeam (s y) (x y)) A := by
  have c := seam_cont.comp a h
  have r := radius_cont.comp_continuousOn a
  exact Radial.continuous.comp_continuousOn
    ((((continuousOn_const.sub b).mul r).add b).prodMk c)

theorem joint (t : Tubes cap X.pts u) (cx : X.Compact) :
    Continuous (fun z : unitInterval × ↥(complement X u) => act u (pathToSeam z.1.val) z.2.val) := by
  let Z := unitInterval × ↥(complement X u)
  let x (z : Z) := z.2.val
  let H (z : Z) := act u (pathToSeam z.1.val) (x z)
  let D := drill cap X.pts u
  let A (i : ι) := x ⁻¹' (u i '' cap)
  have c : Continuous x := continuous_subtype_val.comp continuous_snd
  have hj : ∀ i, IsClosed (A i) := fun i =>
    (compact_cap.image_of_continuousOn (t.emb i).smooth.continuousOn).isClosed.preimage c
  have ac (i : ι) : ContinuousOn H (A i) := by
    obtain ⟨k,e,g⟩ := (t.emb i).inverse
    have a : MapsTo x (A i) (u i '' cap) := fun _ h => h
    have ka : MapsTo (k ∘ x) (A i) (cap \ belt) :=
      (inverse_on (A := belt) (M := X.pts) e).comp (show MapsTo x (A i)
        (complement X u ∩ u i '' cap) from fun z hz => ⟨z.2.property,hz⟩)
    have ck := g.continuousOn.comp c.continuousOn a
    have p := cont_path ck (continuous_subtype_val.comp continuous_fst).continuousOn ka
    exact ((t.emb i).smooth.continuousOn.comp p (fun z hz =>
      (path_maps z.1.property (ka hz)).1)).congr (fun z hz => act_at' t i e (a hz))
  have h₁ := (locallyFinite_of_finite A).continuousOn_iUnion hj ac
  have h₂ : ContinuousOn H (x ⁻¹' D) :=
    c.continuousOn.congr fun z hz => act_fixed t (path_fixed _) hz
  have e : (⋃ i, A i) ∪ x ⁻¹' D = univ := by
    apply eq_univ_of_forall
    intro z
    rcases (t.cover compact_cap).ge z.2.property.1 with h | h
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact Or.inl (mem_iUnion.mpr ⟨i,hi⟩)
    exact Or.inr h
  have h := h₁.union_of_isClosed h₂ (isClosed_iUnion_of_finite hj)
    ((t.compact_exterior X.manifold cx).isClosed.preimage c)
  rw [e] at h
  exact continuousOn_univ.mp h

theorem retraction (t : Tubes cap X.pts u) (cx : X.Compact) :
    ∃ e : ↥(drill cap X.pts u) ≃ₕ ↥(complement X u), ∀ x, (e x).val = x.val := by
  let D := drill cap X.pts u
  let O := complement X u
  let i : C(D,O) := (IsEmb.incl exterior_sub).map
  let r : C(O,D) := ⟨fun x => ⟨_,finish t x.property⟩,
    Continuous.subtype_mk ((joint t cx).comp
      (continuous_const (y := (1 : unitInterval)) |>.prodMk continuous_id)) _⟩
  refine ⟨⟨i,r,?_,?_⟩,fun _ => rfl⟩
  · have h : r.comp i = ContinuousMap.id D := by
      ext x : 1
      exact Subtype.ext (act_fixed t (path_fixed 1) x.property)
    rw [h]
  · apply ContinuousMap.Homotopic.symm
    refine ⟨⟨⟨fun w => ⟨_,act_maps t t.solids_sub belt_subset_cap (path_maps w.1.property)
      w.2.property⟩,Continuous.subtype_mk (joint t cx) _⟩,
      fun x => Subtype.ext (start t x.property),fun _ => rfl⟩⟩

end Brunnian.Ends
