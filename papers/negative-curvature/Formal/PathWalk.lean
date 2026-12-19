module

public import Formal.PathModel

@[expose] public section
noncomputable section
open Set Topology

namespace Niu.Paths

variable {M : Type} [TopologicalSpace M] {q x y : M}

/-- Travel from the based class a by adjoining the initial segment of l. -/
def walk (l : Path x y) (a : Path.Homotopic.Quotient q (l 0)) (t : unitInterval) : Point q :=
  ⟨l t,a.trans ⟦l.subpath 0 t⟧⟩

theorem walk_step (l : Path x y) (a : Path.Homotopic.Quotient q (l 0))
    (s t : unitInterval) :
    (walk l a s).cls.trans ⟦l.subpath s t⟧ = (walk l a t).cls := by
  change (a.trans (Path.Homotopic.Quotient.mk (l.subpath 0 s))).trans
    (Path.Homotopic.Quotient.mk (l.subpath s t)) = _
  rw [Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.subpath_trans_subpath l 0 s t)]
  rfl

theorem walk_continuous (l : Path x y) (a : Path.Homotopic.Quotient q (l 0)) :
    Continuous (walk l a) := by
  apply continuous_def.mpr
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨U,ho,hu,hs⟩ := (open_iff S).mp hS (walk l a t) ht
  have hm : l ⁻¹' U ∈ 𝓝 t := (ho.preimage l.continuous).mem_nhds hu
  obtain ⟨b,c,hbc,hv,hw⟩ := exists_Icc_mem_subset_of_mem_nhds hm
  apply Filter.mem_of_superset hv
  intro u hu
  apply hs
  refine ⟨l.subpath t u,?_,walk_step l a t u⟩
  change range (l.subpath t u) ⊆ U
  rw [Path.range_subpath]
  exact image_subset_iff.mpr ((uIcc_subset_Icc hbc hu).trans hw)

/-- A lift with specified initial and terminal path classes, even before
proving that the projection is a covering map. -/
theorem walk_lift (l : Path x y) (a : Path.Homotopic.Quotient q x) :
    ∃ b : Path (⟨x,a⟩ : Point q) ⟨y,a.trans (Path.Homotopic.Quotient.mk l)⟩, ∀ t, (b t).pt = l t := by
  rcases l with ⟨g,rfl,rfl⟩
  let p : Path (g 0) (g 1) := ⟨g,rfl,rfl⟩
  refine ⟨⟨⟨walk p a,walk_continuous p a⟩,?_,?_⟩,fun _ => rfl⟩
  · change walk p a 0 = _
    unfold walk
    rw [Path.subpath_self]
    exact congrArg (Point.mk (g 0)) (Path.Homotopic.Quotient.trans_refl a)
  · change walk p a 1 = _
    unfold walk
    rw [Path.subpath_zero_one]
    rfl

theorem joined_origin (a : Point q) : Joined (origin q) a := by
  rcases a with ⟨y,c⟩
  obtain ⟨l,rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  obtain ⟨b,_⟩ := walk_lift l (Path.Homotopic.Quotient.refl q)
  rw [Path.Homotopic.Quotient.refl_trans] at b
  exact ⟨b⟩

theorem path_connected (q : M) : PathConnectedSpace (Point q) :=
  ⟨⟨origin q⟩,fun a b => (joined_origin a).symm.trans (joined_origin b)⟩

end Niu.Paths
