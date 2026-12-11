import SurfaceConcordance.CellBoundary

/-! Leave a small ball on the top of one characteristic cell free.
The missing boundary value forced by the retraction cancels the obstruction.
Edge compatibility makes the whole filling descend. -/
noncomputable section
namespace SurfaceConcordance.Cell.Polygon
open Set Topology
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {v : S} {g : ℕ}
    (P : Polygon v g) (K : Core)

def point : C(Block,S × I) :=
  ⟨fun z => (P.tile z.1,z.2),by fun_prop⟩

def cell : C(Block × I,Prism S) :=
  ⟨fun z => (P.point z.1,z.2),by fun_prop⟩

theorem cover : Function.Surjective P.cell := by
  rintro ⟨⟨s,t⟩,r⟩
  obtain ⟨z,rfl⟩ := P.onto s
  exact ⟨((z,t),r),rfl⟩

theorem double_on_wall {a b : Block × I} (e : P.cell a = P.cell b) (ne : a ≠ b) :
    wall a.1 := by
  have ht : P.tile a.1.1 = P.tile b.1.1 := congrArg (fun z => z.1.1) e
  rcases P.identify _ _ ht with q|q
  · exact False.elim (ne (Prod.ext (Prod.ext q (congrArg (fun z => z.1.2) e))
      (congrArg (fun z : Prism S => z.2) e)))
  · exact Or.inl q.1

def smallBall : C(Sphere.Box,S × I) := P.point.comp K.j

theorem smallBall_embedding [T2Space S] : IsEmbedding (P.smallBall K) := by
  refine ((P.smallBall K).continuous.isClosedEmbedding ?_).isEmbedding
  intro x y e
  have h : P.cell (K.j x,0) = P.cell (K.j y,0) := Prod.ext e rfl
  by_contra ne
  exact K.inside x (P.double_on_wall h (fun he => ne (K.emb.injective (congrArg Prod.fst he))))

theorem smallBall_interior (z : Sphere.Box) :
    (P.smallBall K z).2 ≠ 0 ∧ (P.smallBall K z).2 ≠ 1 :=
  ⟨fun e => K.inside z (.inr (.inl e)),fun e => K.inside z (.inr (.inr e))⟩

theorem shell_faces {u : Block × I} (hu : u ∈ K.shell) : P.cell u ∈ P.faces := by
  rcases hu with e | (a|b|d) | ⟨e,-⟩
  · exact .inl (.inl (.inl (.inr e)))
  · exact .inl (.inl (.inl (.inl ((P.tile_skel _).mpr a))))
  · exact .inl (.inr b)
  · exact .inr d
  · exact .inl (.inl (.inr e))

variable [T2Space S] [LocallyCompactSpace S] {f : C(S,X)} (γ : Path f f)
    (T : C(P.skel,C(I × I,X))) (hT : ∀ z, Fits γ z.val (T z))

include hT in
theorem fill_characteristic_cell (R : C(Block × I,Block × I)) (range : ∀ u, R u ∈ K.shell)
    (fixed : ∀ u ∈ K.shell, R u = u) :
    ∃ h : C(Prism S,X), ∀ u ∈ K.shell, h (P.cell u) = P.face γ T (P.cell u) := by
  let k : C(Block × I,X) := ⟨fun u => P.face γ T (P.cell (R u)),
    (P.face_continuous γ T hT).comp_continuous (P.cell.continuous.comp R.continuous)
      (fun u => P.shell_faces K (range u))⟩
  have fac : Function.FactorsThrough k P.cell := by
    intro a b e
    by_cases h : a = b
    · rw [h]
    change P.face γ T (P.cell (R a)) = P.face γ T (P.cell (R b))
    rw [fixed a (.inr (.inl (P.double_on_wall e h))),
      fixed b (.inr (.inl (P.double_on_wall e.symm (Ne.symm h)))),e]
  have q := IsQuotientMap.of_surjective_continuous P.cover P.cell.continuous
  refine ⟨q.lift k fac,fun u hu => (DFunLike.congr_fun (q.lift_comp k fac) u).trans ?_⟩
  change P.face γ T (P.cell (R u)) = _
  rw [fixed u hu]

include hT in
theorem supported_homotopy :
    ∃ (K : Core) (h : C(Prism S,X)), (∀ z t, h ((z,t),0) = γ t z) ∧
      (∀ z r, h ((z,0),r) = f z ∧ h ((z,1),r) = f z) ∧
      ∀ u, u ∉ P.smallBall K '' (Cube.boundary (Fin 3))ᶜ → h (u,1) = f u.1 := by
  obtain ⟨D,R,range,fixed⟩ := External.punctured_cube_retract
  obtain ⟨h,e⟩ := P.fill_characteristic_cell D γ T hT R range fixed
  refine ⟨D,h,?_,?_,?_⟩
  · intro z t
    obtain ⟨a,rfl⟩ := P.onto z
    exact (e ((a,t),0) (.inl rfl)).trans (P.face_zero γ T hT _ rfl)
  · intro z r
    obtain ⟨a,rfl⟩ := P.onto z
    exact ⟨(e ((a,0),r) (.inr (.inl (.inr (.inl rfl))))).trans (P.face_ends γ T hT _ (.inl rfl)),
      (e ((a,1),r) (.inr (.inl (.inr (.inr rfl))))).trans (P.face_ends γ T hT _ (.inr rfl))⟩
  · rintro ⟨z,t⟩ outside
    obtain ⟨a,rfl⟩ := P.onto z
    have miss : (a,t) ∉ D.hole := by
      rintro ⟨w,hw,eq⟩
      exact outside ⟨w,hw,congrArg P.point eq⟩
    exact (e ((a,t),1) (.inr (.inr ⟨rfl,miss⟩))).trans (P.face_one γ T hT _ rfl)

end SurfaceConcordance.Cell.Polygon
