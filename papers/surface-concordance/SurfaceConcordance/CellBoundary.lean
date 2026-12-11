import SurfaceConcordance.CellPolygon

/-! The full boundary of the unique characteristic four-cell. The
specified vertex filling is common to every identification of edges. -/
noncomputable section
namespace SurfaceConcordance.Cell.Polygon
open Set Topology
open scoped Classical
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {v : S} {g : ℕ}
    (P : Polygon v g) {f : C(S,X)} (γ : Path f f)
    (T : C(P.skel,C(I × I,X))) (hT : ∀ z, Fits γ z.val (T z))

abbrev Prism (S : Type*) := (S × I) × I

def face (z : Prism S) : X :=
  if h : z.1.1 ∈ P.skel then T ⟨_,h⟩ (z.2,z.1.2)
  else if z.2 = 0 then γ z.1.2 z.1.1 else f z.1.1

def faces : Set (Prism S) :=
  {z | z.1.1 ∈ P.skel} ∪ {z | z.2 = 0} ∪ {z | z.2 = 1} ∪
  {z | z.1.2 = 0} ∪ {z | z.1.2 = 1}

include hT
theorem face_zero (z : Prism S) (e : z.2 = 0) : P.face γ T z = γ z.1.2 z.1.1 := by
  by_cases h : z.1.1 ∈ P.skel
  · simp only [face,dif_pos h,e]; exact (hT ⟨_,h⟩).1 _
  · simp [face,h,e]

theorem face_one (z : Prism S) (e : z.2 = 1) : P.face γ T z = f z.1.1 := by
  by_cases h : z.1.1 ∈ P.skel
  · simp only [face,dif_pos h,e]; exact (hT ⟨_,h⟩).2.1 _
  · simp [face,h,e]

theorem face_ends (z : Prism S) (e : z.1.2 = 0 ∨ z.1.2 = 1) : P.face γ T z = f z.1.1 := by
  by_cases h : z.1.1 ∈ P.skel
  · simp only [face,dif_pos h]
    rcases e with e|e
    · rw [e]; exact (hT ⟨_,h⟩).2.2.1 _
    · rw [e]; exact (hT ⟨_,h⟩).2.2.2 _
  · rcases e with e|e <;> simp [face,h,e]

theorem face_continuous [T2Space S] [LocallyCompactSpace S] :
    ContinuousOn (P.face γ T) P.faces := by
  have su : IsClosed {z : Prism S | z.1.1 ∈ P.skel} := P.skel_closed.preimage continuous_fst.fst
  have r0 : IsClosed {z : Prism S | z.2 = 0} := isClosed_eq continuous_snd continuous_const
  have r1 : IsClosed {z : Prism S | z.2 = 1} := isClosed_eq continuous_snd continuous_const
  have s0 : IsClosed {z : Prism S | z.1.2 = 0} := isClosed_eq continuous_fst.snd continuous_const
  have s1 : IsClosed {z : Prism S | z.1.2 = 1} := isClosed_eq continuous_fst.snd continuous_const
  have sk : ContinuousOn (P.face γ T) {z | z.1.1 ∈ P.skel} := by
    rw [continuousOn_iff_continuous_domRestrict]
    let m : C({z : Prism S | z.1.1 ∈ P.skel},P.skel) :=
      ⟨fun z => ⟨z.val.1.1,z.property⟩,by fun_prop⟩
    have c : Continuous fun z => T (m z) (z.val.2,z.val.1.2) := by fun_prop
    apply c.congr
    intro z
    change _ = P.face γ T z.val
    rw [face,dif_pos (show z.val.1.1 ∈ P.skel from z.property)]
    rfl
  have first : ContinuousOn (P.face γ T) {z | z.2 = 0} :=
    (show Continuous fun z : Prism S => γ z.1.2 z.1.1 by fun_prop).continuousOn.congr
      (fun z hz => P.face_zero γ T hT z hz)
  have last : ContinuousOn (P.face γ T) {z | z.2 = 1} :=
    (f.continuous.comp continuous_fst.fst).continuousOn.congr (fun z hz => P.face_one γ T hT z hz)
  have left : ContinuousOn (P.face γ T) {z | z.1.2 = 0} :=
    (f.continuous.comp continuous_fst.fst).continuousOn.congr (fun z hz => P.face_ends γ T hT z (.inl hz))
  have right : ContinuousOn (P.face γ T) {z | z.1.2 = 1} :=
    (f.continuous.comp continuous_fst.fst).continuousOn.congr (fun z hz => P.face_ends γ T hT z (.inr hz))
  exact (((sk.union_of_isClosed first su r0).union_of_isClosed last (su.union r0) r1).union_of_isClosed
    left ((su.union r0).union r1) s0).union_of_isClosed right (((su.union r0).union r1).union s0) s1

end SurfaceConcordance.Cell.Polygon
