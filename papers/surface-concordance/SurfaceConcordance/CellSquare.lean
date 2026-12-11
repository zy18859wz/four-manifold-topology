import SurfaceConcordance.PiAction
import SurfaceConcordance.Tracks
import Mathlib.Tactic.FinCases

/-! The difference of two nullhomotopies is the sphere formed by gluing
their two squares. All four edges of the glued square are constant. -/
noncomputable section
namespace SurfaceConcordance.Cell
open scoped Topology
variable {X : Type*} [TopologicalSpace X] {x : X}
abbrev Fill (c : Path x x) := Path c (Path.refl x)
abbrev DoubleLoop (x : X) := Fill (Path.refl x)
abbrev at2 (r s : I) : Fin 2 → I := fun i => if i = 0 then r else s

def cube (a : DoubleLoop x) : GenLoop (Fin 2) X x :=
  ⟨⟨fun z => a (z 0) (z 1),by fun_prop⟩,by
    rintro z ⟨i,hi⟩
    fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one] at hi <;>
      rcases hi with hi|hi <;> simp [hi]⟩

def degree (a : DoubleLoop x) : PiTwo X x := Additive.ofMul ⟦cube a⟧

def fromCube (a : GenLoop (Fin 2) X x) : DoubleLoop x where
  toFun := fun r => ⟨⟨fun s => a (at2 r s),(map_continuous a).comp (continuous_pi fun i => by by_cases h : i = 0 <;> simp [at2,h] <;> fun_prop)⟩,
    a.property _ ⟨1,Or.inl rfl⟩,a.property _ ⟨1,Or.inr rfl⟩⟩
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    exact (map_continuous a).comp (continuous_pi fun i => by
      by_cases h : i = 0 <;> simp [at2,h] <;> fun_prop)
  source' := by ext s; exact a.property _ ⟨0,Or.inl rfl⟩
  target' := by ext s; exact a.property _ ⟨0,Or.inr rfl⟩

theorem degree_onto (m : PiTwo X x) : ∃ a : DoubleLoop x, degree a = m := by
  obtain ⟨a,e⟩ := Quotient.exists_rep m.toMul
  have q : cube (fromCube a) = a := by
    ext z
    change a (at2 (z 0) (z 1)) = a z
    congr 1
    funext i
    fin_cases i <;> rfl
  exact ⟨fromCube a,by rw [degree,q,e]; rfl⟩

@[simp] theorem degree_refl (x : X) : degree (Path.refl (Path.refl x)) = 0 := by
  change Additive.ofMul ⟦cube _⟧ = Additive.ofMul (1 : HomotopyGroup.Pi 2 X x)
  rw [HomotopyGroup.one_def]
  rfl

theorem degree_trans (a b : DoubleLoop x) : degree (a.trans b) = degree a + degree b := by
  rw [add_comm]
  apply Additive.toMul.injective
  change (⟦cube (a.trans b)⟧ : HomotopyGroup.Pi 2 X x) =
    ((· * ·) : HomotopyGroup.Pi 2 X x → HomotopyGroup.Pi 2 X x → HomotopyGroup.Pi 2 X x) ⟦cube b⟧ ⟦cube a⟧
  rw [HomotopyGroup.mul_spec (i:=0)]
  have e : cube (a.trans b) = GenLoop.transAt 0 (cube a) (cube b) := by
    ext z
    simp only [cube,GenLoop.transAt, GenLoop.copy, GenLoop.mk_apply,ContinuousMap.coe_mk,
      Path.trans,Path.coe_mk_mk,Function.comp_apply]
    split_ifs
    · change a _ (z 1) = a ((Function.update z 0 (Set.projIcc 0 1 zero_le_one (2 * z 0))) 0)
        ((Function.update z 0 (Set.projIcc 0 1 zero_le_one (2 * z 0))) 1)
      simp
    · change b _ (z 1) = b ((Function.update z 0 (Set.projIcc 0 1 zero_le_one (2 * z 0 - 1))) 0)
        ((Function.update z 0 (Set.projIcc 0 1 zero_le_one (2 * z 0 - 1))) 1)
      simp
  rw [e]

theorem degree_congr {a b : DoubleLoop x} (h : a.Homotopic b) : degree a = degree b := by
  obtain ⟨H⟩ := h
  have eq : GenLoop.Homotopic (cube a) (cube b) := by
    refine ⟨⟨⟨⟨fun z => H (z.1,z.2 0) (z.2 1),by fun_prop⟩,?_,?_⟩,?_⟩⟩
    · intro z; simp [cube]
    · intro z; simp [cube]
    · rintro t z ⟨i,h⟩
      change H (t,z 0) (z 1) = a (z 0) (z 1)
      fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one] at h <;>
        rcases h with h|h <;> simp [h,Path.Homotopy.source,Path.Homotopy.target]
  exact congrArg Additive.ofMul (Quotient.sound eq)

theorem degree_inj {a b : DoubleLoop x} (e : degree a = degree b) : a.Homotopic b := by
  have he : GenLoop.Homotopic (cube a) (cube b) := Quotient.exact (congrArg Additive.toMul e)
  obtain ⟨H⟩ := he
  let T (t r : I) : Path x x :=
    ⟨⟨fun s => H (t,at2 r s),H.continuous.comp (continuous_const.prodMk
      (continuous_pi fun i => by by_cases h : i = 0 <;> simp [at2,h] <;> fun_prop))⟩,
      (H.eq_fst t (show at2 r 0 ∈ Cube.boundary (Fin 2) from ⟨1,Or.inl rfl⟩)).trans
        ((cube a).property _ ⟨1,Or.inl rfl⟩),
      (H.eq_fst t (show at2 r 1 ∈ Cube.boundary (Fin 2) from ⟨1,Or.inr rfl⟩)).trans
        ((cube a).property _ ⟨1,Or.inr rfl⟩)⟩
  refine ⟨⟨⟨⟨fun z => T z.1 z.2,?_⟩,?_,?_⟩,?_⟩⟩
  · apply Path.continuous_uncurry_iff.mp
    exact H.continuous.comp (continuous_fst.fst.prodMk (continuous_pi fun i => by
      by_cases h : i = 0 <;> simp [at2,h] <;> fun_prop))
  · intro r; ext s; exact H.apply_zero (at2 r s)
  · intro r; ext s; exact H.apply_one (at2 r s)
  · intro t r hr; ext s; exact H.eq_fst t (show at2 r s ∈ Cube.boundary (Fin 2) from ⟨0,hr⟩)
end SurfaceConcordance.Cell
