module

public import Brunnian.Bouquet.Cluster
public import Brunnian.Bouquet.Pieces

/-!
# Parameterizing the separating hyperplanes

Each vertical hyperplane compactifies to a sphere. This parameterization
also describes the topology on their union by the finite closed cover.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Filter Topology Appendix
open scoped OnePoint

variable {n m : ℕ} {i j : Fin (m-1)}

def common (n m : ℕ) : ↥(bars n m) := ⟨∞,bars_infty n m⟩

def vertical (n : ℕ) (i : Fin (m-1)) : C(OnePoint (E (n+1)),↥(bars n m)) := by
  let f : E (n+1) → Space n := fun v => (divider (m := m) i,v)
  have mc : Continuous (OnePoint.map f) := by
    apply OnePoint.continuous_map (continuous_const.prodMk continuous_id)
    apply (hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact).mpr
    rintro K ⟨_,h⟩
    have k := h.image continuous_snd
    exact ⟨Prod.snd '' K,⟨k.isClosed,k⟩,fun x hx e => hx ⟨f x,e,rfl⟩⟩
  have h : ∀ z, OnePoint.map f z ∈ bars n m := by
    intro z
    induction z using OnePoint.rec with
    | infty => trivial
    | coe x => exact bars_some.mpr ⟨i,rfl⟩
  exact ⟨fun z => ⟨OnePoint.map f z,h z⟩,mc.subtype_mk _⟩

@[simp] theorem vertical_infty (n : ℕ) (i : Fin (m-1)) :
    vertical (m := m) n i ∞ = common n m := rfl

@[simp] theorem vertical_some (i : Fin (m-1)) (v : E (n+1)) :
    (vertical (m := m) n i v).val = ↑(divider (m := m) i,v) := rfl

theorem bars_cases (z : ↥(bars n m)) :
    z = common n m ∨ ∃ (i : Fin (m-1)) (v : E (n+1)), z = vertical n i v := by
  rcases z with ⟨z,hz⟩
  induction z using OnePoint.rec with
  | infty => exact .inl rfl
  | coe p =>
    obtain ⟨i,hi⟩ := bars_some.mp hz
    exact .inr ⟨i,p.2,Subtype.ext (congrArg OnePoint.some (Prod.ext hi rfl))⟩

theorem continuous_bars {Y : Type*} [TopologicalSpace Y] {g : ↥(bars n m) → Y}
    (h : ∀ i : Fin (m-1), Continuous (g ∘ vertical n i)) : Continuous g := by
  apply continuous_iff_isClosed.mpr
  intro A ha
  have e : g ⁻¹' A = (g ⁻¹' A ∩ {common n m}) ∪
      ⋃ i : Fin (m-1), vertical n i '' ((g ∘ vertical n i) ⁻¹' A) := by
    ext z
    constructor
    · intro hz
      rcases bars_cases z with a|⟨i,v,rfl⟩
      · exact Or.inl ⟨hz,a⟩
      exact Or.inr (mem_iUnion.mpr ⟨i,↑v,hz,rfl⟩)
    · rintro (e|k)
      · exact e.1
      obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp k
      exact hu
  rw [e]
  exact ((finite_singleton _).subset inter_subset_right).isClosed.union
    (isClosed_iUnion_of_finite fun i => ((ha.preimage (h i)).isCompact.image
      (vertical n i).continuous).isClosed)

end Brunnian.Bouquet
