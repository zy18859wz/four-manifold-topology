import SeedPrimitive
import PowerTransport
import MarkedTreePull
noncomputable section
namespace EmbeddedSurfaces.VerticalSeed
open RecognizedTower SurgerySpan DoubleEmbedding TauCeti
universe u
variable {U : Type*} [Group U] {a k k₂ : MarkedGroup.{u}} (f : Horizontal U a) (C : Subgroup U)
    (γ : Multiplicative ℤ ≃* C) (kn : KnotDatum k) (W : Subgroup U) (η : Multiplicative ℤ ≃* W) (kn₂ : KnotDatum k₂)
local notation "mid" => afterFirst f C γ kn
local notation "V" => W.map (incl C)
local notation "δ" => secondCoordinate C W η
local notation "tr" => T₂ (k₂:=k₂) f C γ kn W η
local notation "H" => oddWord f C γ kn W η kn₂
local notation "m" => μ (k:=k₂) mid V δ
local notation "s₁" => PreliminarySpectrum.rim a k (h f C γ) (f.central _)
local notation "leaf" => J mid V δ (k₂.mark.meridian,1)

theorem signed_odd_power (disj : W ⊓ C=⊥) (b : amb (k:=k₂) mid V δ)
    (conj : IsConj b leaf) (comm : Commute b H) :
    fixingSubgroup _ ((tr).axis H)=Subgroup.zpowers b ∧
      (IsMulTorsionFree a.carrier → PowerTransport.Clean b H) := by
  have eqn : leaf=m := ConcreteRimStep.meridian_identification (s₁).mark k₂.mark (mid).ι (w V δ) ((mid).central _)
  let target := PreliminarySpectrum.rim s₁ k₂ (h mid V δ) ((mid).central _)
  let χ := target.mark.character
  have pos : χ m=.ofAdd 1 := eqn ▸ target.mark.positive
  have ax := odd_axis f C γ kn W η kn₂
  have ker := odd_axis_kernel f C γ kn W η kn₂ disj
  have actual : b=m := PhysicalRimAxis.signed_generator tr ax.2.1 ker (eqn ▸ conj.symm) comm
    ⟨_,old_fixed mid V δ _⟩ χ pos
  rw [actual]
  refine ⟨ker,fun ht => ?_⟩
  letI : IsMulTorsionFree a.carrier := ht
  letI := kn.torsionFree
  letI := kn₂.torsionFree
  letI : IsMulTorsionFree (s₁).carrier := TowerTorsion.rim a.mark k.mark _ _ (edge_injective f C γ)
  have tf := TowerTorsion.rim (s₁).mark k₂.mark _ _ (edge_injective mid V δ)
  have zero : χ H=1 := Group.Abelianization.commutator_le_ker χ ((odd f C γ kn W η kn₂).derived HNNExtension.t)
  exact PowerTransport.axis tr ax.2.1 χ pos ker tf zero (odd_root f C γ kn W η kn₂)

theorem physical_odd_power {G : Type u} [Group G] (e : G ≃* amb (k:=k₂) mid V δ)
    (m₀ h₀ : G) (word : e h₀=H) (conj : IsConj (e m₀) leaf) (comm : Commute m₀ h₀)
    (disj : W ⊓ C=⊥) :
    MarkedTreePull.Axis m₀ h₀ ∧ (IsMulTorsionFree a.carrier → PowerTransport.Clean m₀ h₀) := by
  obtain ⟨ker,clean⟩ := signed_odd_power f C γ kn W η kn₂ disj _ conj (word ▸ comm.map e.toMonoidHom)
  have ax := odd_axis f C γ kn W η kn₂
  exact ⟨MarkedTreePull.pull tr e m₀ h₀ (word ▸ ax.2.1) (word ▸ ax.1) (word ▸ ker),
    fun tf => PowerTransport.pull e (word ▸ clean tf)⟩

end EmbeddedSurfaces.VerticalSeed
#print axioms EmbeddedSurfaces.VerticalSeed.signed_odd_power
#print axioms EmbeddedSurfaces.VerticalSeed.physical_odd_power
