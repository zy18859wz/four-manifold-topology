import PhysicalFirstReady

/-! The meridional subgroup is the full centralizer of the pushed surface.
An extra longitude-coordinate in a commuting element would put two
noncommuting surface loops in an abelian lattice. -/
noncomputable section
open Function Set
namespace EmbeddedSurfaces.PowerTransport
open AxisRigidity

theorem section_centralizer_le {P G : Type*} [Group P] [Group G] (ρ : P →* G) {μ : G} (d : P)
    (clean : Clean μ (ρ d))
    (nonab : ∃ x y : P, ¬Commute (ρ x) (ρ y)) :
    Subgroup.centralizer (ρ.range : Set G) ≤ Subgroup.zpowers μ := by
  obtain ⟨comm,_,test⟩ := clean
  obtain ⟨x,y,xy⟩ := nonab
  intro z hz
  have cz (t : P) : Commute z (ρ t) := (hz _ ⟨t,rfl⟩).symm
  have hzL : z∈(lattice comm).range :=
    (test 0 1 (by decide) z).2.mp (by simpa using cz d)
  obtain ⟨⟨a,b⟩,hb⟩ := hzL
  change μ^a.toAdd*(ρ d)^b.toAdd=z at hb
  have zero : b.toAdd=0 := by
    by_contra hn
    have inside (t : P) : ρ t∈(lattice comm).range :=
      (test a.toAdd b.toAdd hn _).2.mp (hb ▸ (cz t).symm)
    obtain ⟨i,hi⟩ := inside x
    obtain ⟨j,hj⟩ := inside y
    exact xy (hi ▸ hj ▸ (Commute.all i j).map (lattice comm))
  exact ⟨a.toAdd,by simpa [zero] using hb⟩

theorem section_centralizer {P G : Type*} [Group P] [Group G] (ρ : P →* G) {μ : G} (d : P)
    (clean : Clean μ (ρ d)) (central : ∀ x, Commute μ (ρ x))
    (nonab : ∃ x y : P, ¬Commute (ρ x) (ρ y)) :
    Subgroup.centralizer (ρ.range : Set G)=Subgroup.zpowers μ := by
  apply le_antisymm (section_centralizer_le ρ d clean nonab)
  rintro _ ⟨n,rfl⟩ _ ⟨t,rfl⟩
  exact ((central t).zpow_left n).symm.eq

theorem signed_fiber {P G : Type*} [Group P] [Group G] (ρ : P →* G) {μ v : G} (d : P)
    (clean : Clean μ (ρ d))
    (nonab : ∃ x y : P, ¬Commute (ρ x) (ρ y)) (fiber : ∀ x, Commute v (ρ x))
    (χ : G →* Multiplicative ℤ) (positive : χ μ=.ofAdd 1) (conj : IsConj μ v) : v=μ := by
  have inside : v∈Subgroup.centralizer (ρ.range:Set G) := fun _ ⟨x,hx⟩ => hx ▸ (fiber x).symm.eq
  obtain ⟨n,hn⟩ := section_centralizer_le ρ d clean nonab inside
  change μ^n=v at hn
  have ev := congrArg χ hn
  have same := isConj_iff_eq.mp (χ.map_isConj conj)
  rw [map_zpow,←same,positive] at ev
  have one : n=1 := by simpa using congrArg Multiplicative.toAdd ev
  simpa [one] using hn.symm

end EmbeddedSurfaces.PowerTransport
#print axioms EmbeddedSurfaces.PowerTransport.section_centralizer
#print axioms EmbeddedSurfaces.PowerTransport.signed_fiber
