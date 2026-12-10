import PhysicalFirstReady

/-! The initial tests depend only on the unoriented free homotopy class of the cut. -/
noncomputable section
open Function OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.PowerTransport
open AxisRigidity
variable {G : Type*} [Group G] {m w : G}

theorem inverse (clean : Clean m w) : Clean m w⁻¹ := by
  obtain ⟨c,inj,tests⟩ := clean
  let d := c.inv_right
  let flip (z : Multiplicative ℤ × Multiplicative ℤ) := (z.1,z.2⁻¹)
  have invol (z) : flip (flip z)=z := by simp [flip]
  have eval (z) : lattice d z=lattice c (flip z) := by
    change m^z.1.toAdd*(w⁻¹)^z.2.toAdd=m^z.1.toAdd*w^(-z.2.toAdd)
    rw [inv_zpow,zpow_neg]
  have img : (lattice d).range=(lattice c).range := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨flip x,(eval x).symm⟩
    · rintro ⟨x,rfl⟩; exact ⟨flip x,(eval _).trans (congrArg _ (invol x))⟩
  refine ⟨d,fun x y he => ?_,?_⟩
  · have z := inj ((eval x).symm.trans (he.trans (eval y)))
    exact (invol x).symm.trans ((congrArg flip z).trans (invol y))
  · intro i j hj y
    rw [img,inv_zpow,←zpow_neg]
    exact tests i (-j) (neg_ne_zero.mpr hj) y

theorem conjugate (clean : Clean m w) (x : G) (hc : Commute m x) : Clean m (MulAut.conj x w) := by
  let e := MulAut.conj x
  have fixed : e m=m := by change x*m*x⁻¹=m; rw [hc.symm.eq,mul_inv_cancel_right]
  apply pull e.symm
  have fixedBack : e.symm m=m := e.symm_apply_eq.mpr fixed.symm
  rw [fixedBack,e.symm_apply_apply]
  exact clean

end EmbeddedSurfaces.PowerTransport
namespace EmbeddedSurfaces.CurveRecovery
variable {P G : Type*} [Group P] [Group G] (ρ : P →* G) {d : P}

theorem inverse (h : reflectsCyclicConjugates ρ d) : reflectsCyclicConjugates ρ d⁻¹ := by
  intro q incl
  simp only [map_inv,Subgroup.zpowers_inv] at incl ⊢
  exact h q incl

theorem conjugate (h : reflectsCyclicConjugates ρ d) (x : P) : reflectsCyclicConjugates ρ (MulAut.conj x d) := by
  intro q incl
  have eqn (g : G) : MulAut.conj g (ρ (MulAut.conj x d))=MulAut.conj (g*ρ x) (ρ d) := by
    simp [MulAut.conj_apply,mul_assoc]
  rw [eqn] at incl
  obtain ⟨u,hu⟩ := h _ incl
  refine ⟨u*x⁻¹,?_⟩
  have cancel : ρ (u*x⁻¹)*ρ x=ρ u := by rw [ρ.map_mul,ρ.map_inv,inv_mul_cancel_right]
  rw [eqn q,eqn (ρ (u*x⁻¹)),cancel]
  exact hu
end EmbeddedSurfaces.CurveRecovery

namespace EmbeddedSurfaces.Geometry.Rim.History
open SurgerySpan RecognizedTower
variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X)
    (q : S.carrier) (n : B.NormalizedAt q)

theorem Embedded.initial_of_signed_class (faith : Injective (B.push q)) (tf : IsMulTorsionFree (Exterior B q))
    (C : CutAt (Loops S.carrier q)) (d : Loops S.carrier q)
    (clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary q) (B.push q d))
    (reflection : CurveRecovery.reflectsCyclicConjugates (B.push q) d)
    (signed : IsConj d C.curve ∨ IsConj d⁻¹ C.curve) :
    ParitySeed.Initial (B.state q n) C.curve := by
  have transfer (g : Loops S.carrier q)
      (c : PowerTransport.Clean (Boundary.meridian B.tube.boundary q) (B.push q g))
      (r : CurveRecovery.reflectsCyclicConjugates (B.push q) g)
      (s : IsConj g C.curve) : ParitySeed.Initial (B.state q n) C.curve := by
    obtain ⟨x,e⟩ := isConj_iff.mp s
    have eqn : C.curve=MulAut.conj x g := e.symm
    apply B.initial_of_physical q n faith tf C
    · rw [eqn]
      have push : B.push q (MulAut.conj x g)=MulAut.conj (B.push q x) (B.push q g) := by
        simp only [MulAut.conj_apply,map_mul,map_inv]
      rw [push]
      exact PowerTransport.conjugate c _ ((B.state_normalized q n faith tf).central x)
    · rw [eqn]; exact CurveRecovery.conjugate _ r x
  rcases signed with pos|neg
  · exact transfer d clean reflection pos
  · apply transfer d⁻¹ _ (CurveRecovery.inverse _ reflection) neg
    rw [map_inv]
    exact PowerTransport.inverse clean
end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.PowerTransport.inverse
#print axioms EmbeddedSurfaces.PowerTransport.conjugate
#print axioms EmbeddedSurfaces.CurveRecovery.inverse
#print axioms EmbeddedSurfaces.CurveRecovery.conjugate
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.initial_of_signed_class
