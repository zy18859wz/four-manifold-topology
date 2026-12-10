import PolygonSurgeryHistory

/-! A neighboring class may be put into transverse position separately for
each cut. The same literal representative need not realize both adjacent
geometric intersection numbers. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History
open Labels LabelFreeLoops RimIncidence ArcMarked
variable {S : ClosedOriented 2} {X : Type} [TopologicalSpace X]

private def same {x y : X} (p : Loops X x) (q : Loops X y) :=
  freeClass (toPathClass p)=freeClass (toPathClass q) ∨ freeClass (toPathClass p)=freeClass (toPathClass q⁻¹)

private theorem flip {x y : X} (p : Loops X x) (q : Loops X y)
    (h : freeClass (toPathClass p)=freeClass (toPathClass q)) :
    freeClass (toPathClass p⁻¹)=freeClass (toPathClass q⁻¹) := by
  obtain ⟨a,rfl⟩:=free_transport p q h
  rw [←map_inv]
  exact freeClass_whisker (.mk a) (toPathClass q⁻¹)

private theorem chain {x y z : X} {p : Loops X x} {q : Loops X y} {r : Loops X z}
    (a : same p q) (b : same q r) : same p r := by
  rcases a with a|a <;> rcases b with b|b
  · exact Or.inl (a.trans b)
  · exact Or.inr (a.trans b)
  · exact Or.inr (a.trans (flip _ _ b))
  · exact Or.inl (by simpa using a.trans (flip _ _ b))

private theorem compareTurns (A N : Site S) (h : A.coreCurve.cls=N.coreCurve.cls) :
    same (toLoop A.coreCurve.turn) (toLoop N.coreCurve.turn) := by
  letI:=ChartedSpace.locallyPathConnectedSpace (Euclid 2) S.carrier
  letI : PathConnectedSpace S.carrier:=PathConnectedSpace.of_locallyPathConnectedSpace
  let a : BasedCurve S (A.coreCurve.curve 1):=⟨A.coreCurve,.refl _⟩
  let b : BasedCurve S (A.coreCurve.curve 1):=⟨N.coreCurve,.mk (PathConnectedSpace.somePath _ _)⟩
  have av : a.element=toLoop A.coreCurve.turn := by
    apply toPathClass_injective; simp [a,BasedCurve.element]
  have bv : freeClass (toPathClass b.element)=freeClass N.coreCurve.turn := by
    change freeClass (b.connector ▷ N.coreCurve.turn ▷ b.connector.symm)=_
    exact freeClass_whisker ..
  rcases a.signed_of_same_class b h with c|c
  · obtain ⟨u,eqn⟩:=isConj_iff.mp c
    change MulAut.conj u a.element=b.element at eqn
    exact Or.inl (by rw [←av,←freeClass_conj u a.element,eqn]; exact bv)
  · obtain ⟨u,eqn⟩:=isConj_iff.mp c
    change MulAut.conj u a.element⁻¹=b.element at eqn
    have neg : freeClass (toPathClass (toLoop A.coreCurve.turn)⁻¹)=freeClass (toPathClass (toLoop N.coreCurve.turn)) := by
      rw [←av,←freeClass_conj u a.element⁻¹,eqn]; exact bv
    exact Or.inr (by simpa using flip _ _ neg)

theorem CompactPage.successor_of_isotopic {A N N' : Site S} (C : CompactPage A)
    (h : N.coreCurve.cls=N'.coreCurve.cls) (placed : C.successor N') : C.successor N :=
  chain (compareTurns N N' h) placed

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.CompactPage.successor_of_isotopic
