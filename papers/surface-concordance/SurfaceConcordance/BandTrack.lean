import SurfaceConcordance.BandCircle
import Mathlib.Topology.Homeomorph.Quotient

/-! The full annular track on the bounded domain of Equation (4.1).
Each ordered or unordered pair includes the time coordinate on both sheets. -/

noncomputable section
namespace SurfaceConcordance.Band

abbrev PhysicalPoint := (UnitAddCircle × Set.Icc (-3 : ℝ) 3) × Set.Icc (0 : ℝ) 1

def modelTrack (χ : ℝ → ℝ) (r ε : ℝ) (p : PhysicalPoint) :
    Quotient chartSetoid × Set.Icc (0 : ℝ) 1 :=
  (project (liftMove χ r ε p.2 (p.1.1,p.1.2)),p.2)

def circlePoint (x : UnitAddCircle) : PhysicalPoint :=
  ((x,⟨0,by constructor <;> norm_num⟩),⟨1/2,by constructor <;> norm_num⟩)

variable {χ : ℝ → ℝ} (evenχ : ∀ s, χ (-s) = χ s) (atZero : χ 0 = 1)
    {r ε : ℝ} (hr : 0 < r) (he : 0 < ε)

include evenχ atZero hr he

theorem track_pair_iff (p q : PhysicalPoint) :
    (p ≠ q ∧ modelTrack χ r ε p = modelTrack χ r ε q) ↔
      p = circlePoint p.1.1 ∧ q = circlePoint (p.1.1 + half) := by
  obtain ⟨⟨x,s⟩,L⟩ := p
  obtain ⟨⟨y,z⟩,K⟩ := q
  constructor
  · rintro ⟨hne,hmap⟩
    have hh : L = K := congrArg Prod.snd hmap
    subst K
    have hdiff : (x,(s:ℝ)) ≠ (y,(z:ℝ)) := by
      intro e
      obtain ⟨rfl,hs⟩ := Prod.mk.inj e
      exact hne (by rw [Subtype.ext hs])
    have hd : (((x,(s:ℝ)), (y,(z:ℝ))) : Cylinder × Cylinder) ∈ doublePairs χ r ε L :=
      ⟨hdiff,congrArg Prod.fst hmap⟩
    obtain ⟨hL,hs,hq⟩ := (mem_doublePairs_iff evenχ atZero hr he _ _ _).mp hd
    obtain ⟨hy,hz⟩ := Prod.mk.inj hq
    constructor
    · exact Prod.ext (Prod.ext rfl (Subtype.ext hs)) (Subtype.ext hL)
    · exact Prod.ext (Prod.ext hy (Subtype.ext hz)) (Subtype.ext hL)
  · rintro ⟨hp,hq⟩
    generalize x = v at hp hq
    rw [hp,hq]
    have hpair := (mem_doublePairs_iff evenχ atZero hr he (1/2)
      (v,0) (v+half,0)).mpr ⟨rfl,rfl,rfl⟩
    exact ⟨fun e => hpair.1 (congrArg (fun p : PhysicalPoint => (p.1.1,(p.1.2:ℝ))) e),
      Prod.ext hpair.2 rfl⟩

def trackOrderedCircle : UnitAddCircle ≃ₜ OrderedDouble (modelTrack χ r ε) where
  toFun x := ⟨(circlePoint x,circlePoint (x+half)),
    (track_pair_iff evenχ atZero hr he _ _).2 ⟨rfl,rfl⟩⟩
  invFun z := z.1.1.1.1
  left_inv _ := rfl
  right_inv z := by
    obtain ⟨hp,hq⟩ := (track_pair_iff evenχ atZero hr he _ _).mp z.2
    exact Subtype.ext (Prod.ext hp.symm hq.symm)
  continuous_toFun := by unfold circlePoint; fun_prop
  continuous_invFun := by fun_prop

private theorem trackOrdered_swap (x : UnitAddCircle) :
    trackOrderedCircle evenχ atZero hr he (x+half) =
      (trackOrderedCircle evenχ atZero hr he x).swap := by
  apply Subtype.ext
  change (circlePoint (x+half),circlePoint ((x+half)+half)) = (circlePoint (x+half),circlePoint x)
  simp [add_assoc, half_add_half]

/-- The unordered double locus of the full bounded annular track is one circle. -/
def trackUnorderedCircle : UnorderedDouble (modelTrack χ r ε) ≃ₜ UnitAddCircle := by
  let e := trackOrderedCircle evenχ atZero hr he
  let f := orderedParam evenχ atZero hr he
  let g := e.symm.trans f
  have hg (p : OrderedDouble (modelTrack χ r ε)) : g p.swap = (g p).swap := by
    obtain ⟨x,rfl⟩ := e.surjective p
    rw [← trackOrdered_swap]
    simpa [g, e, f] using orderedParam_swap evenχ atZero hr he x
  apply Homeomorph.trans _ (unorderedCircle evenχ atZero hr he)
  apply Homeomorph.Quotient.congr (rX := OrderedDouble.unorderedRel _) (rY := OrderedDouble.unorderedRel _) g
  intro p q
  change (p=q ∨ p.swap=q) ↔ (g p=g q ∨ (g p).swap=g q)
  rw [← hg,g.injective.eq_iff,g.injective.eq_iff]

end SurfaceConcordance.Band
