import SurfaceConcordance.EightJSJMinimal

/-! The minimum is taken over *all continuous representatives* of the
two free homotopy classes on the given torus. It is attained at the
two embedded coordinate circles, with a single transverse crossing. -/
noncomputable section
namespace SurfaceConcordance.External
open GraphBuild

/-- Hatcher AT 3.26(a) and homotopy invariance of homology. -/
axiom surjective_homotopic_id {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] (o : ClosedOriented n X)
    (f : C(X,X)) (h : ContinuousMap.Homotopic (ContinuousMap.id X) f) :
    Function.Surjective f

end SurfaceConcordance.External
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped ENat

def vertical (x u : Cycle) : C(Cycle,Tor) := ⟨fun a => (x,u+a),by fun_prop⟩
def horizontal (y v : Cycle) : C(Cycle,Tor) := ⟨fun b => (y+b,v),by fun_prop⟩

theorem must_meet {x u y v : Cycle} {a b : C(Cycle,Tor)}
    (ha : ContinuousMap.Homotopic (vertical x u) a)
    (hb : ContinuousMap.Homotopic (horizontal y v) b) :
    ∃ s t, a s = b t := by
  obtain ⟨A⟩ := ha
  obtain ⟨B⟩ := hb
  let f : C(Tor,Tor) := ⟨fun z => ((a z.1).2 - (b z.2).2 + (v-u),
    (b z.2).1 - (a z.1).1 + (x-y)),by fun_prop⟩
  have h : ContinuousMap.Homotopic (ContinuousMap.id Tor) f := by
    let H : C(I × Tor,Tor) := ⟨fun z =>
      ((A (z.1,z.2.1)).2 - (B (z.1,z.2.2)).2 + (v-u),
       (B (z.1,z.2.2)).1 - (A (z.1,z.2.1)).1 + (x-y)),by fun_prop⟩
    refine ⟨⟨H,?_,?_⟩⟩
    · rintro ⟨s,t⟩
      change H (0,(s,t)) = (s,t)
      simp only [H,ContinuousMap.coe_mk,A.apply_zero,B.apply_zero,vertical,horizontal]
      exact Prod.ext (by dsimp; abel) (by dsimp; abel)
    · rintro ⟨s,t⟩
      change H (1,(s,t)) = f (s,t)
      simp only [H,f,ContinuousMap.coe_mk,A.apply_one,B.apply_one]
  obtain ⟨⟨s,t⟩,e⟩ := External.surjective_homotopic_id External.torus_surface.1 f h (v-u,x-y)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
  exact ⟨s,t,Prod.ext (sub_eq_zero.mp (add_eq_right.mp h₂)).symm
    (sub_eq_zero.mp (add_eq_right.mp h₁))⟩

/-- Distinct points of intersection on the actual seam. Infinite
intersections count as infinity, never as zero. -/
def meetingCounts (i : Bool) (x u y v : Cycle) : Set ℕ∞ :=
  {k | ∃ a b : C(Cycle,Tor), ContinuousMap.Homotopic (vertical x u) a ∧
    ContinuousMap.Homotopic (horizontal y v) b ∧
    (range (cut i ∘ a) ∩ range (cut i ∘ b)).encard = k}

theorem intersection_one (i : Bool) (x u y v : Cycle) :
    IsLeast (meetingCounts i x u y v) 1 := by
  constructor
  · refine ⟨vertical x u,horizontal y v,.refl _,.refl _,encard_eq_one.mpr ⟨cut i (x,v),?_⟩⟩
    ext p
    constructor
    · rintro ⟨⟨s,rfl⟩,⟨t,e⟩⟩
      have h : (y+t,v) = (x,u+s) := (cut_unique e).2
      change cut i (x,u+s) = cut i (x,v)
      rw [← (Prod.mk.inj h).2]
    · rintro rfl
      refine ⟨⟨v-u,?_⟩,⟨x-y,?_⟩⟩ <;>
        simp [vertical,horizontal,add_sub_cancel]
  · rintro _ ⟨a,b,ha,hb,rfl⟩
    obtain ⟨s,t,e⟩ := must_meet ha hb
    exact one_le_encard_iff_nonempty.mpr ⟨_,⟨s,rfl⟩,⟨t,congrArg (cut i) e.symm⟩⟩

end SurfaceConcordance.GraphBuild.Cut
