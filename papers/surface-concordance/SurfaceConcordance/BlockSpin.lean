import SurfaceConcordance.BlockProduct

/-! Continuous circle actions with isotropy of order at most two.
Descent along two embedded compact pieces, including joint continuity. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Cut
open Cyclic

structure Spin (X : Type) [TopologicalSpace X] where
  act : C(Cycle × X,X)
  zero : ∀ x, act (0,x) = x
  add : ∀ a b x, act (a+b,x) = act (a,act (b,x))
  short : ∀ a x, act (a,x) = x → a = 0 ∨ a = Band.half

variable {A B X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]

def across (f : C(A,X)) : C(Cycle × A,Cycle × X) :=
  ⟨fun z => (z.1,f z.2),continuous_fst.prodMk (f.continuous.comp continuous_snd)⟩

theorem across_inj (f : C(A,X)) (i : Function.Injective f) : Function.Injective (across f) :=
  fun _ _ e => Prod.ext (congrArg (fun z : Cycle × X => z.1) e) (i (congrArg Prod.snd e))

theorem fuse [CompactSpace A] [CompactSpace B] [T2Space X]
    (f : C(A,X)) (g : C(B,X)) (i : Function.Injective f) (j : Function.Injective g)
    (cover : ∀ x, x ∈ range f ∨ x ∈ range g) (u : Spin A) (v : Spin B)
    (agree : ∀ a p q, f p = g q → f (u.act (a,p)) = g (v.act (a,q))) :
    ∃ w : Spin X, (∀ a p, w.act (a,f p) = f (u.act (a,p))) ∧
      (∀ a q, w.act (a,g q) = g (v.act (a,q))) := by
  have all (z : Cycle × X) : z ∈ range (across f) ∨ z ∈ range (across g) := by
    rcases cover z.2 with ⟨x,h⟩|⟨x,h⟩
    · exact .inl ⟨(z.1,x),Prod.ext rfl h⟩
    · exact .inr ⟨(z.1,x),Prod.ext rfl h⟩
  obtain ⟨h,l,r⟩ := paste_ranges _ _ (across_inj f i) (across_inj g j) all
    (f.comp u.act) (g.comp v.act) (by
      rintro ⟨a,p⟩ ⟨b,q⟩ e
      have h : a = b := congrArg Prod.fst e
      subst b
      exact agree a p q (congrArg Prod.snd e))
  have L (a) (p) : h (a,f p) = f (u.act (a,p)) := l (a,p)
  have R (a) (q) : h (a,g q) = g (v.act (a,q)) := r (a,q)
  refine ⟨⟨h,?_,?_,?_⟩,L,R⟩
  · intro x
    rcases cover x with ⟨p,rfl⟩|⟨p,rfl⟩
    · rw [L,u.zero]
    · rw [R,v.zero]
  · intro a b x
    rcases cover x with ⟨p,rfl⟩|⟨p,rfl⟩
    · rw [L,L,L,u.add]
    · rw [R,R,R,v.add]
  · intro a x e
    rcases cover x with ⟨p,rfl⟩|⟨p,rfl⟩
    · rw [L] at e
      exact u.short a p (i e)
    · rw [R] at e
      exact v.short a p (j e)

def annSpin : Spin (Ann × I) where
  act := ⟨fun z => ((z.2.1.1,z.2.1.2+z.1),z.2.2),by fun_prop⟩
  zero x := by simp
  add a b x := by simp [add_comm a b,add_assoc]
  short a x h := .inl (add_eq_left.mp (congrArg (fun z : Ann × I => z.1.2) h))

theorem advance_cont : Continuous (fun z : Cycle × V => Klein.advance z.1 z.2) := by
  let p : Cycle × ((I × Cycle) × Cycle) → Cycle × V := fun z => (z.1,joint.q z.2)
  have c : Continuous p := continuous_fst.prodMk (joint.continuous_q.comp continuous_snd)
  have s : Function.Surjective p := by
    rintro ⟨a,x⟩
    obtain ⟨y,rfl⟩ := joint.surj x
    exact ⟨(a,y),rfl⟩
  apply (c.isClosedMap.isQuotientMap c s).continuous_iff.mpr
  exact joint.continuous_q.comp (show Continuous
    (fun z : Cycle × ((I × Cycle) × Cycle) => (z.2.1,z.2.2+z.1)) by fun_prop)

def vSpin : Spin V where
  act := ⟨_,advance_cont⟩
  zero := Klein.advance_zero
  add := Klein.advance_sum
  short a x h := by
    obtain ⟨⟨⟨r,t⟩,s⟩,rfl⟩ := joint.surj x
    exact ((Klein.stabilizer r t s a).mp h).imp_right And.left

end Cut
end SurfaceConcordance.GraphBuild
