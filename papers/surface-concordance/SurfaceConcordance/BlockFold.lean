import SurfaceConcordance.BlockAspherical

/-! Collapse the transverse circle onto the attaching arc. Both boundary
parametrizations of the block are detected after this self-map. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Paste continuous maps on two embedded compact pieces without
assuming a presentation of the space as a particular quotient. -/
theorem paste_ranges {A B X Z : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Z] [CompactSpace A] [CompactSpace B] [T2Space X]
    (a : C(A,X)) (b : C(B,X)) (i : Function.Injective a) (j : Function.Injective b)
    (cover : ∀ x, x ∈ range a ∨ x ∈ range b)
    (f : C(A,Z)) (g : C(B,Z)) (e : ∀ u v, a u = b v → f u = g v) :
    ∃ h : C(X,Z), (∀ u, h (a u) = f u) ∧ (∀ v, h (b v) = g v) := by
  have ex (x : X) : ∃ z : Z, (∀ u, a u = x → z = f u) ∧ (∀ v, b v = x → z = g v) := by
    rcases cover x with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact ⟨f u,fun w h => congrArg f (i h).symm,fun w h => e _ _ h.symm⟩
    · exact ⟨g v,fun w h => (e _ _ h).symm,fun w h => congrArg g (j h).symm⟩
  choose h hh using ex
  have l (u) := (hh (a u)).1 u rfl
  have r (v) := (hh (b v)).2 v rfl
  refine ⟨⟨h,?_⟩,l,r⟩
  let q : A ⊕ B → X := Sum.elim a b
  have sur : Function.Surjective q := by
    intro x
    rcases cover x with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact ⟨.inl u,rfl⟩
    · exact ⟨.inr v,rfl⟩
  have hq : IsQuotientMap q := .of_surjective_continuous sur
    (a.continuous.sumElim b.continuous)
  apply hq.continuous_iff.mpr
  rw [show h ∘ q = Sum.elim f g by funext z; cases z with
      | inl u => exact l u
      | inr v => exact r v]
  exact f.continuous.sumElim g.continuous

abbrev backArc : C(I,Cycle) := alongArc (-1/8) (1/4-1)
def back : C(Ann,Cycle × Cycle) := (backArc.comp .fst).prodMk .snd

theorem front (t) : longitude t = alongArc (-1/8) (1/4) t := by
  change ang (((t:ℝ)-1/2)/4) = ang (-1/8+1/4*t.val)
  exact congrArg ang (by ring)

theorem back_inj : Function.Injective backArc :=
  along_inj _ _ (by norm_num) (by norm_num) (by norm_num)

theorem arcs_cover (z : Cycle) : z ∈ range longitude ∨ z ∈ range backArc := by
  rw [show longitude = alongArc (-1/8) (1/4) from ContinuousMap.ext front]
  exact along_cover _ _ (by norm_num) (by norm_num) z

theorem arcs_meet {t u : I} (e : longitude t = backArc u) :
    t = u ∧ (t = 0 ∨ t = 1) := by
  rw [front] at e
  rcases along_meet _ _ (by norm_num) (by norm_num) e with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨a.trans b.symm,.inl a⟩
  · exact ⟨a.trans b.symm,.inr a⟩

theorem arcs_endpoint {t : I} (h : t = 0 ∨ t = 1) : longitude t = backArc t :=
  (front t).trans (along_edge _ _ h)

theorem back_range : range back = (interior (range parallels))ᶜ := by
  obtain ⟨c,_⟩ := External.torus_surface.1.2
  rw [External.annulus_interior ⟨c⟩ parallels parallels_inj]
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨s,u⟩,e⟩ ⟨p,hp,h⟩
    exact hp (arcs_meet (congrArg Prod.fst (h.trans e.symm))).2
  · intro h
    rcases arcs_cover x with ⟨t,rfl⟩|⟨t,rfl⟩
    · have edge : t = 0 ∨ t = 1 := by
        by_contra k
        exact h ⟨(t,y),k,rfl⟩
      exact ⟨(t,y),Prod.ext (arcs_endpoint edge).symm rfl⟩
    · exact ⟨(t,y),rfl⟩

theorem collapse_exists : ∃ h : C(Cycle,Cycle),
    (∀ t, h (longitude t) = longitude t) ∧ (∀ t, h (backArc t) = longitude t) :=
  paste_ranges longitude backArc longitude_inj back_inj arcs_cover longitude longitude
    (fun _ _ eq => congrArg longitude (arcs_meet eq).1)
def collapse := collapse_exists.choose
theorem fix_front (t) : collapse (longitude t) = longitude t := collapse_exists.choose_spec.1 t
theorem fix_back (t) : collapse (backArc t) = longitude t := collapse_exists.choose_spec.2 t

theorem reflect_front (t : I) : longitude (unitInterval.symm t) = -longitude t := by
  change ((((1-t.val)-1/2)/4:ℝ):Cycle) = -((((t.val-1/2)/4):ℝ):Cycle)
  rw [← AddCircle.coe_neg]
  exact congrArg (fun x : ℝ => (x:Cycle)) (by ring)

theorem reflect_back (t : I) : backArc (unitInterval.symm t) = -backArc t := by
  change ((-1/8+(1/4-1)*(1-t.val):ℝ):Cycle) = -((-1/8+(1/4-1)*t.val:ℝ):Cycle)
  rw [← AddCircle.coe_neg,show -1/8+(1/4-1)*(1-t.val) =
    (↑(-1:ℤ):ℝ)+ -(-1/8+(1/4-1)*t.val) by push_cast; ring,Klein.int_shift]

theorem collapse_neg (x : Cycle) : collapse (-x) = -collapse x := by
  rcases arcs_cover x with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [← reflect_front,fix_front,fix_front,reflect_front]
  · rw [← reflect_back,fix_back,fix_back,reflect_front]

def collapseV : C(V,V) :=
  joint.induce joint (ContinuousMap.fst.prodMk (collapse.comp .snd))
    (fun x => Prod.ext rfl (collapse_neg x.2))

theorem collapse_front (x : Ann) : collapseV (sideAnn x) = sideAnn x :=
  congrArg torus (Prod.ext (fix_front x.1) rfl : (collapse (longitude x.1),x.2) = parallels x)
theorem collapse_back (x : Ann) : collapseV (torus (back x)) = sideAnn x :=
  congrArg torus (Prod.ext (fix_back x.1) rfl : (collapse (backArc x.1),x.2) = parallels x)

def squash : C(M,M) := attach.descend attach.L (attach.R.comp collapseV)
  (fun x => (attach.joined x).trans (congrArg attach.R (collapse_front x).symm))

theorem squash_upper (s : Surface) : squash (attach.L (s,1)) = attach.L (s,1) := rfl
theorem squash_other (x : Ann) : squash (attach.R (torus (back x))) = attach.L (annular x,1) :=
  (congrArg attach.R (collapse_back x)).trans (attach.joined x).symm
end SurfaceConcordance.GraphBuild
