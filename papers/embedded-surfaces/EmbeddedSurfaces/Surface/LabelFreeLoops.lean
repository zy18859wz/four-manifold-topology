import OAI.AlgebraicTopology.VanKampen.Paths
import Mathlib.Topology.Subpath

/-! The conjugacy-to-free-homotopy step for unoriented curves, §13. -/
noncomputable section
namespace EmbeddedSurfaces.LabelFreeLoops
open OAI.AlgebraicTopology.VanKampen
open scoped unitInterval
variable {X : Type*} [TopologicalSpace X]

/-- Closed paths with variable starting point, with the compact-open topology. -/
abbrev FreeLoop (X : Type*) [TopologicalSpace X] := {c : C(I,X) // c 0 = c 1}
def forget {x : X} (p : Path x x) : FreeLoop X :=
  ⟨p.toContinuousMap,p.source.trans p.target.symm⟩

/-- Construct a free homotopy from a continuous family of loops with moving basepoint. -/
private theorem family {b : I → X} (p : ∀ t, Path (b t) (b t)) (hc : Continuous ↿p) :
    Joined (forget (p 0)) (forget (p 1)) :=
  ⟨{ toFun := fun t => forget (p t)
     continuous_toFun := (ContinuousMap.continuous_of_continuous_uncurry (fun t => (p t).toContinuousMap) hc).subtype_mk _
     source' := rfl
     target' := rfl }⟩

theorem of_based {x : X} {p q : Path x x} (h : p.Homotopic q) :
    Joined (forget p) (forget q) := by
  obtain ⟨H⟩ := h
  simpa using family (fun t => H.eval t) H.continuous

/-- Moving the starting point along the whisker contracts the two whiskers
on opposite sides of a loop. This is a continuous free homotopy. -/
theorem whisker {x y : X} (a : Path x y) (p : Path y y) :
    Joined (forget ((a.trans p).trans a.symm)) (forget p) := by
  let q (t : I) := (a.subpath t 1).cast rfl a.target.symm
  have hq : Continuous ↿q :=
    a.subpath_continuous_family.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  let r (t : I) := ((q t).trans p).trans (q t).symm
  have fam := family r (Path.trans_continuous_family _
    (Path.trans_continuous_family _ hq _ (p.continuous.comp continuous_snd)) _ (Path.symm_continuous_family _ hq))
  have start : forget (r 0) = forget ((a.trans p).trans a.symm) := by
    ext s
    change (((q 0).trans p).trans (q 0).symm) s = _
    simp [forget,q,Path.trans_apply,Path.symm_apply,Path.cast_coe]
  have finish : forget (r 1) = forget (((Path.refl y).trans p).trans (Path.refl y)) := by
    ext s
    change (((q 1).trans p).trans (q 1).symm) s = _
    simp [forget,q,Path.trans_apply,Path.symm_apply,Path.cast_coe]
  rw [start,finish] at fam
  exact fam.trans ((of_based (Path.Homotopic.trans_refl _)).trans (of_based (Path.Homotopic.refl_trans p)))

/-- Conjugacy in the actual fundamental group in traversal order implies a
path between loops in the unbased compact-open mapping space. -/
theorem of_conjugacy {x : X} (p q : Path x x) (g : Loops X x)
    (he : toLoop (.mk p) = MulAut.conj g (toLoop (.mk q))) :
    Joined (forget p) (forget q) := by
  generalize ha : toPathClass g = a
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
    have hp := congrArg toPathClass he
    change Path.Homotopic.Quotient.mk p = ((toPathClass g).trans (.mk q)).trans (toPathClass g).symm at hp
    rw [ha] at hp
    exact (of_based (Path.Homotopic.Quotient.eq.mp hp)).trans (whisker a q)

/-- Recover the two possible free homotopies when the recovered cyclic
generator is specified only up to conjugacy and inversion. -/
theorem of_recovery {x : X} (p q : Path x x)
    (h : ∃ g : Loops X x, toLoop (.mk p) = MulAut.conj g (toLoop (.mk q)) ∨
      toLoop (.mk p) = MulAut.conj g (toLoop (.mk q))⁻¹) :
    Joined (forget p) (forget q) ∨ Joined (forget p) (forget q.symm) := by
  obtain ⟨g,he|he⟩ := h
  · exact Or.inl (of_conjugacy p q g he)
  · exact Or.inr (of_conjugacy p q.symm g he)

end EmbeddedSurfaces.LabelFreeLoops
