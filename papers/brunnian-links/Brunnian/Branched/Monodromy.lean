module

public import Brunnian.Branched.Inputs
public import Mathlib.Topology.Homotopy.Lifting

/-!
# The covering subgroup from path monodromy

For an arbitrary connected covering the image of the fundamental group
at a chosen point is the stabilizer of that point in its fiber. This
proves injectivity and the index formula, retaining the whisker in the
definition of the induced map.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open CategoryTheory Function Set
open FundamentalGroup Path.Homotopic.Quotient

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
    (p : C(E,Y)) (hp : IsCoveringMap p)
include hp

theorem projected_paths {x y : Y} (γ : Path.Homotopic.Quotient x y)
    (u : p ⁻¹' {x}) (v : p ⁻¹' {y}) :
    hp.monodromy γ u = v ↔
      ∃ w : Path.Homotopic.Quotient u.val v.val, w.map p = γ.cast u.property v.property := by
  constructor
  · rintro rfl
    exact ⟨hp.liftPathQuotient γ u,hp.map_liftPathQuotient γ u⟩
  · rintro ⟨w,hw⟩
    exact hp.monodromy_eq_of_map_eq w hw

theorem pointed_image (u : E) (g : FundamentalGroup Y (p u)) :
    g ∈ (map p u).range ↔ hp.monodromy g.asHom ⟨u,rfl⟩ = ⟨u,rfl⟩ := by
  constructor
  · rintro ⟨w,rfl⟩
    exact hp.monodromy_map w.asHom
  · intro h
    obtain ⟨w,hw⟩ := (projected_paths p hp g.asHom _ _).mp h
    refine ⟨fromPath w,End.ext ?_⟩
    change w.map p = g.asHom
    exact hw.trans (cast_rfl_rfl _)

theorem pointed_injective (u : E) : Injective (map p u) :=
  fun _ _ h => End.ext ((hp.injective_path_homotopic_map _ _) (congrArg End.asHom h))

theorem pointed_index [PathConnectedSpace E] (u : E) :
    (map p u).range.index = Nat.card ↥(p ⁻¹' {p u}) := by
  let G := FundamentalGroup Y (p u)
  let := hp.fundamentalGroupMulAction (p u)
  let z : p ⁻¹' {p u} := ⟨u,rfl⟩
  have he : (map p u).range = MulAction.stabilizer G z := by
    ext g
    exact pointed_image p hp u g
  have ho : MulAction.orbit G z = univ := by
    apply eq_univ_of_forall
    intro v
    let w := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath u v.val)
    have hv : p v.val = p u := v.property
    let γ := (w.map p).cast rfl hv.symm
    refine MulAction.mem_orbit_iff.mpr ⟨fromPath γ,(projected_paths p hp γ z v).mpr ⟨w,?_⟩⟩
    change w.map p = ((w.map p).cast rfl hv.symm).cast rfl hv
    rw [Path.Homotopic.Quotient.cast_cast,cast_rfl_rfl]
  rw [he,MulAction.index_stabilizer,ho,ncard_univ]

omit hp in
theorem realizes_index {A B : Type} [Group A] [Group B] {C : Type} [Group C]
    (φ : A →* B) (e : B ≃* C) (ψ : A →* C) (h : ∀ z, e (φ z) = ψ z) :
    ψ.range.index = φ.range.index := by
  have he : ψ.range = φ.range.map e.toMonoidHom := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨φ z,⟨z,rfl⟩,h z⟩
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      exact ⟨z,(h z).symm⟩
  rw [he]
  exact Subgroup.index_map_equiv _ e

omit hp in
theorem indexTheorem : IndexTheorem := by
  intro n d X Y f h φ hf
  obtain ⟨P,hP,e,he⟩ := hf
  have h' : P = ⟨h.maps.restrict f X.pts Y.pts,h.cover.continuous⟩ :=
    ContinuousMap.ext (fun x => Subtype.ext (hP x))
  subst P
  let a : C(X.pts,Y.pts) := ⟨h.maps.restrict f X.pts Y.pts,h.cover.continuous⟩
  constructor
  · intro z w hz
    apply pointed_injective a h.cover X.base
    apply e.conj.injective
    exact (he z).trans (hz.trans (he w).symm)
  · rw [realizes_index (map a X.base) e.conj φ he,pointed_index a h.cover X.base]
    exact (Nat.card_congr (SmoothCoverOn.toFiber h.maps (a X.base))).symm.trans
      (h.degree _ (a X.base).property).2

end Brunnian.Branched
