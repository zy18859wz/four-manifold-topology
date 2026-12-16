module

public import Brunnian.Atlas.CoverHall
public import Brunnian.Atlas.CoverStandard
public import Brunnian.Background.Free
public import Brunnian.Background.VanKampen
public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv

/-!
# The essential embedding step with its specified free basis

The number of generators in Hall's basis agrees with the number of
summands obtained from Lemma 2.2(i). Both the lift and its projection
are maps of the given spaces. The group calculation uses the image
of a chosen point under the lift.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function FundamentalGroup Classifying SphereTopology

namespace Classifying.Atlas

variable {G F : Type} [TopologicalSpace G] [TopologicalSpace F]
    {D : Atlas 4 G} {B : Atlas 4 F} {m : ℕ}

/-- The cover, the embedding upstairs and the basis containing its generator. -/
structure PrimitiveLift (D : Atlas 4 G) (B : Atlas 4 F) (m : ℕ)
    (f : C(G,F)) (z : G) (e : Zed ≃* FundamentalGroup G z) where
  E : Type
  [topology : TopologicalSpace E]
  [connected : PathConnectedSpace E]
  A : Atlas 4 E
  p : A.Covering B
  l : C(G,E)
  comm : p.f.comp l = f
  d : ℕ
  degree : p.Degree d
  model : A.StandardJ (1 + d*m - d)
  embedding : D.Embedding A l univ univ
  induced : (p.πAt (congrArg (fun g : C(G,F) => g z) comm)).comp (map l z) = map f z
  basis : FreeGroup (Fin (1 + d*m - d)) ≃* FundamentalGroup E (l z)
  index : Fin (1 + d*m - d)
  generator : map l z (e zGen) = basis (FreeGroup.of index)

attribute [instance] PrimitiveLift.topology PrimitiveLift.connected

theorem StandardJ.free (h : B.StandardJ m) (v : StandardFree) (y : F) :
    Nonempty (FreeGroup (Fin m) ≃* FundamentalGroup F y) := by
  obtain ⟨J,f,hJ,hf⟩ := h
  obtain ⟨b⟩ := v hJ
  let _ := hf.homeo.pathConnectedSpace
  exact ⟨(b.trans (Matched.via hf.homeo J.base)).trans
    (fundamentalGroupMulEquivOfPathConnected _ y)⟩

theorem StandardJ.primitive_lift [ConnectedSpace G] (h : B.StandardJ m)
    (W : Whitney) (M : MorseInputs) (v : StandardFree) (hall : HallCyclic)
    (f : C(G,F)) (hf : D.Embedding B f univ univ)
    (z : G) (ha : ∃ g, map f z g ≠ 1) (e : Zed ≃* FundamentalGroup G z) :
    Nonempty (D.PrimitiveLift B m f z e) := by
  obtain ⟨Q,_⟩ := h.model
  let _ := Q.identify.pathConnectedSpace
  obtain ⟨b⟩ := h.free v (f z)
  obtain ⟨E,t,c,A,p,l,he,s,a,i,⟨d,hd⟩,hl,hπ,hi⟩ :=
    hall_lift hall f hf z ha e b
  have hA := (p.standard W M hd h).2
  obtain ⟨b'⟩ := hA.free v (l z)
  have rank : s = 1 + d*m - d :=
    (Nat.card_fin _).symm.trans
      ((Nat.card_congr (Equiv.ofFreeGroupEquiv (a.trans b'.symm))).trans (Nat.card_fin _))
  subst s
  exact ⟨⟨E,A,p,l,he,d,hd,hA,hl,hπ,a,i,hi⟩⟩

end Classifying.Atlas

namespace Paper

/-- The given embedding lifts to a standard connected sum of the displayed
rank. Its source needs only connectedness and the standard boundary condition. -/
theorem essential_lift_atlas (W : Whitney) (c : HandleCalculus) (h : StandardHeights)
    (b : SupportedBoundaryGerm) (r : SmoothReplacement) (v : CollaredVanKampen)
    (hall : HallCyclic) {G F : Type} [TopologicalSpace G] [TopologicalSpace F]
    [ConnectedSpace G] {D : Atlas 4 G} {B : Atlas 4 F} {m : ℕ}
    (hD : D.StandardBoundary) (hB : B.StandardJ m)
    (f : C(G,F)) (hf : D.Embedding B f univ univ) (z : G) (ha : ∃ g, map f z g ≠ 1) :
    ∃ e : Zed ≃* FundamentalGroup G z, Nonempty (D.PrimitiveLift B m f z e) := by
  obtain ⟨e⟩ := hD.cyclic z
  exact ⟨e,hB.primitive_lift W (standard_morse c h (standard_paste b) r)
    (standard_free (standard_sum_groups sphere_three (standard_excision v))
      sphere_three sphere_four) hall f hf z ha e⟩

end Paper
end Brunnian
