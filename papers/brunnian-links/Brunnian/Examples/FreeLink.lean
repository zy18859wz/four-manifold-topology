module

public import Brunnian.Examples.Attaching
public import Brunnian.Surgery.Relabel
public import Brunnian.Links.PeripheralEnds
public import Brunnian.Links.Normal
public import Brunnian.Algebra.Residual
public import Brunnian.Library.Satellites

/-!
# Why Proposition 3.1 needs the meridional qualification

In every rank at least two there is a link whose ordinary surgery is
the standard connected sum and whose group is free, but **no choice**
of one based meridian per component generates that group. This is
stronger than the effect of making unfortunate basing choices in an
unlink. The construction uses no exotic companion.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Subgroup SphereTopology

variable {α ι : Type} {X : Four}

/-- The normal closure is the full group, but the subgroup generated
by one generator of each peripheral group is always proper. -/
structure FreeWithoutMeridianBasis (D : LinkData α) : Prop where
  surgery : IsJ (Nat.card α) D.Y
  free : Nonempty (FreeGroup α ≃* D.X.π)
  open_free : Nonempty (FreeGroup α ≃* D.O.π)
  exists_meridians : ∃ x : α → D.X.π, ∀ i, Meridian D.X (D.u i) (x i)
  normal_only : ∀ x : α → D.X.π, (∀ i, Meridian D.X (D.u i) (x i)) →
    normalClosure (range x) = ⊤ ∧ ¬ Surjective (FreeGroup.lift x)
  no_basis : ¬ D.HasBasis
  no_open_basis : ¬ ∃ b : FreeGroup α ≃* D.O.π, MeridianBasis D.O D.u b
  knotted : ¬ Spanned D.L (sphere 4)

namespace Nonprimitive

theorem incompatible [Finite ι] (std : HandleFacts) (B : FreeGroup (Option ι) ≃* X.π)
    (i : ι) {t : V → V} (ht : IsEmb t handle X.pts) (r : Represents X t (B (word i)))
    (C : FreeGroup (Option ι) ≃* X.π) (c : Meridian X t (C (FreeGroup.of (some i)))) :
    False := by
  have h := (r.tubeWord std ht).meridian std
  obtain ⟨w,hw⟩ := (PeripheralEnds.all_meridians h).mp c
  have e := hw.map B.symm
  rw [map_mul,map_mul,map_inv,B.symm_apply_apply] at e
  exact obstruction i (C.trans B.symm) (B.symm w) e

theorem never_generates [Finite α] {D : LinkData α} (h : ¬ D.HasBasis)
    (e : FreeGroup α ≃* D.X.π) (x : α → D.X.π) (hx : ∀ i, Meridian D.X (D.u i) (x i)) :
    ¬ Surjective (FreeGroup.lift x) := by
  intro hs
  have k := free_hopfian (e.symm.toMonoidHom.comp (FreeGroup.lift x)) (e.symm.surjective.comp hs)
  have hi : Injective (FreeGroup.lift x) := fun _ _ z => k (congrArg e.symm z)
  let b := MulEquiv.ofBijective _ ⟨hi,hs⟩
  apply h
  refine ⟨b,fun i => ?_⟩
  change Meridian _ _ (FreeGroup.lift x (FreeGroup.of i))
  rw [FreeGroup.lift_apply_of]
  exact hx i

theorem example_of_attaching [Finite ι] [Finite α] (e : α ≃ Option ι) (i : ι)
    (R : RecognitionInputs) (p : ExcisionInputs)
    (hX : IsJ (Nat.card α) X) (B : FreeGroup (Option ι) ≃* X.π)
    {t v : Option ι → V → V} {q : V → V} (op : CircleSurgery X.pts (sphere 4) t v q)
    (h : Represents X (t (some i)) (B (word i))) :
    ∃ D : LinkData α, FreeWithoutMeridianBasis D := by
  obtain ⟨D,hD,_,hd,_⟩ := link_of_surgery R.link hX.1 (op.relabel e)
  subst X
  obtain ⟨j,bj,seam,_⟩ := D.in_surgery R.basis.surgery R.std
  have hn : ¬ D.HasBasis := by
    rintro ⟨m,b⟩
    let C := ((FreeGroup.freeGroupCongr e.symm).trans m).trans (j.equiv bj)
    apply incompatible R.std B i (Partner.emb_region (op.old.emb (some i))) h C
    have c := ((b (e.symm (some i))).map j).congr (seam _)
    rw [hd,comp_apply,e.apply_symm_apply] at c
    simpa [C,Emb.equiv] using c
  let a := ((FreeGroup.freeGroupCongr e).trans B).trans (j.equiv bj).symm
  obtain ⟨k,hk,bk⟩ := PeripheralEnds.open_inclusion D
  refine ⟨D,hX,⟨a⟩,⟨a.trans (k.equiv bk)⟩,D.meridians_exist sphere_two,?_,hn,?_,
    fun z => hn (D.standard R z).2⟩
  · exact fun x hx => ⟨D.normal_generation p (standard_caps sphere_two) sphere_four hx,
      never_generates hn a x hx⟩
  · rintro ⟨b,hb⟩
    apply hn
    refine ⟨b.trans (k.equiv bk).symm,fun l => ?_⟩
    exact Meridian.reflect k bk (by rw [hk,id_comp]; exact fun _ _ => rfl)
      (D.peripheral l) (hb l)

theorem construct [Finite α] [Finite ι] (e : α ≃ Option ι) (i : ι)
    (R : RecognitionInputs) (p : ExcisionInputs) (r : RealizeCircles) (d : DimensionInputs) :
    ∃ D : LinkData α, FreeWithoutMeridianBasis D := by
  obtain ⟨X,hX⟩ := Morse.exists_j R.morse (Nat.card α)
  have hs : IsJ (Nat.card (Option ι)) X := (Nat.card_congr e) ▸ hX
  obtain ⟨B,t,v,q,op,_,h⟩ := attaching R.basis r (d.jOriented hX) hs
  exact example_of_attaching e i R p hX B op (h i)

end Nonprimitive

theorem Paper.free_without_meridian_basis (g : Library.Geometry) (s : Library.Smoothing)
    (d : Library.Doubles) (t : Library.Surfaces) (c : CircleNeighborhoods)
    (m : ℕ) (hm : 2 ≤ m) : ∃ D : LinkData (Fin m), FreeWithoutMeridianBasis D := by
  have e : Nonempty (Fin m ≃ Option (Fin (m-1))) :=
    Fintype.card_eq.mp (by simp only [Fintype.card_fin,Fintype.card_option]; omega)
  exact Nonprimitive.construct e.some ⟨0,by omega⟩ (g.recognition s d t) g.cut
    (standard_realize g.trans c) (standard_dimension (d.morse g.replace s.germ))

end Brunnian
