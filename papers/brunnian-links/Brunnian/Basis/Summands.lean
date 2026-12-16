module

public import Brunnian.Basis.FreeSum
public import Brunnian.Basis.FiniteCover

/-!
# Punctures and marked summands

We isolate the topological inputs used to put loops in product summands.
The puncture maps retain their whiskers throughout the calculation.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Basis
open Function Set

variable {L R M : Region} {X Y N : Four} {f g : V → V} {ι : Type}

theorem core_subset : sphere 1 ⊆ handle := by
  intro x hx
  refine ⟨fun j hj => hx.1 j (by omega), hx.2, ?_⟩
  have he : squareSum 2 5 x = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    split
    · next h => simp [hx.1 j h.1]
    · rfl
  exact he.le.trans zero_le_one

theorem sphere_disk (n : ℕ) : sphere n ⊆ disk (n+1) := fun _ hx => ⟨hx.1, hx.2.le⟩

theorem seam_handle : seam ⊆ handle := fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.le⟩

theorem seam_cap : seam ⊆ cap := fun _ hx => ⟨hx.1,hx.2.1.le,hx.2.2⟩

theorem into_region (h : IsEmb f L (int4 R)) : IsEmb f L R :=
  h.restrict Subset.rfl (fun _ hx => inside_subset (h.maps hx))

theorem avoids {t : V → V} (h : IsEmb f L R) (hdis : Disjoint (t '' M) (f '' L)) :
    MapsTo f L (R \ t '' int4 M) :=
  fun x hx => ⟨h.maps hx, fun ht =>
    disjoint_left.mp hdis (image_mono inside_subset ht) ⟨x,hx,rfl⟩⟩

/-- The standard product circle with the two copies of S¹ × D³ obtained
by cutting the S³ factor into hemispheres. -/
structure ProductModel where
  P : Four
  pts : P.pts = product13
  closed : P.Closed
  t : V → V
  emb : IsEmb t handle (int4 product13)
  core : ∃ y ∈ product13, t '' sphere 1 =
    {x ∈ product13 | ∀ j : Fin 10, 2 ≤ j.val → x j = y j}
  e : Zed ≃* P.π
  generator : Represents P t (e zGen)
  other : V → V
  exterior : IsDiff other handle (product13 \ t '' int4 handle)
  equator : EqOn other t seam

/-- van Kampen for a connected sum across S³, with the two inclusions of
the punctured summands inducing isomorphisms in their original manifolds. -/
def SumGroups : Prop :=
  ∀ (P Z X : Four), P.Closed → Z.Closed → X.Closed → ∀ {L R : Region},
  P.pts = L → Z.pts = R → ∀ D : SumDiagram L R X.pts,
  ∃ (A B : Four) (i : Emb A P) (j : Emb B Z) (a : Emb A X) (b : Emb B X),
    A.pts = L \ D.leftBall '' int4 (disk 4) ∧ B.pts = R \ D.rightBall '' int4 (disk 4) ∧
    i.f = id ∧ j.f = id ∧ Bijective i.π ∧ Bijective j.π ∧
    a.f = D.left ∧ b.f = D.right ∧ PiPushout (1 : Unit →* A.π) (1 : Unit →* B.π) a.π b.π

/-- A closed ball can be shrunk and moved into any open chart missing a
finite disjoint collection of solid tubes. The tubes need not stay fixed. -/
def OffTubes : Prop :=
  ∀ {X : Four}, X.Closed → ∀ {ι : Type} [Finite ι] {u : ι → V → V}, Tubes handle X.pts u →
    ∀ {c : V → V}, IsEmb c (disk 4) (int4 X.pts) →
      ∃ g, IsDiff g X.pts X.pts ∧ ∀ i, Disjoint ((g ∘ c) '' disk 4) (u i '' handle)

/-- The free-factor realization of Akhmedov–Park, proof of Proposition 4.
The simply connected summand contributes no other factor. No family of
circles or surgery is part of this input. -/
def RealizeAutomorphisms : Prop :=
  ∀ {s : ℕ} {N X : Four}, N.Closed → Subsingleton N.π → X.Closed →
    WithHandles s N.pts X.pts → 0 < s → ∀ α : X.π ≃* X.π,
    ∃ g, IsDiff g X.pts X.pts ∧ Induces X X g α.toMonoidHom

/-- Simultaneous relative general position for circles, isotopy extension,
and tubular neighborhood uniqueness. We align images, without imposing a
homotopy of normal frames. -/
def MoveTubes : Prop :=
  ∀ {X : Four} {ι : Type} [Finite ι] {u w : ι → V → V}, Tubes handle X.pts u →
    Tubes handle X.pts w → (∀ i, ∃ x, Represents X (u i) x ∧ Represents X (w i) x) →
    ∃ g, IsDiff g X.pts X.pts ∧ ∀ i, g '' (u i '' handle) = w i '' handle ∧
      g '' (u i '' sphere 1) = w i '' sphere 1

/-- External inputs for the product position argument. -/
structure PositionInputs : Prop where
  product : Nonempty ProductModel
  sums : SumGroups
  moveBall : OffTubes
  realize : RealizeAutomorphisms
  moveTubes : MoveTubes

/-- A loop contained in the punctured manifold keeps its generator and
basing, after transport through the puncture isomorphism. -/
theorem through_puncture (i : Emb X Y) (hi : i.f = id) (hb : Bijective i.π)
    {x : Y.π} (h : Represents Y f x) (hm : MapsTo f (sphere 1) X.pts) :
    Represents X f ((i.equiv hb).symm x) := by
  obtain ⟨C,a,e,hC,rfl,rfl⟩ := h
  let c := Emb.ofMap C X (f := a.f) (a.emb.restrict Subset.rfl (hC.symm ▸ hm))
  have hd : Induces C Y a.f (i.π.comp c.π) := by
    have hh := (i.comp c).induced
    change Induces C Y (i.f ∘ a.f) (i.π.comp c.π) at hh
    rwa [hi] at hh
  obtain ⟨w, hw⟩ := hd.conjugate a.induced
  obtain ⟨v,rfl⟩ := hb.2 w
  refine ⟨C, ⟨a.f, _, c.emb, c.induced.conj v⟩, e, hC, rfl, ?_⟩
  apply (i.equiv hb).injective
  rw [MulEquiv.apply_symm_apply]
  change i.π (v * c.π (e zGen) * v⁻¹) = a.π (e zGen)
  rw [map_mul, map_mul, map_inv, hw]
  rfl

/-- Change both puncturing balls by self-diffeomorphisms of their
summands. Gluing parameters on the two sphere faces stay synchronized. -/
theorem move_balls (D : SumDiagram L R M) (hf : IsDiff f L L) (hg : IsDiff g R R) :
    ∃ D' : SumDiagram L R M, D'.leftBall = f ∘ D.leftBall ∧ D'.rightBall = g ∘ D.rightBall := by
  obtain ⟨u,hu,huf,hfu⟩ := hf.inverse_exists
  obtain ⟨v,hv,hvg,hgv⟩ := hg.inverse_exists
  have h₁ := (into_region D.first).maps
  have h₂ := (into_region D.second).maps
  have ha : IsDiff u (L \ (f ∘ D.leftBall) '' int4 (disk 4))
      (L \ D.leftBall '' int4 (disk 4)) := by
    refine hu.sdiff ((image_mono inside_subset).trans
      (hf.toIsEmb.comp (into_region D.first)).maps.image_subset) ?_
    rw [image_image]
    exact image_congr fun _ hx => huf (h₁ (inside_subset hx))
  have hb : IsDiff v (R \ (g ∘ D.rightBall) '' int4 (disk 4))
      (R \ D.rightBall '' int4 (disk 4)) := by
    refine hv.sdiff ((image_mono inside_subset).trans
      (hg.toIsEmb.comp (into_region D.second)).maps.image_subset) ?_
    rw [image_image]
    exact image_congr fun _ hx => hvg (h₂ (inside_subset hx))
  refine ⟨⟨f ∘ D.leftBall, g ∘ D.rightBall, D.left ∘ u, D.right ∘ v,
    (hf.on_inside 4).toIsEmb.comp D.first, (hg.on_inside 4).toIsEmb.comp D.second,
    D.inl.comp ha.toIsEmb, D.inr.comp hb.toIsEmb, ?_, ?_⟩, rfl,rfl⟩
  · rw [image_comp,ha.image,image_comp,hb.image,D.cover]
  · intro x hx y hy
    rw [comp_apply,comp_apply,D.overlap _ (ha.maps hx) _ (hb.maps hy)]
    constructor
    · rintro ⟨p,hp,hx',hy'⟩
      exact ⟨p,hp,(congrArg f hx').trans (hfu hx.1),(congrArg g hy').trans (hgv hy.1)⟩
    · rintro ⟨p,hp,rfl,rfl⟩
      exact ⟨p,hp,(huf (h₁ (sphere_disk 3 hp))).symm,(hvg (h₂ (sphere_disk 3 hp))).symm⟩

end Brunnian.Basis
