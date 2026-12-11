import SurfaceConcordance.SumProposition

/-! The free product of the actual fundamental groups of the filled
summands. Maps into π₁Z can now be used directly in the cohomology
conclusion, with the based identification of the original factor. -/
noncomputable section
namespace SurfaceConcordance.Sum
open Geometric Set Monoid.CoprodI
open scoped MonoidAlgebra Manifold ContDiff
universe u
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {W Z X : Type u} [TopologicalSpace W] [TopologicalSpace Z] [TopologicalSpace X]
    [T2Space Z] [T2Space X] {w : W} {z : Z} {x : X} {k : ℕ} {P : Fin k → Type u}
    [∀ i, TopologicalSpace (P i)] [∀ i, T2Space (P i)] {p : ∀ i, P i}
    {Old : Subgroup (FundamentalGroup W w)} (D : Decomposition W w Z z P p Old)
    {A : Piece W w} {n : ℕ} (F : Fill A X x n)

def Fill.fillEquiv : FundamentalGroup A.U A.v ≃* FundamentalGroup X x :=
  MulEquiv.ofBijective (surfaceHom F.j A.v F.access)
    (External.puncture_four F.j F.emb F.omitted F.interior A.v F.access).1

/-- Follow the inverse of puncture filling by the actual based inclusion. -/
def Fill.into : FundamentalGroup X x →* FundamentalGroup W w :=
  A.hom.comp F.fillEquiv.symm.toMonoidHom

theorem Fill.into_apply (g : FundamentalGroup A.U A.v) :
    F.into (F.fillEquiv g) = A.hom g := by
  change A.hom (F.fillEquiv.symm (F.fillEquiv g)) = _
  rw [MulEquiv.symm_apply_apply]

theorem Fill.into_range : F.into.range = A.K := by
  ext a
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨F.fillEquiv.symm g,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨F.fillEquiv g,F.into_apply g⟩

theorem Fill.into_injective (h : Function.Injective A.hom) : Function.Injective F.into :=
  h.comp F.fillEquiv.symm.injective

def groups (z : Z) (p : ∀ i, P i) : Option (Fin k) → Type u
  | none => FundamentalGroup Z z
  | some i => FundamentalGroup (P i) (p i)

instance instGroups (z : Z) (p : ∀ i, P i) : ∀ i, Group (groups z p i)
  | none => inferInstanceAs (Group (FundamentalGroup Z z))
  | some i => inferInstanceAs (Group (FundamentalGroup (P i) (p i)))

def Decomposition.into : ∀ i, groups z p i →* FundamentalGroup W w
  | none => D.fillOld.into
  | some i => (D.fillSide i).into

theorem Decomposition.into_old : (D.into none).range = Old :=
  D.fillOld.into_range.trans D.marked

theorem Decomposition.into_side (i : Fin k) : (D.into (some i)).range = D.factor i :=
  (D.fillSide i).into_range

theorem Decomposition.identification_into (i : Fin k) (g : FundamentalGroup (P i) (p i)) :
    ((D.identification i).symm g).val = (D.fillSide i).into g := rfl

theorem Decomposition.filled_universal (G : Type u) [Group G]
    (a : ∀ i, groups z p i →* G) :
    ∃! f : FundamentalGroup W w →* G, ∀ i g, f (D.into i g) = a i g := by
  let r := (a none).comp D.fillOld.fillEquiv.toMonoidHom
  let s := fun i => (a (some i)).comp (D.fillSide i).fillEquiv.toMonoidHom
  obtain ⟨f,⟨h0,h1⟩,uniq⟩ := D.universal G r s
  refine ⟨f,?_,?_⟩
  · rintro (_|i) g
    · change f (D.old.hom (D.fillOld.fillEquiv.symm g)) = _
      rw [h0]
      change a none (D.fillOld.fillEquiv (D.fillOld.fillEquiv.symm g)) = _
      rw [MulEquiv.apply_symm_apply]
    · change f ((D.side i).hom ((D.fillSide i).fillEquiv.symm g)) = _
      rw [h1]
      change a (some i) ((D.fillSide i).fillEquiv ((D.fillSide i).fillEquiv.symm g)) = _
      rw [MulEquiv.apply_symm_apply]
  · intro f' hf'
    refine uniq _ ⟨fun g => ?_,fun i g => ?_⟩
    · rw [← D.fillOld.into_apply g]
      exact hf' none _
    · rw [← (D.fillSide i).into_apply g]
      exact hf' (some i) _

/-- The free-product presentation, including the images of all canonical maps. -/
theorem Decomposition.free_product :
    ∃ e : Monoid.CoprodI (groups z p) ≃* FundamentalGroup W w,
      ∀ i g, e (of (M:=groups z p) (i:=i) g) = D.into i g := by
  let c := Monoid.CoprodI.lift D.into
  obtain ⟨v,hv⟩ := (D.filled_universal (Monoid.CoprodI (groups z p))
    (fun i => of (M:=groups z p) (i:=i))).exists
  have right : c.comp v = MonoidHom.id _ := by
    apply (D.filled_universal _ D.into).unique
    · intro i g
      rw [MonoidHom.comp_apply,hv]
      exact lift_of D.into _
    · exact fun _ _ => rfl
  have left : v.comp c = MonoidHom.id _ := by
    apply Monoid.CoprodI.ext_hom
    intro i
    apply MonoidHom.ext
    intro g
    change v (Monoid.CoprodI.lift D.into (of g)) = _
    rw [lift_of,hv]
    rfl
  have iso : Function.Bijective c :=
    ⟨Function.LeftInverse.injective (g:=v) (fun x => DFunLike.congr_fun left x),
      fun y => ⟨v y,DFunLike.congr_fun right y⟩⟩
  exact ⟨MulEquiv.ofBijective c iso,fun _ _ => lift_of D.into _⟩

variable {HW : Type*} [TopologicalSpace HW] [ChartedSpace HW W] [ConnectedSpace W]
    (J : ModelWithCorners ℝ (Euc 4) HW) (asph : HasContractibleCover Z)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] (o : OrientedAtlas 2 S) (s : S)

include J asph o in
theorem Decomposition.old_H1 (g : ℕ) (hg : 1 ≤ g) (genus : HasSurfaceGenus s g)
    (ρ : FundamentalGroup S s →* FundamentalGroup Z z) (hinj : Function.Injective ρ) :
    H1Vanishing ((piTwoRep W w).comp (D.fillOld.into.comp ρ)) := by
  apply connectedSum_H1 J asph D o s _ ((D.fillOld.into_injective D.inj_old).comp hinj) g hg genus
  rintro _ ⟨x,rfl⟩
  apply le_of_eq (D.fillOld.into_range.trans D.marked)
  exact ⟨ρ x,rfl⟩

include J asph D in
theorem proposition_6_2_presented :
    (∃ e : Monoid.CoprodI (groups z p) ≃* FundamentalGroup W w,
      ∀ i g, e (of (M:=groups z p) (i:=i) g) = D.into i g) ∧
    Nonempty ((piTwoRep W w).asModule ≃ₗ[ℤ[FundamentalGroup W w]]
      (action D.factor D.coefficient).asModule) ∧
    ∀ (S : Type*) [TopologicalSpace S] [ChartedSpace (Euc 2) S]
      [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]
      [CompactSpace S] [ConnectedSpace S], OrientedAtlas 2 S →
      ∀ (s : S) (g : ℕ), 1 ≤ g → HasSurfaceGenus s g →
      ∀ (ρ : FundamentalGroup S s →* FundamentalGroup Z z), Function.Injective ρ →
      H1Vanishing ((piTwoRep W w).comp (D.fillOld.into.comp ρ)) := by
  refine ⟨D.free_product,D.module_iso asph J,?_⟩
  intro S _ _ _ _ _ _ _ o s g hg genus ρ hinj
  exact D.old_H1 J asph o s g hg genus ρ hinj

end SurfaceConcordance.Sum
