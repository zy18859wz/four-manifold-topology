import SurfaceConcordance.SevenBallOrientation

/-! The two actual sphere factors and their transverse intersection. All
calculations work after any smooth exterior inclusion into a four-manifold. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Set Filter Topology Geometric Manifold Exterior Sum.Glue
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold

def meridian (b : Round) : C(Round,PairSpace) := ⟨fun x => (x,b),continuous_id.prodMk continuous_const⟩
def parallelSphere (a : Round) : C(Round,PairSpace) := ⟨fun y => (a,y),continuous_const.prodMk continuous_id⟩

/-- One disk avoids both closed factors and, by compactness, leaves room
for a normal coordinate disk along the entire second factor. -/
theorem factor_ball (o : OrientedAtlas 4 PairSpace) (a b : Round) :
    ∃ D : Disks 4 Unit PairSpace, Positive o (D.e ()) ∧
      D.e () (origin 4) = (-a,-b) ∧ IsClosedEmbedding (D.e ()) ∧
      (∀ p ∈ range (D.e ()), p.1 ≠ a ∧ p.2 ≠ b) ∧ Nonempty (Extension D) := by
  let U : Set PairSpace := {a}ᶜ ×ˢ {b}ᶜ
  have hu : IsOpen U := isClosed_singleton.isOpen_compl.prod isClosed_singleton.isOpen_compl
  obtain ⟨e,pos,center,sub⟩ := positive_ball o hu
    (show (-a,-b) ∈ U from ⟨(ne_neg_of_mem_unit_sphere ℝ a).symm,
      (ne_neg_of_mem_unit_sphere ℝ b).symm⟩)
  let D := singletonDisk e pos.1
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact ⟨D,pos,center,e.continuous.isClosedEmbedding pos.1,fun _ h => sub h,
    External.disk_extension (n:=4) (by decide) (𝓡 4) D (fun _ => pos.2.1)⟩

variable {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W]
    [IsManifold (𝓡 4) ∞ W] [T2Space W] [SecondCountableTopology W]

theorem factor_normal (j : PairSpace → W) (a b : Round)
    (loc : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j (a,b)) :
    NormalSurjective pairModel (𝓡 4)
      ((j ∘ meridian b) ∘ Prod.fst) ((j ∘ parallelSphere a) ∘ Prod.snd) (a,b) := by
  have hj : IsLocalDiffeomorphAt pairModel (𝓡 4) ∞ j (a,b) :=
    (sphereEquiv.isLocalDiffeomorph (a,b)).comp (K:=𝓡 4) (P:=W) loc
  have md := hj.mdifferentiableAt (by simp)
  have ml : MDifferentiableAt (𝓡 2) (𝓡 4) (j ∘ meridian b) a :=
    md.comp a (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have mr : MDifferentiableAt (𝓡 2) (𝓡 4) (j ∘ parallelSphere a) b :=
    md.comp b (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  intro w
  obtain ⟨v,eq⟩ := (hj.mfderivToContinuousLinearEquiv (by simp)).surjective w
  change mfderiv pairModel (𝓡 4) j (a,b) v = w at eq
  rw [mfderiv_prod_eq_add_apply md] at eq
  refine ⟨(v.1,-v.2),?_⟩
  have l := mfderiv_comp_apply (a,b) (I:=pairModel) (f:=Prod.fst) ml mdifferentiableAt_fst (v.1,-v.2)
  have r := mfderiv_comp_apply (a,b) (I:=pairModel) (f:=Prod.snd) mr mdifferentiableAt_snd (v.1,-v.2)
  rw [mfderiv_fst] at l
  rw [mfderiv_snd] at r
  refine (congrArg₂ (fun x y : Euc 4 => x - y) l r).trans ?_
  change (show Euc 4 from mfderiv (𝓡 2) (𝓡 4) (j ∘ meridian b) a v.1) -
    (show Euc 4 from mfderiv (𝓡 2) (𝓡 4) (j ∘ parallelSphere a) b (-v.2)) = w
  erw [map_neg,sub_neg_eq_add]
  exact eq

theorem factor_emb (j : PairSpace → W) (a b : Round)
    (inj : ∀ p q, (p.1 = a ∨ p.2 = b) → (q.1 = a ∨ q.2 = b) → j p = j q → p = q)
    (loc : ∀ p, (p.1 = a ∨ p.2 = b) → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j p) :
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (j ∘ meridian b) ∧
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (j ∘ parallelSphere a) ∧
    ((range (j ∘ meridian b)) ∩ (range (j ∘ parallelSphere a))).Subsingleton ∧
    NormalSurjective pairModel (𝓡 4)
      ((j ∘ meridian b) ∘ Prod.fst) ((j ∘ parallelSphere a) ∘ Prod.snd) (a,b) := by
  have hj (p : PairSpace) (h : p.1 = a ∨ p.2 = b) : IsLocalDiffeomorphAt pairModel (𝓡 4) ∞ j p :=
    (sphereEquiv.isLocalDiffeomorph p).comp (K:=𝓡 4) (P:=W) (loc p h)
  have sl : ContMDiff (𝓡 2) (𝓡 4) ∞ (j ∘ meridian b) := fun x =>
    (hj (x,b) (.inr rfl)).contMDiffAt.comp x (contMDiffAt_id.prodMk contMDiffAt_const)
  have sr : ContMDiff (𝓡 2) (𝓡 4) ∞ (j ∘ parallelSphere a) := fun y =>
    (hj (a,y) (.inl rfl)).contMDiffAt.comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  refine ⟨⟨?_,(sl.continuous.isClosedEmbedding ?_).isEmbedding⟩,
    ⟨?_,(sr.continuous.isClosedEmbedding ?_).isEmbedding⟩,?_,factor_normal j a b (loc _ (.inr rfl))⟩
  · apply IsImmersionOfComplement.isImmersion (F:=Euc 2)
    intro x
    apply External.interior_rank (𝓡 2) (𝓡 4) (Euc 2) (by simp [Euc]) _ x
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint (Eventually.of_forall sl)
    have p := hj (x,b) (.inr rfl)
    change Function.Injective (mfderiv (𝓡 2) (𝓡 4) (j ∘ fun z => (z,b)) x)
    erw [mfderiv_comp x (p.mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const),mfderiv_prod_left]
    exact (p.mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (fun _ _ e => congrArg Prod.fst e)
  · exact fun x y h => congrArg Prod.fst (inj (x,b) (y,b) (.inr rfl) (.inr rfl) h)
  · apply IsImmersionOfComplement.isImmersion (F:=Euc 2)
    intro y
    apply External.interior_rank (𝓡 2) (𝓡 4) (Euc 2) (by simp [Euc]) _ y
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint (Eventually.of_forall sr)
    have p := hj (a,y) (.inl rfl)
    change Function.Injective (mfderiv (𝓡 2) (𝓡 4) (j ∘ fun z => (a,z)) y)
    erw [mfderiv_comp y (p.mdifferentiableAt (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id),mfderiv_prod_right]
    exact (p.mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (fun _ _ e => congrArg Prod.snd e)
  · exact fun x y h => congrArg Prod.snd (inj (a,x) (a,y) (.inl rfl) (.inl rfl) h)
  · have eq (z) (hz : z ∈ range (j ∘ meridian b) ∩ range (j ∘ parallelSphere a)) : z = j (a,b) := by
      obtain ⟨⟨x,rfl⟩,y,h⟩ := hz
      have e : x = a := congrArg Prod.fst (inj (x,b) (a,y) (.inr rfl) (.inl rfl) h.symm)
      subst x
      rfl
    exact fun z hz w hw => (eq z hz).trans (eq w hw).symm

end SurfaceConcordance.GraphBuild.Stabilize
