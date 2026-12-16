module

public import Brunnian.Branched.SmallCharts

/-!
# Discrete bundles from a fundamental group action

The fibers are all identified with the base fiber via chosen paths from
the basepoint. This identification need not be continuous. In a chart at
`i` the identification instead uses paths inside its simply connected
neighborhood, giving locally constant transition maps on overlaps.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Neighborhoods
open CategoryTheory Function Set Filter Topology
open FundamentalGroup Path.Homotopic.Quotient

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (N : Neighborhoods X) (b : X) {x y z : X}

def word (γ : Path.Homotopic.Quotient x y) : FundamentalGroup X b :=
  fromPath ((N.radial b x).trans (γ.trans (N.radial b y).symm))

@[simp] theorem word_refl (x : X) : N.word b (.refl x) = 1 := by
  apply End.ext
  change (N.radial b x).trans ((Path.Homotopic.Quotient.refl x).trans (N.radial b x).symm) = .refl b
  rw [refl_trans, trans_symm]

@[simp] theorem word_radial (x : X) : N.word b (N.radial b x) = 1 := by
  apply End.ext
  change (N.radial b b).trans ((N.radial b x).trans (N.radial b x).symm) = .refl b
  rw [radial_self, refl_trans, trans_symm]

@[simp] theorem word_loop (g : FundamentalGroup X b) : N.word b g.asHom = g := by
  apply End.ext
  change (N.radial b b).trans (g.asHom.trans (N.radial b b).symm) = g.asHom
  rw [radial_self, refl_trans]
  exact trans_refl g.asHom

theorem word_trans (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z) :
    N.word b (γ.trans δ) = N.word b δ * N.word b γ := by
  apply End.ext
  change (N.radial b x).trans ((γ.trans δ).trans (N.radial b z).symm) =
    ((N.radial b x).trans (γ.trans (N.radial b y).symm)).trans
      ((N.radial b y).trans (δ.trans (N.radial b z).symm))
  simp only [trans_assoc]
  rw [← trans_assoc (N.radial b y).symm, symm_trans, refl_trans]

@[simp] theorem word_cast {x' y' : X} (γ : Path.Homotopic.Quotient x y)
    (hx : x' = x) (hy : y' = y) : N.word b (γ.cast hx hy) = N.word b γ := by
  subst x' y'
  rw [cast_rfl_rfl]

variable [LocallyPathConnectedSpace X] (F : Type) [TopologicalSpace F] [DiscreteTopology F]
  [MulAction (FundamentalGroup X b) F]

def core : FiberBundleCore X X F where
  baseSet := N.patch
  isOpen_baseSet := N.isOpen
  indexAt := id
  mem_baseSet_at := N.center
  coordChange i j t q := N.word b (N.across i j t) • q
  coordChange_self i t _ q := by rw [across_self,word_refl,one_smul]
  coordChange_comp i j k t _ q := by rw [← mul_smul,← word_trans,across_comp]
  continuousOn_coordChange i j := by
    intro x hx
    have h : ∀ᶠ y in 𝓝 x, N.across i j y.1 = N.across i j x.1 :=
      continuous_fst.continuousAt.eventually (N.across_constant hx.1)
    have hc : Continuous (fun q : F => N.word b (N.across i j x.1) • q) :=
      continuous_of_discreteTopology
    apply ContinuousAt.continuousWithinAt
    refine (hc.comp continuous_snd).continuousAt.congr ?_
    filter_upwards [h] with y hy
    simp only [comp_apply,hy]

def point (x : X) (q : F) : (N.core b F).TotalSpace := ⟨x,q⟩

theorem covers : IsCoveringMap (N.core b F).proj :=
  FiberBundle.isCoveringMap

def projection : C((N.core b F).TotalSpace,X) :=
  ⟨(N.core b F).proj,(N.covers b F).continuous⟩

@[simp] theorem project_point (x : X) (q : F) : N.projection b F (N.point b F x q) = x :=
  rfl

end Brunnian.Classifying.Neighborhoods
