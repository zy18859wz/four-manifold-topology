import SurfaceConcordance.GluePolar

/-! Glue the two half-collars, including the common closed seam. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

def signed : Joined (fun _ : Unit => lip) (B:=fun _ => Arm)
    (fun _ => lip) (Rim × ℝ) where
  base := fun x => (x.1,x.2.val)
  limb := fun _ y => (y.1,-y.2.val)
  left := IsClosedEmbedding.id.prodMap isClosed_Ici.isClosedEmbedding_subtypeVal
  right := fun _ => IsClosedEmbedding.id.prodMap
    ((Homeomorph.neg ℝ).isClosedEmbedding.comp isClosed_Ici.isClosedEmbedding_subtypeVal)
  disj := by intros j k e; exact (e (Subsingleton.elim _ _)).elim
  seam := by
    intro i x y
    constructor
    · intro h
      have a : 0 ≤ x.2.val := x.2.property
      have b : 0 ≤ y.2.val := y.2.property
      have eq : x.2.val = -y.2.val := congrArg Prod.snd h
      refine ⟨x.1,Prod.ext rfl (Subtype.ext ?_),Prod.ext (show x.1 = y.1 from congrArg (@Prod.fst Rim ℝ) h) (Subtype.ext ?_)⟩
      · change 0 = x.2.val; linarith
      · change 0 = y.2.val; linarith
    rintro ⟨z,rfl,rfl⟩
    exact Prod.ext rfl ((neg_zero : -(0:ℝ) = 0).symm : (0:ℝ) = -0)
  covers := by
    rintro ⟨x,t⟩
    rcases le_total 0 t with h|h
    · exact .inl ⟨(x,⟨t,h⟩),rfl⟩
    exact .inr ⟨(),(x,⟨-t,neg_nonneg.mpr h⟩),Prod.ext rfl (neg_neg t)⟩

variable {ι A X : Type*} {B : ι → Type*} [TopologicalSpace A]
    [∀ i, TopologicalSpace (B i)] [TopologicalSpace X]
    {a : ι → Rim → A} {b : ∀ i, Rim → B i} (F : Joined a b X)
    (L : Patch.Halves (B:=fun _ => A) a lip) (R : Patch.Halves b lip)

theorem Joined.neck (i) : SphericalNeck ↥(F.patch.region R ∩ F.outer L i) :=
  let h := (F.halves L R i).compare signed
  ⟨h.choose⟩

end SurfaceConcordance.Sum.Glue
