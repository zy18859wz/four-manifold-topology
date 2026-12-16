module

public import Brunnian.Partner.PieceCharts
public import Mathlib.Topology.Homotopy.Product
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

/-!
# Projecting away a simply connected factor

The product homeomorphism uses the two literal coordinate blocks. Its
projection on fundamental groups is invertible because path classes in
the other factor are unique. Arbitrary basepoints are allowed.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function CategoryTheory

theorem disk_contractible (n : ℕ) : ContractibleSpace ↥(disk n) := by
  have h : StarConvex ℝ (0 : V) (disk n) := by
    intro x hx a b ha hb hab
    rw [smul_zero,zero_add]
    refine ⟨plane_smul hx.1 _,?_⟩
    rw [squareSum_smul]
    exact (mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _)).trans (by nlinarith)
  exact h.contractibleSpace ⟨0,fun _ _ => rfl,by simp [squareSum]⟩

namespace Packing

section Abstract

open Path.Homotopic

variable {A B X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    [SimplyConnectedSpace B]

theorem fst_bijective (z : A × B) :
    Bijective (projLeft (c₁ := z) (c₂ := z)) := by
  rcases z with ⟨a,b⟩
  constructor
  · intro p q e
    have k : projRight p = projRight q := Subsingleton.elim _ _
    exact (prod_projLeft_projRight p).symm.trans
      ((congrArg₂ Path.Homotopic.prod e k).trans (prod_projLeft_projRight q))
  · intro p
    exact ⟨Path.Homotopic.prod p (Path.Homotopic.Quotient.refl b),projLeft_prod _ _⟩

theorem fst_after_homeomorph (d : X ≃ₜ A × B) (x : X) :
    Bijective ((FundamentalGroupoid.map
      (ContinuousMap.fst.comp ⟨d,d.continuous⟩)).mapEnd (FundamentalGroupoid.mk x)) := by
  rw [FundamentalGroupoid.map_comp]
  let pre : FundamentalGroup X x ≃* FundamentalGroup (A × B) (d x) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv d.toHomotopyEquiv
      ).fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)
  have proj : Bijective (FundamentalGroup.map (ContinuousMap.fst : C(A × B,A)) (d x)) := by
    constructor
    · intro p q h
      exact End.ext ((fst_bijective (d x)).1 (congrArg FundamentalGroup.toPath h))
    · intro p
      obtain ⟨q,hq⟩ := (fst_bijective (d x)).2 p.toPath
      exact ⟨FundamentalGroup.fromPath q,End.ext hq⟩
  exact proj.comp pre.bijective

end Abstract

variable {X Y S : Region} {m n j l : ℕ}

def unpackHomeo (h : m+n ≤ 10) (ha : X ⊆ plane m) (hb : Y ⊆ plane n)
    (e : S = prod m X Y) : S ≃ₜ X × Y where
  toFun z := (⟨left m z.val,(e.le z.property).1⟩,⟨right m z.val,(e.le z.property).2⟩)
  invFun p := ⟨pair m p.1.val p.2.val,e.ge ⟨by rw [fst_pair (ha p.1.property)]; exact p.1.property,
    by rw [snd_pair (hb p.2.property) h]; exact p.2.property⟩⟩
  left_inv z := Subtype.ext (unpack _ _)
  right_inv p := Prod.ext (Subtype.ext (fst_pair (ha p.1.property)))
    (Subtype.ext (snd_pair (hb p.2.property) h))
  continuous_toFun := ((left_smooth m).continuous.comp continuous_subtype_val).subtype_mk _
    |>.prodMk (((right_smooth m).continuous.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := ((pair_smooth m).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem proj_iso {D : Body j} {C : Body l} {φ : D.π →* C.π}
    (h : m+n ≤ 10) (ha : C.pts ⊆ plane m) (hb : Y ⊆ plane n)
    (e : D.pts = prod m C.pts Y) (hs : SimplyConnectedSpace Y)
    (im : Induces D C (left m) φ) : Bijective φ := by
  let d := unpackHomeo h ha hb e
  obtain ⟨f,hf,u,hu⟩ := im
  have ef : f = ContinuousMap.fst.comp ⟨d,d.continuous⟩ :=
    ContinuousMap.ext (fun x => Subtype.ext (hf x))
  have he : (φ : D.π → C.π) = u.conj ∘ (FundamentalGroupoid.map f).mapEnd D.obj :=
    funext fun x => (hu x).symm
  rw [he]
  apply u.conj.bijective.comp
  rw [ef]
  exact fst_after_homeomorph d D.base

theorem projection {D : Body j} {C : Body l}
    (h : m+n ≤ 10) (ha : C.pts ⊆ plane m) (hb : Y ⊆ plane n)
    (e : D.pts = prod m C.pts Y) (hs : SimplyConnectedSpace Y) :
    ∃ p : D.π ≃* C.π, Induces D C (left m) p.toMonoidHom := by
  obtain ⟨φ,hφ⟩ := Induces.exists_of_continuous D C
    (left_smooth m).continuous.continuousOn (fun _ hz => (e.le hz).1)
  exact ⟨MulEquiv.ofBijective φ (proj_iso h ha hb e hs hφ),hφ⟩

end Packing
end Brunnian

