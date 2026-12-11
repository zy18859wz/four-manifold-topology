import SurfaceConcordance.GlueSixDisks

/-! Reassociation by an actual change of the embedding of the retained
piece into the final space. The final ambient manifold is unchanged. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u


variable {k : ℕ} {W Z Y : Type u} [TopologicalSpace W] [TopologicalSpace Z] [TopologicalSpace Y]
    {P : Fin (k+1) → Type u} [∀ i,TopologicalSpace (P i)]
    {B : ∀ i, Disks 4 Unit (P i)} {φ : Fin (k+1) → Rim ≃ₜ Rim}
    {A : Disks 4 (Fin k) Z} {D : Disks 4 Unit W}
namespace Aligned
variable {F : Old W A B φ} {m : W ≃ₜ W} {C : New A} (a : Aligned F m D C)
    (G : Step Y D (B 0) (φ 0))

def limb : ∀ i,(B i).remains → Y :=
  Fin.cons (G.limb ()) (fun j => G.base ∘ a.toLimb j)

theorem distinct (i : Fin k) (x : (B i.succ).remains) (y : (B 0).remains) :
    G.base (a.toLimb i x) ≠ G.limb () y := by
  intro eq
  obtain ⟨t,h,_⟩ := (G.seam () _ _).mp eq
  exact a.away i x (rim (φ 0 t)) (congrArg Subtype.val h.symm)

/-- If the new disk is aligned in the original factor, the one-step
closed gluing gives an actual closed-piece presentation for the longer star. -/
def join : ClosedSum Y C.more B φ where
  base := G.base ∘ a.toBase
  limb := a.limb G
  left := G.left.comp a.left
  right i := by
    cases i using Fin.cases with
    | zero => exact G.right ()
    | succ j => exact G.left.comp (a.right j)
  disj := by
    intro i j ne
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j => exact fun x y => (a.distinct G j y x).symm
    | succ i =>
      cases j using Fin.cases with
      | zero => exact a.distinct G i
      | succ j =>
        intro x y e
        have eq : a.toLimb i x = a.toLimb j y := G.left.isEmbedding.injective e
        have eq' := congrArg Subtype.val eq
        exact F.disj i j (fun h => ne (congrArg Fin.succ h)) x y (m.injective eq')
  seam := by
    intro i x y
    cases i using Fin.cases with
    | zero =>
      change G.base (a.toBase x) = G.limb () y ↔ _
      rw [G.seam]
      exact exists_congr fun t => and_congr_left fun _ => by
        rw [← a.face t,a.left.isEmbedding.injective.eq_iff]
    | succ j =>
      change G.base (a.toBase x) = G.base (a.toLimb j y) ↔ _
      rw [G.left.isEmbedding.injective.eq_iff,Subtype.ext_iff]
      change m (F.base (C.retain x)) = m (F.limb j y) ↔ _
      rw [m.injective.eq_iff,F.seam]
      exact exists_congr fun t => and_congr_left fun _ => by
        rw [← C.retain_inj.eq_iff (a:=C.more.face φ j.succ t) (b:=x)]
        rfl
  covers := by
    intro z
    rcases G.covers z with ⟨w,rfl⟩ | ⟨⟨⟩,v,rfl⟩
    · rcases F.covers (m.symm w.val) with ⟨x,ex⟩|⟨i,y,ey⟩
      · have h : m (F.base x) = w.val := (congrArg m ex).trans (m.apply_symm_apply _)
        have old : x.val ∈ C.more.remains := (a.base_iff x).mp (h.symm ▸ w.property)
        exact .inl ⟨⟨x.val,old⟩,congrArg G.base (Subtype.ext h)⟩
      · have h : m (F.limb i y) = w.val := (congrArg m ey).trans (m.apply_symm_apply _)
        exact .inr ⟨i.succ,y,congrArg G.base (Subtype.ext h)⟩
    · exact .inr ⟨0,v,rfl⟩

/-- Every protected point that the motion fixes really has its original
coordinate and its specified image after reassociation. -/
theorem fixed_point (x : A.remains) (h : m (F.base x) = F.base x)
    (mem : F.base x ∈ D.remains) :
    ∃ hx : x.val ∈ C.more.remains,
      (a.join G).base ⟨x.val,hx⟩ = G.base ⟨F.base x,mem⟩ := by
  have hx := (a.base_iff x).mp (h.symm ▸ mem)
  exact ⟨hx,congrArg G.base (Subtype.ext h)⟩

end Aligned
end SurfaceConcordance.Sum.Glue.Six
