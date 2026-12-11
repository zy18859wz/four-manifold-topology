import SurfaceConcordance.GlueClosed

/-! Closed pieces and their common seams. The gluing data record the embeddings of
the exteriors and the identified points. The topological comparison is a theorem. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

variable {ι A S X Y : Type*} {B : ι → Type*} [TopologicalSpace A]
    [∀ i, TopologicalSpace (B i)] [TopologicalSpace X] [TopologicalSpace Y]

theorem restrictClosed {f : A → X} (ef : IsEmbedding f) {U C : Set X}
    (inside : ∀ x, f x ∈ U) (cl : IsClosed C) (eq : ∀ p ∈ U, p ∈ C ↔ p ∈ range f) :
    IsClosedEmbedding (Set.codRestrict f U inside) := by
  refine ⟨ef.codRestrict U inside,?_⟩
  rw [show range (Set.codRestrict f U inside) = Subtype.val ⁻¹' C from ?_]
  · exact cl.preimage continuous_subtype_val
  ext x
  rw [mem_preimage, eq _ x.property]
  exact ⟨by rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩,by rintro ⟨y,hy⟩; exact ⟨y,Subtype.ext hy⟩⟩

structure Patch (a : ι → S → A) (b : ∀ i, S → B i) (X : Type*) [TopologicalSpace X] where
  base : A → X
  limb : ∀ i, B i → X
  left : IsClosedEmbedding base
  right : ∀ i, IsClosedEmbedding (limb i)
  disj : ∀ i j, i ≠ j → ∀ x y, limb i x ≠ limb j y
  seam : ∀ i x y, base x = limb i y ↔ ∃ z, a i z = x ∧ b i z = y

variable {a : ι → S → A} {b : ∀ i, S → B i}
def Joined.patch (F : Joined a b X) : Patch a b X :=
  ⟨F.base,F.limb,F.left,F.right,F.disj,F.seam⟩

def Joined.turn (F : Joined a b X) (i : ι) :
    Patch (fun _ : Unit => b i) (B:=fun _ => A) (fun _ => a i) X where
  base := F.limb i
  limb := fun _ => F.base
  left := F.right i
  right := fun _ => F.left
  disj := by intros j k e; exact (e (Subsingleton.elim _ _)).elim
  seam := by intro j x y; rw [eq_comm,F.seam]; simp only [and_comm]

namespace Patch
variable {T : Type*} [TopologicalSpace T] {d : S → T} (P : Patch a b X)

/-- An open half-collar of each interface, not a punctured summand. -/
structure Halves (b : ∀ i, S → B i) (d : S → T) where
  c : ∀ i, T → B i
  emb : ∀ i, IsOpenEmbedding (c i)
  lip : ∀ i z, c i (d z) = b i z

variable (D : Halves b d)
def region : Set X := range P.base ∪ ⋃ i, range (P.limb i ∘ D.c i)

theorem mem (x) : P.base x ∈ P.region D := .inl ⟨x,rfl⟩
theorem touch (i y) : P.limb i (D.c i y) ∈ P.region D :=
  .inr (mem_iUnion.mpr ⟨i,y,rfl⟩)

theorem limb_mem (i y) : P.limb i y ∈ P.region D ↔ y ∈ range (D.c i) := by
  constructor
  · rintro (⟨x,h⟩|h)
    · obtain ⟨z,-,rfl⟩ := (P.seam i _ _).mp h
      exact ⟨d z,D.lip _ _⟩
    obtain ⟨j,v,e⟩ := mem_iUnion.mp h
    by_cases hj : j = i
    · subst j
      exact ⟨v,(P.right i).isEmbedding.injective e⟩
    exact (P.disj _ _ hj _ _ e).elim
  · rintro ⟨v,rfl⟩
    exact P.touch D i v

def pasting : Joined a (B:=fun _ => T) (fun _ => d) (P.region D) where
  base := Set.codRestrict P.base _ (P.mem D)
  limb := fun i => Set.codRestrict (P.limb i ∘ D.c i) _ (P.touch D i)
  left := restrictClosed P.left.isEmbedding _ P.left.isClosed_range (fun _ _ => Iff.rfl)
  right := by
    intro i
    apply restrictClosed ((P.right i).isEmbedding.comp (D.emb i).isEmbedding) _ (P.right i).isClosed_range
    intro p hp
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨v,rfl⟩ := (P.limb_mem D i y).mp hp
      exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨_,rfl⟩
  disj := fun i j e x y h => P.disj _ _ e _ _ (congrArg Subtype.val h)
  seam := by
    intro i x y
    rw [Subtype.ext_iff]
    change P.base x = P.limb i (D.c i y) ↔ _
    rw [P.seam]
    simp only [← D.lip,(D.emb i).isEmbedding.injective.eq_iff]
  covers := by
    intro p
    rcases p.property with ⟨x,h⟩|h
    · exact .inl ⟨x,Subtype.ext h⟩
    obtain ⟨i,y,hy⟩ := mem_iUnion.mp h
    exact .inr ⟨i,y,Subtype.ext hy⟩

end Patch

namespace Joined
variable {T : Type*} [TopologicalSpace T] {d : S → T} (F : Joined a b X)

theorem region_open [Finite ι] (D : Patch.Halves b d) : IsOpen (F.patch.region D) := by
  apply isClosed_compl_iff.mp
  apply F.closed
  · rw [preimage_compl,show F.base ⁻¹' F.patch.region D = univ from
        eq_univ_iff_forall.mpr (F.patch.mem D),compl_univ]
    exact isClosed_empty
  intro i
  rw [preimage_compl,show F.limb i ⁻¹' F.patch.region D = range (D.c i) from
      Set.ext (F.patch.limb_mem D i)]
  exact (D.emb i).isOpen_range.isClosed_compl

end Joined
end SurfaceConcordance.Sum.Glue
