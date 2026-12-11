import SurfaceConcordance.GeometricMinimum
import SurfaceConcordance.Corollary63
import SurfaceConcordance.DualMarking
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The geometric count includes the whole ordering cover.  No lift, label,
regular homotopy or clock restriction occurs in the indexing set. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology CircleCount Geometric
open scoped Manifold ContDiff
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Sphere.Inclusion
variable {M N Q R : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  {A : M → Q} {B : N → R} (i : Sphere.Inclusion A B)

theorem all_iff (k : ConnectedComponents (UnorderedDouble A)) :
    (Nonempty (componentSet k ≃ₜ AddCircle (1 : ℝ)) ∧ IsConnected (orderedOver k)) ↔
    (Nonempty (componentSet (i.component k) ≃ₜ AddCircle (1 : ℝ)) ∧
      IsConnected (orderedOver (i.component k))) := by
  rw [← i.component_image, ← i.ordered_image]
  have e := i.unordered_embedding.isEmbedding.homeomorphImage (componentSet k)
  apply and_congr
  · exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩,fun ⟨f⟩ => ⟨e.trans f⟩⟩
  · rw [IsConnected,IsConnected,i.embedding.isInducing.isPreconnected_image,image_nonempty]

def allMap (c : AllCrossed A) : AllCrossed B :=
  ⟨i.component c.val,(i.all_iff c.val).mp c.property⟩

theorem all_bijective (sur : Function.Surjective i.pair) : Function.Bijective i.allMap := by
  constructor
  · intro c d h
    exact Subtype.ext (i.component_inj (congrArg Subtype.val h))
  · intro c
    obtain ⟨p,hp⟩ := c.property.2.nonempty
    obtain ⟨q,rfl⟩ := sur p
    let k := ConnectedComponents.mk (forgetOrder q)
    have e : i.component k = c.val := hp
    exact ⟨⟨k,(i.all_iff k).mpr (e.symm ▸ c.property)⟩,Subtype.ext e⟩

def allEquiv (sur : Function.Surjective i.pair) : AllCrossed A ≃ AllCrossed B :=
  Equiv.ofBijective i.allMap (i.all_bijective sur)
end Sphere.Inclusion

namespace Geometric
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f g k : C(S,X)}

def totalCrossings (A : Track f g) := ENat.card (AllCrossed A.map)

def appendPairs (A : Track f g) (B : Track g k) (gi : Function.Injective g) :
    Sphere.Inclusion A.map (Concat.concat A B).map where
  pair := Concat.pairLow A B
  embedding := Concat.embedding_low A B
  clopen := (Concat.left A B gi).clopen
  swap _ := rfl

theorem append_surjective (A : Track f g) (B : Track g k) (gi : Function.Injective g)
    (emb : Function.Injective B.map) : Function.Surjective (appendPairs A B gi).pair := by
  intro p
  exact (Concat.partition A B gi p).mpr (by
    rintro ⟨q,_⟩
    exact q.property.1 (emb q.property.2))

theorem total_append [T2Space S] (A : Track f g) (B : Track g k) (gi : Function.Injective g)
    (emb : Function.Injective B.map) :
    totalCrossings (Concat.concat A B) = totalCrossings A :=
  (ENat.card_congr ((appendPairs A B gi).allEquiv (append_surjective A B gi emb))).symm

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]

/-- Exactly the smooth image-track competitors of the introduction. -/
def imageCounts (f g : C(S,X)) : Set ℕ∞ :=
  {n | ∃ φ : Diffeomorph (𝓡 2) (𝓡 2) S S ∞,
     ∃ A : Track f (g.comp (homeoMap φ.toHomeomorph)), Generic A ∧ totalCrossings A = n}

/-- A finite upper witness below proves attainment and excludes infinity.
We never use natural cardinality on a potentially infinite set of circles. -/
def cW (f g : C(S,X)) : ℕ∞ := sInf (imageCounts f g)

theorem value_mem (A : Track f g) (ha : Generic A) : totalCrossings A ∈ imageCounts f g :=
  ⟨Diffeomorph.refl _ _ _,A,ha,rfl⟩

theorem cW_le (A : Track f g) (ha : Generic A) : cW f g ≤ totalCrossings A :=
  sInf_le (value_mem A ha)

end Geometric
end SurfaceConcordance
